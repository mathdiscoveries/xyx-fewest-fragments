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
# Pure-Kernel `W_sigma` Verification Part 19 for `S1` (states 1926..1926)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS1P19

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

private def st_1926 : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,3,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,3,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,3,2] [[F],[F]] [F] [])] 7)
private def h2 : HereWit := (DF 2)
private theorem h2_ok : checkHereWit certSigmaS1Tbl st_1926 3 [F] h2 = true := rfl
private def t3 : ShortTree := (PR 2 2)
private theorem t3_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,F] t3 = true := rfl
private def h5_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,F,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,F]] [F] [])] 7)
private def d6_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d6_tl_ok : checkDesubChildren certSigmaS1Tbl h5_st A0 0 T 10 d6_tl = true := rfl
private def d7 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d7_ok : checkDesubTree certSigmaS1Tbl h5_st (A0.setS 0 9) d7 = true := rfl
private def d6_l9 : List DesubTree := d7 :: d6_tl
private theorem d6_l9_ok : checkDesubChildren certSigmaS1Tbl h5_st A0 0 T 9 d6_l9 = true := checkDesubChildren_cons_of d7_ok d6_tl_ok
private def d8 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d8_ok : checkDesubTree certSigmaS1Tbl h5_st (A0.setS 0 8) d8 = true := rfl
private def d6_l8 : List DesubTree := d8 :: d6_l9
private theorem d6_l8_ok : checkDesubChildren certSigmaS1Tbl h5_st A0 0 T 8 d6_l8 = true := checkDesubChildren_cons_of d8_ok d6_l9_ok
private def d9 : DesubTree := (DL 0)
private theorem d9_ok : checkDesubTree certSigmaS1Tbl h5_st (A0.setS 0 7) d9 = true := rfl
private def d6_l7 : List DesubTree := d9 :: d6_l8
private theorem d6_l7_ok : checkDesubChildren certSigmaS1Tbl h5_st A0 0 T 7 d6_l7 = true := checkDesubChildren_cons_of d9_ok d6_l8_ok
private def d10 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d10_ok : checkDesubTree certSigmaS1Tbl h5_st (A0.setS 0 6) d10 = true := rfl
private def d6_l6 : List DesubTree := d10 :: d6_l7
private theorem d6_l6_ok : checkDesubChildren certSigmaS1Tbl h5_st A0 0 T 6 d6_l6 = true := checkDesubChildren_cons_of d10_ok d6_l7_ok
private def d11 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d11_ok : checkDesubTree certSigmaS1Tbl h5_st (A0.setS 0 5) d11 = true := rfl
private def d6_l5 : List DesubTree := d11 :: d6_l6
private theorem d6_l5_ok : checkDesubChildren certSigmaS1Tbl h5_st A0 0 T 5 d6_l5 = true := checkDesubChildren_cons_of d11_ok d6_l6_ok
private def d12 : DesubTree := (DL 0)
private theorem d12_ok : checkDesubTree certSigmaS1Tbl h5_st (A0.setS 0 4) d12 = true := rfl
private def d6_l4 : List DesubTree := d12 :: d6_l5
private theorem d6_l4_ok : checkDesubChildren certSigmaS1Tbl h5_st A0 0 T 4 d6_l4 = true := checkDesubChildren_cons_of d12_ok d6_l5_ok
private def d13 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d13_ok : checkDesubTree certSigmaS1Tbl h5_st (A0.setS 0 3) d13 = true := rfl
private def d6_l3 : List DesubTree := d13 :: d6_l4
private theorem d6_l3_ok : checkDesubChildren certSigmaS1Tbl h5_st A0 0 T 3 d6_l3 = true := checkDesubChildren_cons_of d13_ok d6_l4_ok
private def d14 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d14_ok : checkDesubTree certSigmaS1Tbl h5_st (A0.setS 0 2) d14 = true := rfl
private def d6_l2 : List DesubTree := d14 :: d6_l3
private theorem d6_l2_ok : checkDesubChildren certSigmaS1Tbl h5_st A0 0 T 2 d6_l2 = true := checkDesubChildren_cons_of d14_ok d6_l3_ok
private def d15 : DesubTree := (DL 0)
private theorem d15_ok : checkDesubTree certSigmaS1Tbl h5_st (A0.setS 0 1) d15 = true := rfl
private def d6_l1 : List DesubTree := d15 :: d6_l2
private theorem d6_l1_ok : checkDesubChildren certSigmaS1Tbl h5_st A0 0 T 1 d6_l1 = true := checkDesubChildren_cons_of d15_ok d6_l2_ok
private def d16 : DesubTree := (DL 0)
private theorem d16_ok : checkDesubTree certSigmaS1Tbl h5_st (A0.setS 0 0) d16 = true := rfl
private def d6_l0 : List DesubTree := d16 :: d6_l1
private theorem d6_l0_ok : checkDesubChildren certSigmaS1Tbl h5_st A0 0 T 0 d6_l0 = true := checkDesubChildren_cons_of d16_ok d6_l1_ok
private def d6 : DesubTree := BS 0 d6_l0
private theorem d6_ok : checkDesubTree certSigmaS1Tbl h5_st A0 d6 = true := checkDesubTree_branchS_of rfl d6_l0_ok
private def h5 : HereWit := HD d6
private theorem h5_ok : checkHereWit certSigmaS1Tbl st_1926 3 [T,F] h5 = true := checkHereWit_deadDesub_of (st' := h5_st) rfl d6_ok
private def h18_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,F,T,F,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,F]] [F] [])] 7)
private def d19_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d19_tl_ok : checkDesubChildren certSigmaS1Tbl h18_st A0 0 T 10 d19_tl = true := rfl
private def d20 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d20_ok : checkDesubTree certSigmaS1Tbl h18_st (A0.setS 0 9) d20 = true := rfl
private def d19_l9 : List DesubTree := d20 :: d19_tl
private theorem d19_l9_ok : checkDesubChildren certSigmaS1Tbl h18_st A0 0 T 9 d19_l9 = true := checkDesubChildren_cons_of d20_ok d19_tl_ok
private def d21 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d21_ok : checkDesubTree certSigmaS1Tbl h18_st (A0.setS 0 8) d21 = true := rfl
private def d19_l8 : List DesubTree := d21 :: d19_l9
private theorem d19_l8_ok : checkDesubChildren certSigmaS1Tbl h18_st A0 0 T 8 d19_l8 = true := checkDesubChildren_cons_of d21_ok d19_l9_ok
private def d22 : DesubTree := (DL 0)
private theorem d22_ok : checkDesubTree certSigmaS1Tbl h18_st (A0.setS 0 7) d22 = true := rfl
private def d19_l7 : List DesubTree := d22 :: d19_l8
private theorem d19_l7_ok : checkDesubChildren certSigmaS1Tbl h18_st A0 0 T 7 d19_l7 = true := checkDesubChildren_cons_of d22_ok d19_l8_ok
private def d23 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d23_ok : checkDesubTree certSigmaS1Tbl h18_st (A0.setS 0 6) d23 = true := rfl
private def d19_l6 : List DesubTree := d23 :: d19_l7
private theorem d19_l6_ok : checkDesubChildren certSigmaS1Tbl h18_st A0 0 T 6 d19_l6 = true := checkDesubChildren_cons_of d23_ok d19_l7_ok
private def d24 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d24_ok : checkDesubTree certSigmaS1Tbl h18_st (A0.setS 0 5) d24 = true := rfl
private def d19_l5 : List DesubTree := d24 :: d19_l6
private theorem d19_l5_ok : checkDesubChildren certSigmaS1Tbl h18_st A0 0 T 5 d19_l5 = true := checkDesubChildren_cons_of d24_ok d19_l6_ok
private def d25 : DesubTree := (DL 0)
private theorem d25_ok : checkDesubTree certSigmaS1Tbl h18_st (A0.setS 0 4) d25 = true := rfl
private def d19_l4 : List DesubTree := d25 :: d19_l5
private theorem d19_l4_ok : checkDesubChildren certSigmaS1Tbl h18_st A0 0 T 4 d19_l4 = true := checkDesubChildren_cons_of d25_ok d19_l5_ok
private def d26 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d26_ok : checkDesubTree certSigmaS1Tbl h18_st (A0.setS 0 3) d26 = true := rfl
private def d19_l3 : List DesubTree := d26 :: d19_l4
private theorem d19_l3_ok : checkDesubChildren certSigmaS1Tbl h18_st A0 0 T 3 d19_l3 = true := checkDesubChildren_cons_of d26_ok d19_l4_ok
private def d27 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d27_ok : checkDesubTree certSigmaS1Tbl h18_st (A0.setS 0 2) d27 = true := rfl
private def d19_l2 : List DesubTree := d27 :: d19_l3
private theorem d19_l2_ok : checkDesubChildren certSigmaS1Tbl h18_st A0 0 T 2 d19_l2 = true := checkDesubChildren_cons_of d27_ok d19_l3_ok
private def d28 : DesubTree := (DL 0)
private theorem d28_ok : checkDesubTree certSigmaS1Tbl h18_st (A0.setS 0 1) d28 = true := rfl
private def d19_l1 : List DesubTree := d28 :: d19_l2
private theorem d19_l1_ok : checkDesubChildren certSigmaS1Tbl h18_st A0 0 T 1 d19_l1 = true := checkDesubChildren_cons_of d28_ok d19_l2_ok
private def d29 : DesubTree := (DL 0)
private theorem d29_ok : checkDesubTree certSigmaS1Tbl h18_st (A0.setS 0 0) d29 = true := rfl
private def d19_l0 : List DesubTree := d29 :: d19_l1
private theorem d19_l0_ok : checkDesubChildren certSigmaS1Tbl h18_st A0 0 T 0 d19_l0 = true := checkDesubChildren_cons_of d29_ok d19_l1_ok
private def d19 : DesubTree := BS 0 d19_l0
private theorem d19_ok : checkDesubTree certSigmaS1Tbl h18_st A0 d19 = true := checkDesubTree_branchS_of rfl d19_l0_ok
private def h18 : HereWit := HD d19
private theorem h18_ok : checkHereWit certSigmaS1Tbl st_1926 3 [F,T,F] h18 = true := checkHereWit_deadDesub_of (st' := h18_st) rfl d19_ok
private def h31 : HereWit := (DF 2)
private theorem h31_ok : checkHereWit certSigmaS1Tbl st_1926 3 [F,F,T,F] h31 = true := rfl
private def t32 : ShortTree := PF
private theorem t32_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,F,F,T,F] t32 = true := rfl
private def h34 : HereWit := (DF 2)
private theorem h34_ok : checkHereWit certSigmaS1Tbl st_1926 3 [T,F,F,T,F] h34 = true := rfl
private def t35 : ShortTree := (PR 2 2)
private theorem t35_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,T,F,F,T,F] t35 = true := rfl
private def h37 : HereWit := (HS (SW 2149 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h37_ok : checkHereWit certSigmaS1Tbl st_1926 3 [T,T,F,F,T,F] h37 = true := rfl
private def h39_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,F,T,T,F,F,T,F,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,T,F,F,T,F,F]] [F] [])] 7)
private def d40_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d40_tl_ok : checkDesubChildren certSigmaS1Tbl h39_st A0 0 T 10 d40_tl = true := rfl
private def d41 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d41_ok : checkDesubTree certSigmaS1Tbl h39_st (A0.setS 0 9) d41 = true := rfl
private def d40_l9 : List DesubTree := d41 :: d40_tl
private theorem d40_l9_ok : checkDesubChildren certSigmaS1Tbl h39_st A0 0 T 9 d40_l9 = true := checkDesubChildren_cons_of d41_ok d40_tl_ok
private def d42 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d42_ok : checkDesubTree certSigmaS1Tbl h39_st (A0.setS 0 8) d42 = true := rfl
private def d40_l8 : List DesubTree := d42 :: d40_l9
private theorem d40_l8_ok : checkDesubChildren certSigmaS1Tbl h39_st A0 0 T 8 d40_l8 = true := checkDesubChildren_cons_of d42_ok d40_l9_ok
private def d43 : DesubTree := (DL 0)
private theorem d43_ok : checkDesubTree certSigmaS1Tbl h39_st (A0.setS 0 7) d43 = true := rfl
private def d40_l7 : List DesubTree := d43 :: d40_l8
private theorem d40_l7_ok : checkDesubChildren certSigmaS1Tbl h39_st A0 0 T 7 d40_l7 = true := checkDesubChildren_cons_of d43_ok d40_l8_ok
private def d44 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d44_ok : checkDesubTree certSigmaS1Tbl h39_st (A0.setS 0 6) d44 = true := rfl
private def d40_l6 : List DesubTree := d44 :: d40_l7
private theorem d40_l6_ok : checkDesubChildren certSigmaS1Tbl h39_st A0 0 T 6 d40_l6 = true := checkDesubChildren_cons_of d44_ok d40_l7_ok
private def d45 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d45_ok : checkDesubTree certSigmaS1Tbl h39_st (A0.setS 0 5) d45 = true := rfl
private def d40_l5 : List DesubTree := d45 :: d40_l6
private theorem d40_l5_ok : checkDesubChildren certSigmaS1Tbl h39_st A0 0 T 5 d40_l5 = true := checkDesubChildren_cons_of d45_ok d40_l6_ok
private def d46 : DesubTree := (DL 0)
private theorem d46_ok : checkDesubTree certSigmaS1Tbl h39_st (A0.setS 0 4) d46 = true := rfl
private def d40_l4 : List DesubTree := d46 :: d40_l5
private theorem d40_l4_ok : checkDesubChildren certSigmaS1Tbl h39_st A0 0 T 4 d40_l4 = true := checkDesubChildren_cons_of d46_ok d40_l5_ok
private def d47 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d47_ok : checkDesubTree certSigmaS1Tbl h39_st (A0.setS 0 3) d47 = true := rfl
private def d40_l3 : List DesubTree := d47 :: d40_l4
private theorem d40_l3_ok : checkDesubChildren certSigmaS1Tbl h39_st A0 0 T 3 d40_l3 = true := checkDesubChildren_cons_of d47_ok d40_l4_ok
private def d48 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d48_ok : checkDesubTree certSigmaS1Tbl h39_st (A0.setS 0 2) d48 = true := rfl
private def d40_l2 : List DesubTree := d48 :: d40_l3
private theorem d40_l2_ok : checkDesubChildren certSigmaS1Tbl h39_st A0 0 T 2 d40_l2 = true := checkDesubChildren_cons_of d48_ok d40_l3_ok
private def d49 : DesubTree := (DL 0)
private theorem d49_ok : checkDesubTree certSigmaS1Tbl h39_st (A0.setS 0 1) d49 = true := rfl
private def d40_l1 : List DesubTree := d49 :: d40_l2
private theorem d40_l1_ok : checkDesubChildren certSigmaS1Tbl h39_st A0 0 T 1 d40_l1 = true := checkDesubChildren_cons_of d49_ok d40_l2_ok
private def d50 : DesubTree := (DL 0)
private theorem d50_ok : checkDesubTree certSigmaS1Tbl h39_st (A0.setS 0 0) d50 = true := rfl
private def d40_l0 : List DesubTree := d50 :: d40_l1
private theorem d40_l0_ok : checkDesubChildren certSigmaS1Tbl h39_st A0 0 T 0 d40_l0 = true := checkDesubChildren_cons_of d50_ok d40_l1_ok
private def d40 : DesubTree := BS 0 d40_l0
private theorem d40_ok : checkDesubTree certSigmaS1Tbl h39_st A0 d40 = true := checkDesubTree_branchS_of rfl d40_l0_ok
private def h39 : HereWit := HD d40
private theorem h39_ok : checkHereWit certSigmaS1Tbl st_1926 3 [F,T,T,F,F,T,F] h39 = true := checkHereWit_deadDesub_of (st' := h39_st) rfl d40_ok
private def h52 : HereWit := (DF 2)
private theorem h52_ok : checkHereWit certSigmaS1Tbl st_1926 3 [F,F,T,T,F,F,T,F] h52 = true := rfl
private def t53 : ShortTree := PF
private theorem t53_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,F,F,T,T,F,F,T,F] t53 = true := rfl
private def h55_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,F,T,T,F,F,T,F,F]] [F] [])] 7)
private def d56_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d56_tl_ok : checkDesubChildren certSigmaS1Tbl h55_st A0 0 T 10 d56_tl = true := rfl
private def d57 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d57_ok : checkDesubTree certSigmaS1Tbl h55_st (A0.setS 0 9) d57 = true := rfl
private def d56_l9 : List DesubTree := d57 :: d56_tl
private theorem d56_l9_ok : checkDesubChildren certSigmaS1Tbl h55_st A0 0 T 9 d56_l9 = true := checkDesubChildren_cons_of d57_ok d56_tl_ok
private def d58 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d58_ok : checkDesubTree certSigmaS1Tbl h55_st (A0.setS 0 8) d58 = true := rfl
private def d56_l8 : List DesubTree := d58 :: d56_l9
private theorem d56_l8_ok : checkDesubChildren certSigmaS1Tbl h55_st A0 0 T 8 d56_l8 = true := checkDesubChildren_cons_of d58_ok d56_l9_ok
private def d59 : DesubTree := (DL 0)
private theorem d59_ok : checkDesubTree certSigmaS1Tbl h55_st (A0.setS 0 7) d59 = true := rfl
private def d56_l7 : List DesubTree := d59 :: d56_l8
private theorem d56_l7_ok : checkDesubChildren certSigmaS1Tbl h55_st A0 0 T 7 d56_l7 = true := checkDesubChildren_cons_of d59_ok d56_l8_ok
private def d60 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d60_ok : checkDesubTree certSigmaS1Tbl h55_st (A0.setS 0 6) d60 = true := rfl
private def d56_l6 : List DesubTree := d60 :: d56_l7
private theorem d56_l6_ok : checkDesubChildren certSigmaS1Tbl h55_st A0 0 T 6 d56_l6 = true := checkDesubChildren_cons_of d60_ok d56_l7_ok
private def d61 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d61_ok : checkDesubTree certSigmaS1Tbl h55_st (A0.setS 0 5) d61 = true := rfl
private def d56_l5 : List DesubTree := d61 :: d56_l6
private theorem d56_l5_ok : checkDesubChildren certSigmaS1Tbl h55_st A0 0 T 5 d56_l5 = true := checkDesubChildren_cons_of d61_ok d56_l6_ok
private def d62 : DesubTree := (DL 0)
private theorem d62_ok : checkDesubTree certSigmaS1Tbl h55_st (A0.setS 0 4) d62 = true := rfl
private def d56_l4 : List DesubTree := d62 :: d56_l5
private theorem d56_l4_ok : checkDesubChildren certSigmaS1Tbl h55_st A0 0 T 4 d56_l4 = true := checkDesubChildren_cons_of d62_ok d56_l5_ok
private def d63 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d63_ok : checkDesubTree certSigmaS1Tbl h55_st (A0.setS 0 3) d63 = true := rfl
private def d56_l3 : List DesubTree := d63 :: d56_l4
private theorem d56_l3_ok : checkDesubChildren certSigmaS1Tbl h55_st A0 0 T 3 d56_l3 = true := checkDesubChildren_cons_of d63_ok d56_l4_ok
private def d64 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d64_ok : checkDesubTree certSigmaS1Tbl h55_st (A0.setS 0 2) d64 = true := rfl
private def d56_l2 : List DesubTree := d64 :: d56_l3
private theorem d56_l2_ok : checkDesubChildren certSigmaS1Tbl h55_st A0 0 T 2 d56_l2 = true := checkDesubChildren_cons_of d64_ok d56_l3_ok
private def d65 : DesubTree := (DL 0)
private theorem d65_ok : checkDesubTree certSigmaS1Tbl h55_st (A0.setS 0 1) d65 = true := rfl
private def d56_l1 : List DesubTree := d65 :: d56_l2
private theorem d56_l1_ok : checkDesubChildren certSigmaS1Tbl h55_st A0 0 T 1 d56_l1 = true := checkDesubChildren_cons_of d65_ok d56_l2_ok
private def d66 : DesubTree := (DL 0)
private theorem d66_ok : checkDesubTree certSigmaS1Tbl h55_st (A0.setS 0 0) d66 = true := rfl
private def d56_l0 : List DesubTree := d66 :: d56_l1
private theorem d56_l0_ok : checkDesubChildren certSigmaS1Tbl h55_st A0 0 T 0 d56_l0 = true := checkDesubChildren_cons_of d66_ok d56_l1_ok
private def d56 : DesubTree := BS 0 d56_l0
private theorem d56_ok : checkDesubTree certSigmaS1Tbl h55_st A0 d56 = true := checkDesubTree_branchS_of rfl d56_l0_ok
private def h55 : HereWit := HD d56
private theorem h55_ok : checkHereWit certSigmaS1Tbl st_1926 3 [T,F,F,T,T,F,F,T,F] h55 = true := checkHereWit_deadDesub_of (st' := h55_st) rfl d56_ok
private def h68_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,F,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,F,T,T,F,F,T,F,F]] [F] [])] 7)
private def d69_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d69_tl_ok : checkDesubChildren certSigmaS1Tbl h68_st A0 0 T 10 d69_tl = true := rfl
private def d70 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d70_ok : checkDesubTree certSigmaS1Tbl h68_st (A0.setS 0 9) d70 = true := rfl
private def d69_l9 : List DesubTree := d70 :: d69_tl
private theorem d69_l9_ok : checkDesubChildren certSigmaS1Tbl h68_st A0 0 T 9 d69_l9 = true := checkDesubChildren_cons_of d70_ok d69_tl_ok
private def d71 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d71_ok : checkDesubTree certSigmaS1Tbl h68_st (A0.setS 0 8) d71 = true := rfl
private def d69_l8 : List DesubTree := d71 :: d69_l9
private theorem d69_l8_ok : checkDesubChildren certSigmaS1Tbl h68_st A0 0 T 8 d69_l8 = true := checkDesubChildren_cons_of d71_ok d69_l9_ok
private def d72 : DesubTree := (DL 0)
private theorem d72_ok : checkDesubTree certSigmaS1Tbl h68_st (A0.setS 0 7) d72 = true := rfl
private def d69_l7 : List DesubTree := d72 :: d69_l8
private theorem d69_l7_ok : checkDesubChildren certSigmaS1Tbl h68_st A0 0 T 7 d69_l7 = true := checkDesubChildren_cons_of d72_ok d69_l8_ok
private def d73 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d73_ok : checkDesubTree certSigmaS1Tbl h68_st (A0.setS 0 6) d73 = true := rfl
private def d69_l6 : List DesubTree := d73 :: d69_l7
private theorem d69_l6_ok : checkDesubChildren certSigmaS1Tbl h68_st A0 0 T 6 d69_l6 = true := checkDesubChildren_cons_of d73_ok d69_l7_ok
private def d74 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d74_ok : checkDesubTree certSigmaS1Tbl h68_st (A0.setS 0 5) d74 = true := rfl
private def d69_l5 : List DesubTree := d74 :: d69_l6
private theorem d69_l5_ok : checkDesubChildren certSigmaS1Tbl h68_st A0 0 T 5 d69_l5 = true := checkDesubChildren_cons_of d74_ok d69_l6_ok
private def d75 : DesubTree := (DL 0)
private theorem d75_ok : checkDesubTree certSigmaS1Tbl h68_st (A0.setS 0 4) d75 = true := rfl
private def d69_l4 : List DesubTree := d75 :: d69_l5
private theorem d69_l4_ok : checkDesubChildren certSigmaS1Tbl h68_st A0 0 T 4 d69_l4 = true := checkDesubChildren_cons_of d75_ok d69_l5_ok
private def d76 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d76_ok : checkDesubTree certSigmaS1Tbl h68_st (A0.setS 0 3) d76 = true := rfl
private def d69_l3 : List DesubTree := d76 :: d69_l4
private theorem d69_l3_ok : checkDesubChildren certSigmaS1Tbl h68_st A0 0 T 3 d69_l3 = true := checkDesubChildren_cons_of d76_ok d69_l4_ok
private def d77 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d77_ok : checkDesubTree certSigmaS1Tbl h68_st (A0.setS 0 2) d77 = true := rfl
private def d69_l2 : List DesubTree := d77 :: d69_l3
private theorem d69_l2_ok : checkDesubChildren certSigmaS1Tbl h68_st A0 0 T 2 d69_l2 = true := checkDesubChildren_cons_of d77_ok d69_l3_ok
private def d78 : DesubTree := (DL 0)
private theorem d78_ok : checkDesubTree certSigmaS1Tbl h68_st (A0.setS 0 1) d78 = true := rfl
private def d69_l1 : List DesubTree := d78 :: d69_l2
private theorem d69_l1_ok : checkDesubChildren certSigmaS1Tbl h68_st A0 0 T 1 d69_l1 = true := checkDesubChildren_cons_of d78_ok d69_l2_ok
private def d79 : DesubTree := (DL 0)
private theorem d79_ok : checkDesubTree certSigmaS1Tbl h68_st (A0.setS 0 0) d79 = true := rfl
private def d69_l0 : List DesubTree := d79 :: d69_l1
private theorem d69_l0_ok : checkDesubChildren certSigmaS1Tbl h68_st A0 0 T 0 d69_l0 = true := checkDesubChildren_cons_of d79_ok d69_l1_ok
private def d69 : DesubTree := BS 0 d69_l0
private theorem d69_ok : checkDesubTree certSigmaS1Tbl h68_st A0 d69 = true := checkDesubTree_branchS_of rfl d69_l0_ok
private def h68 : HereWit := HD d69
private theorem h68_ok : checkHereWit certSigmaS1Tbl st_1926 3 [F,T,F,F,T,T,F,F,T,F] h68 = true := checkHereWit_deadDesub_of (st' := h68_st) rfl d69_ok
private def t80 : ShortTree := (SN (some (DF 2)) PF (SL (DF 2)))
private theorem t80_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,F,T,F,F,T,T,F,F,T,F] t80 = true := rfl
private def t81 : ShortTree := PF
private theorem t81_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,F,T,F,F,T,T,F,F,T,F] t81 = true := rfl
private def t67 : ShortTree := SN (some h68) t80 t81
private theorem t67_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,T,F,F,T,T,F,F,T,F] t67 = true := checkShortTree_node_of h68_ok t80_ok t81_ok
private def h83_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F]] [F] [])] 7)
private def d84_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d84_tl_ok : checkDesubChildren certSigmaS1Tbl h83_st A0 0 T 10 d84_tl = true := rfl
private def d85 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d85_ok : checkDesubTree certSigmaS1Tbl h83_st (A0.setS 0 9) d85 = true := rfl
private def d84_l9 : List DesubTree := d85 :: d84_tl
private theorem d84_l9_ok : checkDesubChildren certSigmaS1Tbl h83_st A0 0 T 9 d84_l9 = true := checkDesubChildren_cons_of d85_ok d84_tl_ok
private def d86 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d86_ok : checkDesubTree certSigmaS1Tbl h83_st (A0.setS 0 8) d86 = true := rfl
private def d84_l8 : List DesubTree := d86 :: d84_l9
private theorem d84_l8_ok : checkDesubChildren certSigmaS1Tbl h83_st A0 0 T 8 d84_l8 = true := checkDesubChildren_cons_of d86_ok d84_l9_ok
private def d87 : DesubTree := (DL 0)
private theorem d87_ok : checkDesubTree certSigmaS1Tbl h83_st (A0.setS 0 7) d87 = true := rfl
private def d84_l7 : List DesubTree := d87 :: d84_l8
private theorem d84_l7_ok : checkDesubChildren certSigmaS1Tbl h83_st A0 0 T 7 d84_l7 = true := checkDesubChildren_cons_of d87_ok d84_l8_ok
private def d88 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d88_ok : checkDesubTree certSigmaS1Tbl h83_st (A0.setS 0 6) d88 = true := rfl
private def d84_l6 : List DesubTree := d88 :: d84_l7
private theorem d84_l6_ok : checkDesubChildren certSigmaS1Tbl h83_st A0 0 T 6 d84_l6 = true := checkDesubChildren_cons_of d88_ok d84_l7_ok
private def d89 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d89_ok : checkDesubTree certSigmaS1Tbl h83_st (A0.setS 0 5) d89 = true := rfl
private def d84_l5 : List DesubTree := d89 :: d84_l6
private theorem d84_l5_ok : checkDesubChildren certSigmaS1Tbl h83_st A0 0 T 5 d84_l5 = true := checkDesubChildren_cons_of d89_ok d84_l6_ok
private def d90 : DesubTree := (DL 0)
private theorem d90_ok : checkDesubTree certSigmaS1Tbl h83_st (A0.setS 0 4) d90 = true := rfl
private def d84_l4 : List DesubTree := d90 :: d84_l5
private theorem d84_l4_ok : checkDesubChildren certSigmaS1Tbl h83_st A0 0 T 4 d84_l4 = true := checkDesubChildren_cons_of d90_ok d84_l5_ok
private def d91 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d91_ok : checkDesubTree certSigmaS1Tbl h83_st (A0.setS 0 3) d91 = true := rfl
private def d84_l3 : List DesubTree := d91 :: d84_l4
private theorem d84_l3_ok : checkDesubChildren certSigmaS1Tbl h83_st A0 0 T 3 d84_l3 = true := checkDesubChildren_cons_of d91_ok d84_l4_ok
private def d92 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d92_ok : checkDesubTree certSigmaS1Tbl h83_st (A0.setS 0 2) d92 = true := rfl
private def d84_l2 : List DesubTree := d92 :: d84_l3
private theorem d84_l2_ok : checkDesubChildren certSigmaS1Tbl h83_st A0 0 T 2 d84_l2 = true := checkDesubChildren_cons_of d92_ok d84_l3_ok
private def d93 : DesubTree := (DL 0)
private theorem d93_ok : checkDesubTree certSigmaS1Tbl h83_st (A0.setS 0 1) d93 = true := rfl
private def d84_l1 : List DesubTree := d93 :: d84_l2
private theorem d84_l1_ok : checkDesubChildren certSigmaS1Tbl h83_st A0 0 T 1 d84_l1 = true := checkDesubChildren_cons_of d93_ok d84_l2_ok
private def d94 : DesubTree := (DL 0)
private theorem d94_ok : checkDesubTree certSigmaS1Tbl h83_st (A0.setS 0 0) d94 = true := rfl
private def d84_l0 : List DesubTree := d94 :: d84_l1
private theorem d84_l0_ok : checkDesubChildren certSigmaS1Tbl h83_st A0 0 T 0 d84_l0 = true := checkDesubChildren_cons_of d94_ok d84_l1_ok
private def d84 : DesubTree := BS 0 d84_l0
private theorem d84_ok : checkDesubTree certSigmaS1Tbl h83_st A0 d84 = true := checkDesubTree_branchS_of rfl d84_l0_ok
private def h83 : HereWit := HD d84
private theorem h83_ok : checkHereWit certSigmaS1Tbl st_1926 3 [T,T,F,F,T,T,F,F,T,F] h83 = true := checkHereWit_deadDesub_of (st' := h83_st) rfl d84_ok
private def t95 : ShortTree := (SN (some (DF 2)) PF (SL (HS (SW 2150 0 1 2 0 [2,0,1,3,5,4,6,7,8]))))
private theorem t95_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,T,T,F,F,T,T,F,F,T,F] t95 = true := rfl
private def t96 : ShortTree := PF
private theorem t96_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,T,T,F,F,T,T,F,F,T,F] t96 = true := rfl
private def t82 : ShortTree := SN (some h83) t95 t96
private theorem t82_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,T,F,F,T,T,F,F,T,F] t82 = true := checkShortTree_node_of h83_ok t95_ok t96_ok
private def t54 : ShortTree := SN (some h55) t67 t82
private theorem t54_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,F,F,T,T,F,F,T,F] t54 = true := checkShortTree_node_of h55_ok t67_ok t82_ok
private def t51 : ShortTree := SN (some h52) t53 t54
private theorem t51_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,F,T,T,F,F,T,F] t51 = true := checkShortTree_node_of h52_ok t53_ok t54_ok
private def t97 : ShortTree := (PR 2 2)
private theorem t97_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,F,T,T,F,F,T,F] t97 = true := rfl
private def t38 : ShortTree := SN (some h39) t51 t97
private theorem t38_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,T,T,F,F,T,F] t38 = true := checkShortTree_node_of h39_ok t51_ok t97_ok
private def t98 : ShortTree := PF
private theorem t98_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,T,T,F,F,T,F] t98 = true := rfl
private def t36 : ShortTree := SN (some h37) t38 t98
private theorem t36_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,T,F,F,T,F] t36 = true := checkShortTree_node_of h37_ok t38_ok t98_ok
private def t33 : ShortTree := SN (some h34) t35 t36
private theorem t33_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,F,F,T,F] t33 = true := checkShortTree_node_of h34_ok t35_ok t36_ok
private def t30 : ShortTree := SN (some h31) t32 t33
private theorem t30_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,F,T,F] t30 = true := checkShortTree_node_of h31_ok t32_ok t33_ok
private def t99 : ShortTree := PF
private theorem t99_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,F,T,F] t99 = true := rfl
private def t17 : ShortTree := SN (some h18) t30 t99
private theorem t17_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,T,F] t17 = true := checkShortTree_node_of h18_ok t30_ok t99_ok
private def h101_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,T,F,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F]] [F] [])] 7)
private def d102_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d102_tl_ok : checkDesubChildren certSigmaS1Tbl h101_st A0 0 T 10 d102_tl = true := rfl
private def d103 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d103_ok : checkDesubTree certSigmaS1Tbl h101_st (A0.setS 0 9) d103 = true := rfl
private def d102_l9 : List DesubTree := d103 :: d102_tl
private theorem d102_l9_ok : checkDesubChildren certSigmaS1Tbl h101_st A0 0 T 9 d102_l9 = true := checkDesubChildren_cons_of d103_ok d102_tl_ok
private def d104 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d104_ok : checkDesubTree certSigmaS1Tbl h101_st (A0.setS 0 8) d104 = true := rfl
private def d102_l8 : List DesubTree := d104 :: d102_l9
private theorem d102_l8_ok : checkDesubChildren certSigmaS1Tbl h101_st A0 0 T 8 d102_l8 = true := checkDesubChildren_cons_of d104_ok d102_l9_ok
private def d105 : DesubTree := (DL 0)
private theorem d105_ok : checkDesubTree certSigmaS1Tbl h101_st (A0.setS 0 7) d105 = true := rfl
private def d102_l7 : List DesubTree := d105 :: d102_l8
private theorem d102_l7_ok : checkDesubChildren certSigmaS1Tbl h101_st A0 0 T 7 d102_l7 = true := checkDesubChildren_cons_of d105_ok d102_l8_ok
private def d106 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d106_ok : checkDesubTree certSigmaS1Tbl h101_st (A0.setS 0 6) d106 = true := rfl
private def d102_l6 : List DesubTree := d106 :: d102_l7
private theorem d102_l6_ok : checkDesubChildren certSigmaS1Tbl h101_st A0 0 T 6 d102_l6 = true := checkDesubChildren_cons_of d106_ok d102_l7_ok
private def d107 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d107_ok : checkDesubTree certSigmaS1Tbl h101_st (A0.setS 0 5) d107 = true := rfl
private def d102_l5 : List DesubTree := d107 :: d102_l6
private theorem d102_l5_ok : checkDesubChildren certSigmaS1Tbl h101_st A0 0 T 5 d102_l5 = true := checkDesubChildren_cons_of d107_ok d102_l6_ok
private def d108 : DesubTree := (DL 0)
private theorem d108_ok : checkDesubTree certSigmaS1Tbl h101_st (A0.setS 0 4) d108 = true := rfl
private def d102_l4 : List DesubTree := d108 :: d102_l5
private theorem d102_l4_ok : checkDesubChildren certSigmaS1Tbl h101_st A0 0 T 4 d102_l4 = true := checkDesubChildren_cons_of d108_ok d102_l5_ok
private def d109 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d109_ok : checkDesubTree certSigmaS1Tbl h101_st (A0.setS 0 3) d109 = true := rfl
private def d102_l3 : List DesubTree := d109 :: d102_l4
private theorem d102_l3_ok : checkDesubChildren certSigmaS1Tbl h101_st A0 0 T 3 d102_l3 = true := checkDesubChildren_cons_of d109_ok d102_l4_ok
private def d110 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d110_ok : checkDesubTree certSigmaS1Tbl h101_st (A0.setS 0 2) d110 = true := rfl
private def d102_l2 : List DesubTree := d110 :: d102_l3
private theorem d102_l2_ok : checkDesubChildren certSigmaS1Tbl h101_st A0 0 T 2 d102_l2 = true := checkDesubChildren_cons_of d110_ok d102_l3_ok
private def d111 : DesubTree := (DL 0)
private theorem d111_ok : checkDesubTree certSigmaS1Tbl h101_st (A0.setS 0 1) d111 = true := rfl
private def d102_l1 : List DesubTree := d111 :: d102_l2
private theorem d102_l1_ok : checkDesubChildren certSigmaS1Tbl h101_st A0 0 T 1 d102_l1 = true := checkDesubChildren_cons_of d111_ok d102_l2_ok
private def d112 : DesubTree := (DL 0)
private theorem d112_ok : checkDesubTree certSigmaS1Tbl h101_st (A0.setS 0 0) d112 = true := rfl
private def d102_l0 : List DesubTree := d112 :: d102_l1
private theorem d102_l0_ok : checkDesubChildren certSigmaS1Tbl h101_st A0 0 T 0 d102_l0 = true := checkDesubChildren_cons_of d112_ok d102_l1_ok
private def d102 : DesubTree := BS 0 d102_l0
private theorem d102_ok : checkDesubTree certSigmaS1Tbl h101_st A0 d102 = true := checkDesubTree_branchS_of rfl d102_l0_ok
private def h101 : HereWit := HD d102
private theorem h101_ok : checkHereWit certSigmaS1Tbl st_1926 3 [T,T,F] h101 = true := checkHereWit_deadDesub_of (st' := h101_st) rfl d102_ok
private def h114_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,F,T,T,F,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,T,F,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,T,F,F]] [F] [])] 7)
private def d115_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d115_tl_ok : checkDesubChildren certSigmaS1Tbl h114_st A0 0 T 10 d115_tl = true := rfl
private def d116 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d116_ok : checkDesubTree certSigmaS1Tbl h114_st (A0.setS 0 9) d116 = true := rfl
private def d115_l9 : List DesubTree := d116 :: d115_tl
private theorem d115_l9_ok : checkDesubChildren certSigmaS1Tbl h114_st A0 0 T 9 d115_l9 = true := checkDesubChildren_cons_of d116_ok d115_tl_ok
private def d117 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d117_ok : checkDesubTree certSigmaS1Tbl h114_st (A0.setS 0 8) d117 = true := rfl
private def d115_l8 : List DesubTree := d117 :: d115_l9
private theorem d115_l8_ok : checkDesubChildren certSigmaS1Tbl h114_st A0 0 T 8 d115_l8 = true := checkDesubChildren_cons_of d117_ok d115_l9_ok
private def d118 : DesubTree := (DL 0)
private theorem d118_ok : checkDesubTree certSigmaS1Tbl h114_st (A0.setS 0 7) d118 = true := rfl
private def d115_l7 : List DesubTree := d118 :: d115_l8
private theorem d115_l7_ok : checkDesubChildren certSigmaS1Tbl h114_st A0 0 T 7 d115_l7 = true := checkDesubChildren_cons_of d118_ok d115_l8_ok
private def d119 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d119_ok : checkDesubTree certSigmaS1Tbl h114_st (A0.setS 0 6) d119 = true := rfl
private def d115_l6 : List DesubTree := d119 :: d115_l7
private theorem d115_l6_ok : checkDesubChildren certSigmaS1Tbl h114_st A0 0 T 6 d115_l6 = true := checkDesubChildren_cons_of d119_ok d115_l7_ok
private def d120 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d120_ok : checkDesubTree certSigmaS1Tbl h114_st (A0.setS 0 5) d120 = true := rfl
private def d115_l5 : List DesubTree := d120 :: d115_l6
private theorem d115_l5_ok : checkDesubChildren certSigmaS1Tbl h114_st A0 0 T 5 d115_l5 = true := checkDesubChildren_cons_of d120_ok d115_l6_ok
private def d121 : DesubTree := (DL 0)
private theorem d121_ok : checkDesubTree certSigmaS1Tbl h114_st (A0.setS 0 4) d121 = true := rfl
private def d115_l4 : List DesubTree := d121 :: d115_l5
private theorem d115_l4_ok : checkDesubChildren certSigmaS1Tbl h114_st A0 0 T 4 d115_l4 = true := checkDesubChildren_cons_of d121_ok d115_l5_ok
private def d122 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d122_ok : checkDesubTree certSigmaS1Tbl h114_st (A0.setS 0 3) d122 = true := rfl
private def d115_l3 : List DesubTree := d122 :: d115_l4
private theorem d115_l3_ok : checkDesubChildren certSigmaS1Tbl h114_st A0 0 T 3 d115_l3 = true := checkDesubChildren_cons_of d122_ok d115_l4_ok
private def d123 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d123_ok : checkDesubTree certSigmaS1Tbl h114_st (A0.setS 0 2) d123 = true := rfl
private def d115_l2 : List DesubTree := d123 :: d115_l3
private theorem d115_l2_ok : checkDesubChildren certSigmaS1Tbl h114_st A0 0 T 2 d115_l2 = true := checkDesubChildren_cons_of d123_ok d115_l3_ok
private def d124 : DesubTree := (DL 0)
private theorem d124_ok : checkDesubTree certSigmaS1Tbl h114_st (A0.setS 0 1) d124 = true := rfl
private def d115_l1 : List DesubTree := d124 :: d115_l2
private theorem d115_l1_ok : checkDesubChildren certSigmaS1Tbl h114_st A0 0 T 1 d115_l1 = true := checkDesubChildren_cons_of d124_ok d115_l2_ok
private def d125 : DesubTree := (DL 0)
private theorem d125_ok : checkDesubTree certSigmaS1Tbl h114_st (A0.setS 0 0) d125 = true := rfl
private def d115_l0 : List DesubTree := d125 :: d115_l1
private theorem d115_l0_ok : checkDesubChildren certSigmaS1Tbl h114_st A0 0 T 0 d115_l0 = true := checkDesubChildren_cons_of d125_ok d115_l1_ok
private def d115 : DesubTree := BS 0 d115_l0
private theorem d115_ok : checkDesubTree certSigmaS1Tbl h114_st A0 d115 = true := checkDesubTree_branchS_of rfl d115_l0_ok
private def h114 : HereWit := HD d115
private theorem h114_ok : checkHereWit certSigmaS1Tbl st_1926 3 [F,T,T,F] h114 = true := checkHereWit_deadDesub_of (st' := h114_st) rfl d115_ok
private def h127 : HereWit := (DF 2)
private theorem h127_ok : checkHereWit certSigmaS1Tbl st_1926 3 [F,F,T,T,F] h127 = true := rfl
private def t128 : ShortTree := PF
private theorem t128_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,F,F,T,T,F] t128 = true := rfl
private def h130 : HereWit := (HS (SW 2151 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h130_ok : checkHereWit certSigmaS1Tbl st_1926 3 [T,F,F,T,T,F] h130 = true := rfl
private def h132_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,F,T,F,F,T,T,F,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,F,T,T,F,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,F,T,T,F,F]] [F] [])] 7)
private def d133_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d133_tl_ok : checkDesubChildren certSigmaS1Tbl h132_st A0 0 T 10 d133_tl = true := rfl
private def d134 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d134_ok : checkDesubTree certSigmaS1Tbl h132_st (A0.setS 0 9) d134 = true := rfl
private def d133_l9 : List DesubTree := d134 :: d133_tl
private theorem d133_l9_ok : checkDesubChildren certSigmaS1Tbl h132_st A0 0 T 9 d133_l9 = true := checkDesubChildren_cons_of d134_ok d133_tl_ok
private def d135 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d135_ok : checkDesubTree certSigmaS1Tbl h132_st (A0.setS 0 8) d135 = true := rfl
private def d133_l8 : List DesubTree := d135 :: d133_l9
private theorem d133_l8_ok : checkDesubChildren certSigmaS1Tbl h132_st A0 0 T 8 d133_l8 = true := checkDesubChildren_cons_of d135_ok d133_l9_ok
private def d136 : DesubTree := (DL 0)
private theorem d136_ok : checkDesubTree certSigmaS1Tbl h132_st (A0.setS 0 7) d136 = true := rfl
private def d133_l7 : List DesubTree := d136 :: d133_l8
private theorem d133_l7_ok : checkDesubChildren certSigmaS1Tbl h132_st A0 0 T 7 d133_l7 = true := checkDesubChildren_cons_of d136_ok d133_l8_ok
private def d137 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d137_ok : checkDesubTree certSigmaS1Tbl h132_st (A0.setS 0 6) d137 = true := rfl
private def d133_l6 : List DesubTree := d137 :: d133_l7
private theorem d133_l6_ok : checkDesubChildren certSigmaS1Tbl h132_st A0 0 T 6 d133_l6 = true := checkDesubChildren_cons_of d137_ok d133_l7_ok
private def d138 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d138_ok : checkDesubTree certSigmaS1Tbl h132_st (A0.setS 0 5) d138 = true := rfl
private def d133_l5 : List DesubTree := d138 :: d133_l6
private theorem d133_l5_ok : checkDesubChildren certSigmaS1Tbl h132_st A0 0 T 5 d133_l5 = true := checkDesubChildren_cons_of d138_ok d133_l6_ok
private def d139 : DesubTree := (DL 0)
private theorem d139_ok : checkDesubTree certSigmaS1Tbl h132_st (A0.setS 0 4) d139 = true := rfl
private def d133_l4 : List DesubTree := d139 :: d133_l5
private theorem d133_l4_ok : checkDesubChildren certSigmaS1Tbl h132_st A0 0 T 4 d133_l4 = true := checkDesubChildren_cons_of d139_ok d133_l5_ok
private def d140 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d140_ok : checkDesubTree certSigmaS1Tbl h132_st (A0.setS 0 3) d140 = true := rfl
private def d133_l3 : List DesubTree := d140 :: d133_l4
private theorem d133_l3_ok : checkDesubChildren certSigmaS1Tbl h132_st A0 0 T 3 d133_l3 = true := checkDesubChildren_cons_of d140_ok d133_l4_ok
private def d141 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d141_ok : checkDesubTree certSigmaS1Tbl h132_st (A0.setS 0 2) d141 = true := rfl
private def d133_l2 : List DesubTree := d141 :: d133_l3
private theorem d133_l2_ok : checkDesubChildren certSigmaS1Tbl h132_st A0 0 T 2 d133_l2 = true := checkDesubChildren_cons_of d141_ok d133_l3_ok
private def d142 : DesubTree := (DL 0)
private theorem d142_ok : checkDesubTree certSigmaS1Tbl h132_st (A0.setS 0 1) d142 = true := rfl
private def d133_l1 : List DesubTree := d142 :: d133_l2
private theorem d133_l1_ok : checkDesubChildren certSigmaS1Tbl h132_st A0 0 T 1 d133_l1 = true := checkDesubChildren_cons_of d142_ok d133_l2_ok
private def d143 : DesubTree := (DL 0)
private theorem d143_ok : checkDesubTree certSigmaS1Tbl h132_st (A0.setS 0 0) d143 = true := rfl
private def d133_l0 : List DesubTree := d143 :: d133_l1
private theorem d133_l0_ok : checkDesubChildren certSigmaS1Tbl h132_st A0 0 T 0 d133_l0 = true := checkDesubChildren_cons_of d143_ok d133_l1_ok
private def d133 : DesubTree := BS 0 d133_l0
private theorem d133_ok : checkDesubTree certSigmaS1Tbl h132_st A0 d133 = true := checkDesubTree_branchS_of rfl d133_l0_ok
private def h132 : HereWit := HD d133
private theorem h132_ok : checkHereWit certSigmaS1Tbl st_1926 3 [F,T,F,F,T,T,F] h132 = true := checkHereWit_deadDesub_of (st' := h132_st) rfl d133_ok
private def h145 : HereWit := (DF 2)
private theorem h145_ok : checkHereWit certSigmaS1Tbl st_1926 3 [F,F,T,F,F,T,T,F] h145 = true := rfl
private def t146 : ShortTree := PF
private theorem t146_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,F,F,T,F,F,T,T,F] t146 = true := rfl
private def h148 : HereWit := (DF 2)
private theorem h148_ok : checkHereWit certSigmaS1Tbl st_1926 3 [T,F,F,T,F,F,T,T,F] h148 = true := rfl
private def t149 : ShortTree := PF
private theorem t149_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,T,F,F,T,F,F,T,T,F] t149 = true := rfl
private def h151_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F,F,T,T,F,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,T,F,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,F,F,T,T,F,F]] [F] [])] 7)
private def d152_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d152_tl_ok : checkDesubChildren certSigmaS1Tbl h151_st A0 0 T 10 d152_tl = true := rfl
private def d153 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d153_ok : checkDesubTree certSigmaS1Tbl h151_st (A0.setS 0 9) d153 = true := rfl
private def d152_l9 : List DesubTree := d153 :: d152_tl
private theorem d152_l9_ok : checkDesubChildren certSigmaS1Tbl h151_st A0 0 T 9 d152_l9 = true := checkDesubChildren_cons_of d153_ok d152_tl_ok
private def d154 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d154_ok : checkDesubTree certSigmaS1Tbl h151_st (A0.setS 0 8) d154 = true := rfl
private def d152_l8 : List DesubTree := d154 :: d152_l9
private theorem d152_l8_ok : checkDesubChildren certSigmaS1Tbl h151_st A0 0 T 8 d152_l8 = true := checkDesubChildren_cons_of d154_ok d152_l9_ok
private def d155 : DesubTree := (DL 0)
private theorem d155_ok : checkDesubTree certSigmaS1Tbl h151_st (A0.setS 0 7) d155 = true := rfl
private def d152_l7 : List DesubTree := d155 :: d152_l8
private theorem d152_l7_ok : checkDesubChildren certSigmaS1Tbl h151_st A0 0 T 7 d152_l7 = true := checkDesubChildren_cons_of d155_ok d152_l8_ok
private def d156 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d156_ok : checkDesubTree certSigmaS1Tbl h151_st (A0.setS 0 6) d156 = true := rfl
private def d152_l6 : List DesubTree := d156 :: d152_l7
private theorem d152_l6_ok : checkDesubChildren certSigmaS1Tbl h151_st A0 0 T 6 d152_l6 = true := checkDesubChildren_cons_of d156_ok d152_l7_ok
private def d157 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d157_ok : checkDesubTree certSigmaS1Tbl h151_st (A0.setS 0 5) d157 = true := rfl
private def d152_l5 : List DesubTree := d157 :: d152_l6
private theorem d152_l5_ok : checkDesubChildren certSigmaS1Tbl h151_st A0 0 T 5 d152_l5 = true := checkDesubChildren_cons_of d157_ok d152_l6_ok
private def d158 : DesubTree := (DL 0)
private theorem d158_ok : checkDesubTree certSigmaS1Tbl h151_st (A0.setS 0 4) d158 = true := rfl
private def d152_l4 : List DesubTree := d158 :: d152_l5
private theorem d152_l4_ok : checkDesubChildren certSigmaS1Tbl h151_st A0 0 T 4 d152_l4 = true := checkDesubChildren_cons_of d158_ok d152_l5_ok
private def d159 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d159_ok : checkDesubTree certSigmaS1Tbl h151_st (A0.setS 0 3) d159 = true := rfl
private def d152_l3 : List DesubTree := d159 :: d152_l4
private theorem d152_l3_ok : checkDesubChildren certSigmaS1Tbl h151_st A0 0 T 3 d152_l3 = true := checkDesubChildren_cons_of d159_ok d152_l4_ok
private def d160 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d160_ok : checkDesubTree certSigmaS1Tbl h151_st (A0.setS 0 2) d160 = true := rfl
private def d152_l2 : List DesubTree := d160 :: d152_l3
private theorem d152_l2_ok : checkDesubChildren certSigmaS1Tbl h151_st A0 0 T 2 d152_l2 = true := checkDesubChildren_cons_of d160_ok d152_l3_ok
private def d161 : DesubTree := (DL 0)
private theorem d161_ok : checkDesubTree certSigmaS1Tbl h151_st (A0.setS 0 1) d161 = true := rfl
private def d152_l1 : List DesubTree := d161 :: d152_l2
private theorem d152_l1_ok : checkDesubChildren certSigmaS1Tbl h151_st A0 0 T 1 d152_l1 = true := checkDesubChildren_cons_of d161_ok d152_l2_ok
private def d162 : DesubTree := (DL 0)
private theorem d162_ok : checkDesubTree certSigmaS1Tbl h151_st (A0.setS 0 0) d162 = true := rfl
private def d152_l0 : List DesubTree := d162 :: d152_l1
private theorem d152_l0_ok : checkDesubChildren certSigmaS1Tbl h151_st A0 0 T 0 d152_l0 = true := checkDesubChildren_cons_of d162_ok d152_l1_ok
private def d152 : DesubTree := BS 0 d152_l0
private theorem d152_ok : checkDesubTree certSigmaS1Tbl h151_st A0 d152 = true := checkDesubTree_branchS_of rfl d152_l0_ok
private def h151 : HereWit := HD d152
private theorem h151_ok : checkHereWit certSigmaS1Tbl st_1926 3 [T,T,F,F,T,F,F,T,T,F] h151 = true := checkHereWit_deadDesub_of (st' := h151_st) rfl d152_ok
private def h164_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,T,F,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,T,F,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,T,F,F,T,F,F,T,T,F,F]] [F] [])] 7)
private def d165_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d165_tl_ok : checkDesubChildren certSigmaS1Tbl h164_st A0 0 T 10 d165_tl = true := rfl
private def d166 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d166_ok : checkDesubTree certSigmaS1Tbl h164_st (A0.setS 0 9) d166 = true := rfl
private def d165_l9 : List DesubTree := d166 :: d165_tl
private theorem d165_l9_ok : checkDesubChildren certSigmaS1Tbl h164_st A0 0 T 9 d165_l9 = true := checkDesubChildren_cons_of d166_ok d165_tl_ok
private def d167 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d167_ok : checkDesubTree certSigmaS1Tbl h164_st (A0.setS 0 8) d167 = true := rfl
private def d165_l8 : List DesubTree := d167 :: d165_l9
private theorem d165_l8_ok : checkDesubChildren certSigmaS1Tbl h164_st A0 0 T 8 d165_l8 = true := checkDesubChildren_cons_of d167_ok d165_l9_ok
private def d168 : DesubTree := (DL 0)
private theorem d168_ok : checkDesubTree certSigmaS1Tbl h164_st (A0.setS 0 7) d168 = true := rfl
private def d165_l7 : List DesubTree := d168 :: d165_l8
private theorem d165_l7_ok : checkDesubChildren certSigmaS1Tbl h164_st A0 0 T 7 d165_l7 = true := checkDesubChildren_cons_of d168_ok d165_l8_ok
private def d169 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d169_ok : checkDesubTree certSigmaS1Tbl h164_st (A0.setS 0 6) d169 = true := rfl
private def d165_l6 : List DesubTree := d169 :: d165_l7
private theorem d165_l6_ok : checkDesubChildren certSigmaS1Tbl h164_st A0 0 T 6 d165_l6 = true := checkDesubChildren_cons_of d169_ok d165_l7_ok
private def d170 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d170_ok : checkDesubTree certSigmaS1Tbl h164_st (A0.setS 0 5) d170 = true := rfl
private def d165_l5 : List DesubTree := d170 :: d165_l6
private theorem d165_l5_ok : checkDesubChildren certSigmaS1Tbl h164_st A0 0 T 5 d165_l5 = true := checkDesubChildren_cons_of d170_ok d165_l6_ok
private def d171 : DesubTree := (DL 0)
private theorem d171_ok : checkDesubTree certSigmaS1Tbl h164_st (A0.setS 0 4) d171 = true := rfl
private def d165_l4 : List DesubTree := d171 :: d165_l5
private theorem d165_l4_ok : checkDesubChildren certSigmaS1Tbl h164_st A0 0 T 4 d165_l4 = true := checkDesubChildren_cons_of d171_ok d165_l5_ok
private def d172 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d172_ok : checkDesubTree certSigmaS1Tbl h164_st (A0.setS 0 3) d172 = true := rfl
private def d165_l3 : List DesubTree := d172 :: d165_l4
private theorem d165_l3_ok : checkDesubChildren certSigmaS1Tbl h164_st A0 0 T 3 d165_l3 = true := checkDesubChildren_cons_of d172_ok d165_l4_ok
private def d173 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d173_ok : checkDesubTree certSigmaS1Tbl h164_st (A0.setS 0 2) d173 = true := rfl
private def d165_l2 : List DesubTree := d173 :: d165_l3
private theorem d165_l2_ok : checkDesubChildren certSigmaS1Tbl h164_st A0 0 T 2 d165_l2 = true := checkDesubChildren_cons_of d173_ok d165_l3_ok
private def d174 : DesubTree := (DL 0)
private theorem d174_ok : checkDesubTree certSigmaS1Tbl h164_st (A0.setS 0 1) d174 = true := rfl
private def d165_l1 : List DesubTree := d174 :: d165_l2
private theorem d165_l1_ok : checkDesubChildren certSigmaS1Tbl h164_st A0 0 T 1 d165_l1 = true := checkDesubChildren_cons_of d174_ok d165_l2_ok
private def d175 : DesubTree := (DL 0)
private theorem d175_ok : checkDesubTree certSigmaS1Tbl h164_st (A0.setS 0 0) d175 = true := rfl
private def d165_l0 : List DesubTree := d175 :: d165_l1
private theorem d165_l0_ok : checkDesubChildren certSigmaS1Tbl h164_st A0 0 T 0 d165_l0 = true := checkDesubChildren_cons_of d175_ok d165_l1_ok
private def d165 : DesubTree := BS 0 d165_l0
private theorem d165_ok : checkDesubTree certSigmaS1Tbl h164_st A0 d165 = true := checkDesubTree_branchS_of rfl d165_l0_ok
private def h164 : HereWit := HD d165
private theorem h164_ok : checkHereWit certSigmaS1Tbl st_1926 3 [F,T,T,F,F,T,F,F,T,T,F] h164 = true := checkHereWit_deadDesub_of (st' := h164_st) rfl d165_ok
private def t176 : ShortTree := (SL (DF 2))
private theorem t176_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,F,T,T,F,F,T,F,F,T,T,F] t176 = true := rfl
private def t177 : ShortTree := PF
private theorem t177_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,F,T,T,F,F,T,F,F,T,T,F] t177 = true := rfl
private def t163 : ShortTree := SN (some h164) t176 t177
private theorem t163_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,T,T,F,F,T,F,F,T,T,F] t163 = true := checkShortTree_node_of h164_ok t176_ok t177_ok
private def t178 : ShortTree := PF
private theorem t178_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,T,T,F,F,T,F,F,T,T,F] t178 = true := rfl
private def t150 : ShortTree := SN (some h151) t163 t178
private theorem t150_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,T,F,F,T,F,F,T,T,F] t150 = true := checkShortTree_node_of h151_ok t163_ok t178_ok
private def t147 : ShortTree := SN (some h148) t149 t150
private theorem t147_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,F,F,T,F,F,T,T,F] t147 = true := checkShortTree_node_of h148_ok t149_ok t150_ok
private def t144 : ShortTree := SN (some h145) t146 t147
private theorem t144_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,F,T,F,F,T,T,F] t144 = true := checkShortTree_node_of h145_ok t146_ok t147_ok
private def t179 : ShortTree := PF
private theorem t179_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,F,T,F,F,T,T,F] t179 = true := rfl
private def t131 : ShortTree := SN (some h132) t144 t179
private theorem t131_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,T,F,F,T,T,F] t131 = true := checkShortTree_node_of h132_ok t144_ok t179_ok
private def h181_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,T,F,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F]] [F] [])] 7)
private def d182_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d182_tl_ok : checkDesubChildren certSigmaS1Tbl h181_st A0 0 T 10 d182_tl = true := rfl
private def d183 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d183_ok : checkDesubTree certSigmaS1Tbl h181_st (A0.setS 0 9) d183 = true := rfl
private def d182_l9 : List DesubTree := d183 :: d182_tl
private theorem d182_l9_ok : checkDesubChildren certSigmaS1Tbl h181_st A0 0 T 9 d182_l9 = true := checkDesubChildren_cons_of d183_ok d182_tl_ok
private def d184 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d184_ok : checkDesubTree certSigmaS1Tbl h181_st (A0.setS 0 8) d184 = true := rfl
private def d182_l8 : List DesubTree := d184 :: d182_l9
private theorem d182_l8_ok : checkDesubChildren certSigmaS1Tbl h181_st A0 0 T 8 d182_l8 = true := checkDesubChildren_cons_of d184_ok d182_l9_ok
private def d185 : DesubTree := (DL 0)
private theorem d185_ok : checkDesubTree certSigmaS1Tbl h181_st (A0.setS 0 7) d185 = true := rfl
private def d182_l7 : List DesubTree := d185 :: d182_l8
private theorem d182_l7_ok : checkDesubChildren certSigmaS1Tbl h181_st A0 0 T 7 d182_l7 = true := checkDesubChildren_cons_of d185_ok d182_l8_ok
private def d186 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d186_ok : checkDesubTree certSigmaS1Tbl h181_st (A0.setS 0 6) d186 = true := rfl
private def d182_l6 : List DesubTree := d186 :: d182_l7
private theorem d182_l6_ok : checkDesubChildren certSigmaS1Tbl h181_st A0 0 T 6 d182_l6 = true := checkDesubChildren_cons_of d186_ok d182_l7_ok
private def d187 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d187_ok : checkDesubTree certSigmaS1Tbl h181_st (A0.setS 0 5) d187 = true := rfl
private def d182_l5 : List DesubTree := d187 :: d182_l6
private theorem d182_l5_ok : checkDesubChildren certSigmaS1Tbl h181_st A0 0 T 5 d182_l5 = true := checkDesubChildren_cons_of d187_ok d182_l6_ok
private def d188 : DesubTree := (DL 0)
private theorem d188_ok : checkDesubTree certSigmaS1Tbl h181_st (A0.setS 0 4) d188 = true := rfl
private def d182_l4 : List DesubTree := d188 :: d182_l5
private theorem d182_l4_ok : checkDesubChildren certSigmaS1Tbl h181_st A0 0 T 4 d182_l4 = true := checkDesubChildren_cons_of d188_ok d182_l5_ok
private def d189 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d189_ok : checkDesubTree certSigmaS1Tbl h181_st (A0.setS 0 3) d189 = true := rfl
private def d182_l3 : List DesubTree := d189 :: d182_l4
private theorem d182_l3_ok : checkDesubChildren certSigmaS1Tbl h181_st A0 0 T 3 d182_l3 = true := checkDesubChildren_cons_of d189_ok d182_l4_ok
private def d190 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d190_ok : checkDesubTree certSigmaS1Tbl h181_st (A0.setS 0 2) d190 = true := rfl
private def d182_l2 : List DesubTree := d190 :: d182_l3
private theorem d182_l2_ok : checkDesubChildren certSigmaS1Tbl h181_st A0 0 T 2 d182_l2 = true := checkDesubChildren_cons_of d190_ok d182_l3_ok
private def d191 : DesubTree := (DL 0)
private theorem d191_ok : checkDesubTree certSigmaS1Tbl h181_st (A0.setS 0 1) d191 = true := rfl
private def d182_l1 : List DesubTree := d191 :: d182_l2
private theorem d182_l1_ok : checkDesubChildren certSigmaS1Tbl h181_st A0 0 T 1 d182_l1 = true := checkDesubChildren_cons_of d191_ok d182_l2_ok
private def d192 : DesubTree := (DL 0)
private theorem d192_ok : checkDesubTree certSigmaS1Tbl h181_st (A0.setS 0 0) d192 = true := rfl
private def d182_l0 : List DesubTree := d192 :: d182_l1
private theorem d182_l0_ok : checkDesubChildren certSigmaS1Tbl h181_st A0 0 T 0 d182_l0 = true := checkDesubChildren_cons_of d192_ok d182_l1_ok
private def d182 : DesubTree := BS 0 d182_l0
private theorem d182_ok : checkDesubTree certSigmaS1Tbl h181_st A0 d182 = true := checkDesubTree_branchS_of rfl d182_l0_ok
private def h181 : HereWit := HD d182
private theorem h181_ok : checkHereWit certSigmaS1Tbl st_1926 3 [T,T,F,F,T,T,F] h181 = true := checkHereWit_deadDesub_of (st' := h181_st) rfl d182_ok
private def h194 : HereWit := (DF 2)
private theorem h194_ok : checkHereWit certSigmaS1Tbl st_1926 3 [F,T,T,F,F,T,T,F] h194 = true := rfl
private def t195 : ShortTree := PF
private theorem t195_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,F,T,T,F,F,T,T,F] t195 = true := rfl
private def h197_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,T,T,F,F,T,T,F,F]] [F] [])] 7)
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
private theorem h197_ok : checkHereWit certSigmaS1Tbl st_1926 3 [T,F,T,T,F,F,T,T,F] h197 = true := checkHereWit_deadDesub_of (st' := h197_st) rfl d198_ok
private def h210_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,T,T,F,F,T,T,F,F]] [F] [])] 7)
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
private theorem h210_ok : checkHereWit certSigmaS1Tbl st_1926 3 [F,T,F,T,T,F,F,T,T,F] h210 = true := checkHereWit_deadDesub_of (st' := h210_st) rfl d211_ok
private def t222 : ShortTree := (SN (some (DF 2)) PF (SL (HS (SW 2152 0 1 2 0 [2,0,1,3,5,4,6,7,8]))))
private theorem t222_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,F,T,F,T,T,F,F,T,T,F] t222 = true := rfl
private def t223 : ShortTree := PF
private theorem t223_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,F,T,F,T,T,F,F,T,T,F] t223 = true := rfl
private def t209 : ShortTree := SN (some h210) t222 t223
private theorem t209_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,T,F,T,T,F,F,T,T,F] t209 = true := checkShortTree_node_of h210_ok t222_ok t223_ok
private def t224 : ShortTree := PF
private theorem t224_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,T,F,T,T,F,F,T,T,F] t224 = true := rfl
private def t196 : ShortTree := SN (some h197) t209 t224
private theorem t196_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,F,T,T,F,F,T,T,F] t196 = true := checkShortTree_node_of h197_ok t209_ok t224_ok
private def t193 : ShortTree := SN (some h194) t195 t196
private theorem t193_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,T,T,F,F,T,T,F] t193 = true := checkShortTree_node_of h194_ok t195_ok t196_ok
private def t225 : ShortTree := PF
private theorem t225_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,T,T,F,F,T,T,F] t225 = true := rfl
private def t180 : ShortTree := SN (some h181) t193 t225
private theorem t180_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,T,F,F,T,T,F] t180 = true := checkShortTree_node_of h181_ok t193_ok t225_ok
private def t129 : ShortTree := SN (some h130) t131 t180
private theorem t129_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,F,F,T,T,F] t129 = true := checkShortTree_node_of h130_ok t131_ok t180_ok
private def t126 : ShortTree := SN (some h127) t128 t129
private theorem t126_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,F,T,T,F] t126 = true := checkShortTree_node_of h127_ok t128_ok t129_ok
private def h227 : HereWit := (HS (SW 2153 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h227_ok : checkHereWit certSigmaS1Tbl st_1926 3 [T,F,T,T,F] h227 = true := rfl
private def h229_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,F,T,F,T,T,F,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,T,T,F,F]] [F] [])] 7)
private def d230_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d230_tl_ok : checkDesubChildren certSigmaS1Tbl h229_st A0 0 T 10 d230_tl = true := rfl
private def d231 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d231_ok : checkDesubTree certSigmaS1Tbl h229_st (A0.setS 0 9) d231 = true := rfl
private def d230_l9 : List DesubTree := d231 :: d230_tl
private theorem d230_l9_ok : checkDesubChildren certSigmaS1Tbl h229_st A0 0 T 9 d230_l9 = true := checkDesubChildren_cons_of d231_ok d230_tl_ok
private def d232 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d232_ok : checkDesubTree certSigmaS1Tbl h229_st (A0.setS 0 8) d232 = true := rfl
private def d230_l8 : List DesubTree := d232 :: d230_l9
private theorem d230_l8_ok : checkDesubChildren certSigmaS1Tbl h229_st A0 0 T 8 d230_l8 = true := checkDesubChildren_cons_of d232_ok d230_l9_ok
private def d233 : DesubTree := (DL 0)
private theorem d233_ok : checkDesubTree certSigmaS1Tbl h229_st (A0.setS 0 7) d233 = true := rfl
private def d230_l7 : List DesubTree := d233 :: d230_l8
private theorem d230_l7_ok : checkDesubChildren certSigmaS1Tbl h229_st A0 0 T 7 d230_l7 = true := checkDesubChildren_cons_of d233_ok d230_l8_ok
private def d234 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d234_ok : checkDesubTree certSigmaS1Tbl h229_st (A0.setS 0 6) d234 = true := rfl
private def d230_l6 : List DesubTree := d234 :: d230_l7
private theorem d230_l6_ok : checkDesubChildren certSigmaS1Tbl h229_st A0 0 T 6 d230_l6 = true := checkDesubChildren_cons_of d234_ok d230_l7_ok
private def d235 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d235_ok : checkDesubTree certSigmaS1Tbl h229_st (A0.setS 0 5) d235 = true := rfl
private def d230_l5 : List DesubTree := d235 :: d230_l6
private theorem d230_l5_ok : checkDesubChildren certSigmaS1Tbl h229_st A0 0 T 5 d230_l5 = true := checkDesubChildren_cons_of d235_ok d230_l6_ok
private def d236 : DesubTree := (DL 0)
private theorem d236_ok : checkDesubTree certSigmaS1Tbl h229_st (A0.setS 0 4) d236 = true := rfl
private def d230_l4 : List DesubTree := d236 :: d230_l5
private theorem d230_l4_ok : checkDesubChildren certSigmaS1Tbl h229_st A0 0 T 4 d230_l4 = true := checkDesubChildren_cons_of d236_ok d230_l5_ok
private def d237 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d237_ok : checkDesubTree certSigmaS1Tbl h229_st (A0.setS 0 3) d237 = true := rfl
private def d230_l3 : List DesubTree := d237 :: d230_l4
private theorem d230_l3_ok : checkDesubChildren certSigmaS1Tbl h229_st A0 0 T 3 d230_l3 = true := checkDesubChildren_cons_of d237_ok d230_l4_ok
private def d238 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d238_ok : checkDesubTree certSigmaS1Tbl h229_st (A0.setS 0 2) d238 = true := rfl
private def d230_l2 : List DesubTree := d238 :: d230_l3
private theorem d230_l2_ok : checkDesubChildren certSigmaS1Tbl h229_st A0 0 T 2 d230_l2 = true := checkDesubChildren_cons_of d238_ok d230_l3_ok
private def d239 : DesubTree := (DL 0)
private theorem d239_ok : checkDesubTree certSigmaS1Tbl h229_st (A0.setS 0 1) d239 = true := rfl
private def d230_l1 : List DesubTree := d239 :: d230_l2
private theorem d230_l1_ok : checkDesubChildren certSigmaS1Tbl h229_st A0 0 T 1 d230_l1 = true := checkDesubChildren_cons_of d239_ok d230_l2_ok
private def d240 : DesubTree := (DL 0)
private theorem d240_ok : checkDesubTree certSigmaS1Tbl h229_st (A0.setS 0 0) d240 = true := rfl
private def d230_l0 : List DesubTree := d240 :: d230_l1
private theorem d230_l0_ok : checkDesubChildren certSigmaS1Tbl h229_st A0 0 T 0 d230_l0 = true := checkDesubChildren_cons_of d240_ok d230_l1_ok
private def d230 : DesubTree := BS 0 d230_l0
private theorem d230_ok : checkDesubTree certSigmaS1Tbl h229_st A0 d230 = true := checkDesubTree_branchS_of rfl d230_l0_ok
private def h229 : HereWit := HD d230
private theorem h229_ok : checkHereWit certSigmaS1Tbl st_1926 3 [F,T,F,T,T,F] h229 = true := checkHereWit_deadDesub_of (st' := h229_st) rfl d230_ok
private def h242 : HereWit := (DF 2)
private theorem h242_ok : checkHereWit certSigmaS1Tbl st_1926 3 [F,F,T,F,T,T,F] h242 = true := rfl
private def t243 : ShortTree := PF
private theorem t243_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,F,F,T,F,T,T,F] t243 = true := rfl
private def h245_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,F,T,F,T,T,F,F]] [F] [])] 7)
private def d246_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d246_tl_ok : checkDesubChildren certSigmaS1Tbl h245_st A0 0 T 10 d246_tl = true := rfl
private def d247 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d247_ok : checkDesubTree certSigmaS1Tbl h245_st (A0.setS 0 9) d247 = true := rfl
private def d246_l9 : List DesubTree := d247 :: d246_tl
private theorem d246_l9_ok : checkDesubChildren certSigmaS1Tbl h245_st A0 0 T 9 d246_l9 = true := checkDesubChildren_cons_of d247_ok d246_tl_ok
private def d248 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d248_ok : checkDesubTree certSigmaS1Tbl h245_st (A0.setS 0 8) d248 = true := rfl
private def d246_l8 : List DesubTree := d248 :: d246_l9
private theorem d246_l8_ok : checkDesubChildren certSigmaS1Tbl h245_st A0 0 T 8 d246_l8 = true := checkDesubChildren_cons_of d248_ok d246_l9_ok
private def d249 : DesubTree := (DL 0)
private theorem d249_ok : checkDesubTree certSigmaS1Tbl h245_st (A0.setS 0 7) d249 = true := rfl
private def d246_l7 : List DesubTree := d249 :: d246_l8
private theorem d246_l7_ok : checkDesubChildren certSigmaS1Tbl h245_st A0 0 T 7 d246_l7 = true := checkDesubChildren_cons_of d249_ok d246_l8_ok
private def d250 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d250_ok : checkDesubTree certSigmaS1Tbl h245_st (A0.setS 0 6) d250 = true := rfl
private def d246_l6 : List DesubTree := d250 :: d246_l7
private theorem d246_l6_ok : checkDesubChildren certSigmaS1Tbl h245_st A0 0 T 6 d246_l6 = true := checkDesubChildren_cons_of d250_ok d246_l7_ok
private def d251 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d251_ok : checkDesubTree certSigmaS1Tbl h245_st (A0.setS 0 5) d251 = true := rfl
private def d246_l5 : List DesubTree := d251 :: d246_l6
private theorem d246_l5_ok : checkDesubChildren certSigmaS1Tbl h245_st A0 0 T 5 d246_l5 = true := checkDesubChildren_cons_of d251_ok d246_l6_ok
private def d252 : DesubTree := (DL 0)
private theorem d252_ok : checkDesubTree certSigmaS1Tbl h245_st (A0.setS 0 4) d252 = true := rfl
private def d246_l4 : List DesubTree := d252 :: d246_l5
private theorem d246_l4_ok : checkDesubChildren certSigmaS1Tbl h245_st A0 0 T 4 d246_l4 = true := checkDesubChildren_cons_of d252_ok d246_l5_ok
private def d253 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d253_ok : checkDesubTree certSigmaS1Tbl h245_st (A0.setS 0 3) d253 = true := rfl
private def d246_l3 : List DesubTree := d253 :: d246_l4
private theorem d246_l3_ok : checkDesubChildren certSigmaS1Tbl h245_st A0 0 T 3 d246_l3 = true := checkDesubChildren_cons_of d253_ok d246_l4_ok
private def d254 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d254_ok : checkDesubTree certSigmaS1Tbl h245_st (A0.setS 0 2) d254 = true := rfl
private def d246_l2 : List DesubTree := d254 :: d246_l3
private theorem d246_l2_ok : checkDesubChildren certSigmaS1Tbl h245_st A0 0 T 2 d246_l2 = true := checkDesubChildren_cons_of d254_ok d246_l3_ok
private def d255 : DesubTree := (DL 0)
private theorem d255_ok : checkDesubTree certSigmaS1Tbl h245_st (A0.setS 0 1) d255 = true := rfl
private def d246_l1 : List DesubTree := d255 :: d246_l2
private theorem d246_l1_ok : checkDesubChildren certSigmaS1Tbl h245_st A0 0 T 1 d246_l1 = true := checkDesubChildren_cons_of d255_ok d246_l2_ok
private def d256 : DesubTree := (DL 0)
private theorem d256_ok : checkDesubTree certSigmaS1Tbl h245_st (A0.setS 0 0) d256 = true := rfl
private def d246_l0 : List DesubTree := d256 :: d246_l1
private theorem d246_l0_ok : checkDesubChildren certSigmaS1Tbl h245_st A0 0 T 0 d246_l0 = true := checkDesubChildren_cons_of d256_ok d246_l1_ok
private def d246 : DesubTree := BS 0 d246_l0
private theorem d246_ok : checkDesubTree certSigmaS1Tbl h245_st A0 d246 = true := checkDesubTree_branchS_of rfl d246_l0_ok
private def h245 : HereWit := HD d246
private theorem h245_ok : checkHereWit certSigmaS1Tbl st_1926 3 [T,F,F,T,F,T,T,F] h245 = true := checkHereWit_deadDesub_of (st' := h245_st) rfl d246_ok
private def h258_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,F,T,F,T,T,F,F]] [F] [])] 7)
private def d259_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d259_tl_ok : checkDesubChildren certSigmaS1Tbl h258_st A0 0 T 10 d259_tl = true := rfl
private def d260 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d260_ok : checkDesubTree certSigmaS1Tbl h258_st (A0.setS 0 9) d260 = true := rfl
private def d259_l9 : List DesubTree := d260 :: d259_tl
private theorem d259_l9_ok : checkDesubChildren certSigmaS1Tbl h258_st A0 0 T 9 d259_l9 = true := checkDesubChildren_cons_of d260_ok d259_tl_ok
private def d261 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d261_ok : checkDesubTree certSigmaS1Tbl h258_st (A0.setS 0 8) d261 = true := rfl
private def d259_l8 : List DesubTree := d261 :: d259_l9
private theorem d259_l8_ok : checkDesubChildren certSigmaS1Tbl h258_st A0 0 T 8 d259_l8 = true := checkDesubChildren_cons_of d261_ok d259_l9_ok
private def d262 : DesubTree := (DL 0)
private theorem d262_ok : checkDesubTree certSigmaS1Tbl h258_st (A0.setS 0 7) d262 = true := rfl
private def d259_l7 : List DesubTree := d262 :: d259_l8
private theorem d259_l7_ok : checkDesubChildren certSigmaS1Tbl h258_st A0 0 T 7 d259_l7 = true := checkDesubChildren_cons_of d262_ok d259_l8_ok
private def d263 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d263_ok : checkDesubTree certSigmaS1Tbl h258_st (A0.setS 0 6) d263 = true := rfl
private def d259_l6 : List DesubTree := d263 :: d259_l7
private theorem d259_l6_ok : checkDesubChildren certSigmaS1Tbl h258_st A0 0 T 6 d259_l6 = true := checkDesubChildren_cons_of d263_ok d259_l7_ok
private def d264 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d264_ok : checkDesubTree certSigmaS1Tbl h258_st (A0.setS 0 5) d264 = true := rfl
private def d259_l5 : List DesubTree := d264 :: d259_l6
private theorem d259_l5_ok : checkDesubChildren certSigmaS1Tbl h258_st A0 0 T 5 d259_l5 = true := checkDesubChildren_cons_of d264_ok d259_l6_ok
private def d265 : DesubTree := (DL 0)
private theorem d265_ok : checkDesubTree certSigmaS1Tbl h258_st (A0.setS 0 4) d265 = true := rfl
private def d259_l4 : List DesubTree := d265 :: d259_l5
private theorem d259_l4_ok : checkDesubChildren certSigmaS1Tbl h258_st A0 0 T 4 d259_l4 = true := checkDesubChildren_cons_of d265_ok d259_l5_ok
private def d266 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d266_ok : checkDesubTree certSigmaS1Tbl h258_st (A0.setS 0 3) d266 = true := rfl
private def d259_l3 : List DesubTree := d266 :: d259_l4
private theorem d259_l3_ok : checkDesubChildren certSigmaS1Tbl h258_st A0 0 T 3 d259_l3 = true := checkDesubChildren_cons_of d266_ok d259_l4_ok
private def d267 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d267_ok : checkDesubTree certSigmaS1Tbl h258_st (A0.setS 0 2) d267 = true := rfl
private def d259_l2 : List DesubTree := d267 :: d259_l3
private theorem d259_l2_ok : checkDesubChildren certSigmaS1Tbl h258_st A0 0 T 2 d259_l2 = true := checkDesubChildren_cons_of d267_ok d259_l3_ok
private def d268 : DesubTree := (DL 0)
private theorem d268_ok : checkDesubTree certSigmaS1Tbl h258_st (A0.setS 0 1) d268 = true := rfl
private def d259_l1 : List DesubTree := d268 :: d259_l2
private theorem d259_l1_ok : checkDesubChildren certSigmaS1Tbl h258_st A0 0 T 1 d259_l1 = true := checkDesubChildren_cons_of d268_ok d259_l2_ok
private def d269 : DesubTree := (DL 0)
private theorem d269_ok : checkDesubTree certSigmaS1Tbl h258_st (A0.setS 0 0) d269 = true := rfl
private def d259_l0 : List DesubTree := d269 :: d259_l1
private theorem d259_l0_ok : checkDesubChildren certSigmaS1Tbl h258_st A0 0 T 0 d259_l0 = true := checkDesubChildren_cons_of d269_ok d259_l1_ok
private def d259 : DesubTree := BS 0 d259_l0
private theorem d259_ok : checkDesubTree certSigmaS1Tbl h258_st A0 d259 = true := checkDesubTree_branchS_of rfl d259_l0_ok
private def h258 : HereWit := HD d259
private theorem h258_ok : checkHereWit certSigmaS1Tbl st_1926 3 [F,T,F,F,T,F,T,T,F] h258 = true := checkHereWit_deadDesub_of (st' := h258_st) rfl d259_ok
private def t270 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (HS (SW 2154 0 1 2 0 [2,0,1,3,5,4,6,7,8])))))
private theorem t270_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,F,T,F,F,T,F,T,T,F] t270 = true := rfl
private def t271 : ShortTree := PF
private theorem t271_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,F,T,F,F,T,F,T,T,F] t271 = true := rfl
private def t257 : ShortTree := SN (some h258) t270 t271
private theorem t257_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,T,F,F,T,F,T,T,F] t257 = true := checkShortTree_node_of h258_ok t270_ok t271_ok
private def h273_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,T,T,F,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,F,T,T,F,F]] [F] [])] 7)
private def d274_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d274_tl_ok : checkDesubChildren certSigmaS1Tbl h273_st A0 0 T 10 d274_tl = true := rfl
private def d275 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d275_ok : checkDesubTree certSigmaS1Tbl h273_st (A0.setS 0 9) d275 = true := rfl
private def d274_l9 : List DesubTree := d275 :: d274_tl
private theorem d274_l9_ok : checkDesubChildren certSigmaS1Tbl h273_st A0 0 T 9 d274_l9 = true := checkDesubChildren_cons_of d275_ok d274_tl_ok
private def d276 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d276_ok : checkDesubTree certSigmaS1Tbl h273_st (A0.setS 0 8) d276 = true := rfl
private def d274_l8 : List DesubTree := d276 :: d274_l9
private theorem d274_l8_ok : checkDesubChildren certSigmaS1Tbl h273_st A0 0 T 8 d274_l8 = true := checkDesubChildren_cons_of d276_ok d274_l9_ok
private def d277 : DesubTree := (DL 0)
private theorem d277_ok : checkDesubTree certSigmaS1Tbl h273_st (A0.setS 0 7) d277 = true := rfl
private def d274_l7 : List DesubTree := d277 :: d274_l8
private theorem d274_l7_ok : checkDesubChildren certSigmaS1Tbl h273_st A0 0 T 7 d274_l7 = true := checkDesubChildren_cons_of d277_ok d274_l8_ok
private def d278 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d278_ok : checkDesubTree certSigmaS1Tbl h273_st (A0.setS 0 6) d278 = true := rfl
private def d274_l6 : List DesubTree := d278 :: d274_l7
private theorem d274_l6_ok : checkDesubChildren certSigmaS1Tbl h273_st A0 0 T 6 d274_l6 = true := checkDesubChildren_cons_of d278_ok d274_l7_ok
private def d279 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d279_ok : checkDesubTree certSigmaS1Tbl h273_st (A0.setS 0 5) d279 = true := rfl
private def d274_l5 : List DesubTree := d279 :: d274_l6
private theorem d274_l5_ok : checkDesubChildren certSigmaS1Tbl h273_st A0 0 T 5 d274_l5 = true := checkDesubChildren_cons_of d279_ok d274_l6_ok
private def d280 : DesubTree := (DL 0)
private theorem d280_ok : checkDesubTree certSigmaS1Tbl h273_st (A0.setS 0 4) d280 = true := rfl
private def d274_l4 : List DesubTree := d280 :: d274_l5
private theorem d274_l4_ok : checkDesubChildren certSigmaS1Tbl h273_st A0 0 T 4 d274_l4 = true := checkDesubChildren_cons_of d280_ok d274_l5_ok
private def d281 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d281_ok : checkDesubTree certSigmaS1Tbl h273_st (A0.setS 0 3) d281 = true := rfl
private def d274_l3 : List DesubTree := d281 :: d274_l4
private theorem d274_l3_ok : checkDesubChildren certSigmaS1Tbl h273_st A0 0 T 3 d274_l3 = true := checkDesubChildren_cons_of d281_ok d274_l4_ok
private def d282 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d282_ok : checkDesubTree certSigmaS1Tbl h273_st (A0.setS 0 2) d282 = true := rfl
private def d274_l2 : List DesubTree := d282 :: d274_l3
private theorem d274_l2_ok : checkDesubChildren certSigmaS1Tbl h273_st A0 0 T 2 d274_l2 = true := checkDesubChildren_cons_of d282_ok d274_l3_ok
private def d283 : DesubTree := (DL 0)
private theorem d283_ok : checkDesubTree certSigmaS1Tbl h273_st (A0.setS 0 1) d283 = true := rfl
private def d274_l1 : List DesubTree := d283 :: d274_l2
private theorem d274_l1_ok : checkDesubChildren certSigmaS1Tbl h273_st A0 0 T 1 d274_l1 = true := checkDesubChildren_cons_of d283_ok d274_l2_ok
private def d284 : DesubTree := (DL 0)
private theorem d284_ok : checkDesubTree certSigmaS1Tbl h273_st (A0.setS 0 0) d284 = true := rfl
private def d274_l0 : List DesubTree := d284 :: d274_l1
private theorem d274_l0_ok : checkDesubChildren certSigmaS1Tbl h273_st A0 0 T 0 d274_l0 = true := checkDesubChildren_cons_of d284_ok d274_l1_ok
private def d274 : DesubTree := BS 0 d274_l0
private theorem d274_ok : checkDesubTree certSigmaS1Tbl h273_st A0 d274 = true := checkDesubTree_branchS_of rfl d274_l0_ok
private def h273 : HereWit := HD d274
private theorem h273_ok : checkHereWit certSigmaS1Tbl st_1926 3 [T,T,F,F,T,F,T,T,F] h273 = true := checkHereWit_deadDesub_of (st' := h273_st) rfl d274_ok
private def h286 : HereWit := (DF 2)
private theorem h286_ok : checkHereWit certSigmaS1Tbl st_1926 3 [F,T,T,F,F,T,F,T,T,F] h286 = true := rfl
private def t287 : ShortTree := PF
private theorem t287_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,F,T,T,F,F,T,F,T,T,F] t287 = true := rfl
private def h289 : HereWit := (HS (SW 2155 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h289_ok : checkHereWit certSigmaS1Tbl st_1926 3 [T,F,T,T,F,F,T,F,T,T,F] h289 = true := rfl
private def h291_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T,F,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T,T,F,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,T,T,F,F,T,F,T,T,F,F]] [F] [])] 7)
private def d292_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d292_tl_ok : checkDesubChildren certSigmaS1Tbl h291_st A0 0 T 10 d292_tl = true := rfl
private def d293 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d293_ok : checkDesubTree certSigmaS1Tbl h291_st (A0.setS 0 9) d293 = true := rfl
private def d292_l9 : List DesubTree := d293 :: d292_tl
private theorem d292_l9_ok : checkDesubChildren certSigmaS1Tbl h291_st A0 0 T 9 d292_l9 = true := checkDesubChildren_cons_of d293_ok d292_tl_ok
private def d294 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d294_ok : checkDesubTree certSigmaS1Tbl h291_st (A0.setS 0 8) d294 = true := rfl
private def d292_l8 : List DesubTree := d294 :: d292_l9
private theorem d292_l8_ok : checkDesubChildren certSigmaS1Tbl h291_st A0 0 T 8 d292_l8 = true := checkDesubChildren_cons_of d294_ok d292_l9_ok
private def d295 : DesubTree := (DL 0)
private theorem d295_ok : checkDesubTree certSigmaS1Tbl h291_st (A0.setS 0 7) d295 = true := rfl
private def d292_l7 : List DesubTree := d295 :: d292_l8
private theorem d292_l7_ok : checkDesubChildren certSigmaS1Tbl h291_st A0 0 T 7 d292_l7 = true := checkDesubChildren_cons_of d295_ok d292_l8_ok
private def d296 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d296_ok : checkDesubTree certSigmaS1Tbl h291_st (A0.setS 0 6) d296 = true := rfl
private def d292_l6 : List DesubTree := d296 :: d292_l7
private theorem d292_l6_ok : checkDesubChildren certSigmaS1Tbl h291_st A0 0 T 6 d292_l6 = true := checkDesubChildren_cons_of d296_ok d292_l7_ok
private def d297 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d297_ok : checkDesubTree certSigmaS1Tbl h291_st (A0.setS 0 5) d297 = true := rfl
private def d292_l5 : List DesubTree := d297 :: d292_l6
private theorem d292_l5_ok : checkDesubChildren certSigmaS1Tbl h291_st A0 0 T 5 d292_l5 = true := checkDesubChildren_cons_of d297_ok d292_l6_ok
private def d298 : DesubTree := (DL 0)
private theorem d298_ok : checkDesubTree certSigmaS1Tbl h291_st (A0.setS 0 4) d298 = true := rfl
private def d292_l4 : List DesubTree := d298 :: d292_l5
private theorem d292_l4_ok : checkDesubChildren certSigmaS1Tbl h291_st A0 0 T 4 d292_l4 = true := checkDesubChildren_cons_of d298_ok d292_l5_ok
private def d299 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d299_ok : checkDesubTree certSigmaS1Tbl h291_st (A0.setS 0 3) d299 = true := rfl
private def d292_l3 : List DesubTree := d299 :: d292_l4
private theorem d292_l3_ok : checkDesubChildren certSigmaS1Tbl h291_st A0 0 T 3 d292_l3 = true := checkDesubChildren_cons_of d299_ok d292_l4_ok
private def d300 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d300_ok : checkDesubTree certSigmaS1Tbl h291_st (A0.setS 0 2) d300 = true := rfl
private def d292_l2 : List DesubTree := d300 :: d292_l3
private theorem d292_l2_ok : checkDesubChildren certSigmaS1Tbl h291_st A0 0 T 2 d292_l2 = true := checkDesubChildren_cons_of d300_ok d292_l3_ok
private def d301 : DesubTree := (DL 0)
private theorem d301_ok : checkDesubTree certSigmaS1Tbl h291_st (A0.setS 0 1) d301 = true := rfl
private def d292_l1 : List DesubTree := d301 :: d292_l2
private theorem d292_l1_ok : checkDesubChildren certSigmaS1Tbl h291_st A0 0 T 1 d292_l1 = true := checkDesubChildren_cons_of d301_ok d292_l2_ok
private def d302 : DesubTree := (DL 0)
private theorem d302_ok : checkDesubTree certSigmaS1Tbl h291_st (A0.setS 0 0) d302 = true := rfl
private def d292_l0 : List DesubTree := d302 :: d292_l1
private theorem d292_l0_ok : checkDesubChildren certSigmaS1Tbl h291_st A0 0 T 0 d292_l0 = true := checkDesubChildren_cons_of d302_ok d292_l1_ok
private def d292 : DesubTree := BS 0 d292_l0
private theorem d292_ok : checkDesubTree certSigmaS1Tbl h291_st A0 d292 = true := checkDesubTree_branchS_of rfl d292_l0_ok
private def h291 : HereWit := HD d292
private theorem h291_ok : checkHereWit certSigmaS1Tbl st_1926 3 [F,T,F,T,T,F,F,T,F,T,T,F] h291 = true := checkHereWit_deadDesub_of (st' := h291_st) rfl d292_ok
private def t290 : ShortTree := SL h291
private theorem t290_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,T,F,T,T,F,F,T,F,T,T,F] t290 = true := checkShortTree_leaf_of rfl h291_ok
private def t303 : ShortTree := PF
private theorem t303_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,T,F,T,T,F,F,T,F,T,T,F] t303 = true := rfl
private def t288 : ShortTree := SN (some h289) t290 t303
private theorem t288_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,F,T,T,F,F,T,F,T,T,F] t288 = true := checkShortTree_node_of h289_ok t290_ok t303_ok
private def t285 : ShortTree := SN (some h286) t287 t288
private theorem t285_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,T,T,F,F,T,F,T,T,F] t285 = true := checkShortTree_node_of h286_ok t287_ok t288_ok
private def t304 : ShortTree := PF
private theorem t304_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,T,T,F,F,T,F,T,T,F] t304 = true := rfl
private def t272 : ShortTree := SN (some h273) t285 t304
private theorem t272_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,T,F,F,T,F,T,T,F] t272 = true := checkShortTree_node_of h273_ok t285_ok t304_ok
private def t244 : ShortTree := SN (some h245) t257 t272
private theorem t244_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,F,F,T,F,T,T,F] t244 = true := checkShortTree_node_of h245_ok t257_ok t272_ok
private def t241 : ShortTree := SN (some h242) t243 t244
private theorem t241_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,F,T,F,T,T,F] t241 = true := checkShortTree_node_of h242_ok t243_ok t244_ok
private def t305 : ShortTree := PF
private theorem t305_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,F,T,F,T,T,F] t305 = true := rfl
private def t228 : ShortTree := SN (some h229) t241 t305
private theorem t228_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,T,F,T,T,F] t228 = true := checkShortTree_node_of h229_ok t241_ok t305_ok
private def t306 : ShortTree := PF
private theorem t306_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,T,F,T,T,F] t306 = true := rfl
private def t226 : ShortTree := SN (some h227) t228 t306
private theorem t226_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,F,T,T,F] t226 = true := checkShortTree_node_of h227_ok t228_ok t306_ok
private def t113 : ShortTree := SN (some h114) t126 t226
private theorem t113_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,T,T,F] t113 = true := checkShortTree_node_of h114_ok t126_ok t226_ok
private def t307 : ShortTree := PF
private theorem t307_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,T,T,F] t307 = true := rfl
private def t100 : ShortTree := SN (some h101) t113 t307
private theorem t100_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,T,F] t100 = true := checkShortTree_node_of h101_ok t113_ok t307_ok
private def t4 : ShortTree := SN (some h5) t17 t100
private theorem t4_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,F] t4 = true := checkShortTree_node_of h5_ok t17_ok t100_ok
private def t1 : ShortTree := SN (some h2) t3 t4
private theorem t1_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F] t1 = true := checkShortTree_node_of h2_ok t3_ok t4_ok
private def h309 : HereWit := (HS (SW 2664 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h309_ok : checkHereWit certSigmaS1Tbl st_1926 3 [T] h309 = true := rfl
private def h311_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,F,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F]] [F] [])] 7)
private def d312_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d312_tl_ok : checkDesubChildren certSigmaS1Tbl h311_st A0 0 T 10 d312_tl = true := rfl
private def d313 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d313_ok : checkDesubTree certSigmaS1Tbl h311_st (A0.setS 0 9) d313 = true := rfl
private def d312_l9 : List DesubTree := d313 :: d312_tl
private theorem d312_l9_ok : checkDesubChildren certSigmaS1Tbl h311_st A0 0 T 9 d312_l9 = true := checkDesubChildren_cons_of d313_ok d312_tl_ok
private def d314 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d314_ok : checkDesubTree certSigmaS1Tbl h311_st (A0.setS 0 8) d314 = true := rfl
private def d312_l8 : List DesubTree := d314 :: d312_l9
private theorem d312_l8_ok : checkDesubChildren certSigmaS1Tbl h311_st A0 0 T 8 d312_l8 = true := checkDesubChildren_cons_of d314_ok d312_l9_ok
private def d315 : DesubTree := (DL 0)
private theorem d315_ok : checkDesubTree certSigmaS1Tbl h311_st (A0.setS 0 7) d315 = true := rfl
private def d312_l7 : List DesubTree := d315 :: d312_l8
private theorem d312_l7_ok : checkDesubChildren certSigmaS1Tbl h311_st A0 0 T 7 d312_l7 = true := checkDesubChildren_cons_of d315_ok d312_l8_ok
private def d316 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d316_ok : checkDesubTree certSigmaS1Tbl h311_st (A0.setS 0 6) d316 = true := rfl
private def d312_l6 : List DesubTree := d316 :: d312_l7
private theorem d312_l6_ok : checkDesubChildren certSigmaS1Tbl h311_st A0 0 T 6 d312_l6 = true := checkDesubChildren_cons_of d316_ok d312_l7_ok
private def d317 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d317_ok : checkDesubTree certSigmaS1Tbl h311_st (A0.setS 0 5) d317 = true := rfl
private def d312_l5 : List DesubTree := d317 :: d312_l6
private theorem d312_l5_ok : checkDesubChildren certSigmaS1Tbl h311_st A0 0 T 5 d312_l5 = true := checkDesubChildren_cons_of d317_ok d312_l6_ok
private def d318 : DesubTree := (DL 0)
private theorem d318_ok : checkDesubTree certSigmaS1Tbl h311_st (A0.setS 0 4) d318 = true := rfl
private def d312_l4 : List DesubTree := d318 :: d312_l5
private theorem d312_l4_ok : checkDesubChildren certSigmaS1Tbl h311_st A0 0 T 4 d312_l4 = true := checkDesubChildren_cons_of d318_ok d312_l5_ok
private def d319 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d319_ok : checkDesubTree certSigmaS1Tbl h311_st (A0.setS 0 3) d319 = true := rfl
private def d312_l3 : List DesubTree := d319 :: d312_l4
private theorem d312_l3_ok : checkDesubChildren certSigmaS1Tbl h311_st A0 0 T 3 d312_l3 = true := checkDesubChildren_cons_of d319_ok d312_l4_ok
private def d320 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d320_ok : checkDesubTree certSigmaS1Tbl h311_st (A0.setS 0 2) d320 = true := rfl
private def d312_l2 : List DesubTree := d320 :: d312_l3
private theorem d312_l2_ok : checkDesubChildren certSigmaS1Tbl h311_st A0 0 T 2 d312_l2 = true := checkDesubChildren_cons_of d320_ok d312_l3_ok
private def d321 : DesubTree := (DL 0)
private theorem d321_ok : checkDesubTree certSigmaS1Tbl h311_st (A0.setS 0 1) d321 = true := rfl
private def d312_l1 : List DesubTree := d321 :: d312_l2
private theorem d312_l1_ok : checkDesubChildren certSigmaS1Tbl h311_st A0 0 T 1 d312_l1 = true := checkDesubChildren_cons_of d321_ok d312_l2_ok
private def d322 : DesubTree := (DL 0)
private theorem d322_ok : checkDesubTree certSigmaS1Tbl h311_st (A0.setS 0 0) d322 = true := rfl
private def d312_l0 : List DesubTree := d322 :: d312_l1
private theorem d312_l0_ok : checkDesubChildren certSigmaS1Tbl h311_st A0 0 T 0 d312_l0 = true := checkDesubChildren_cons_of d322_ok d312_l1_ok
private def d312 : DesubTree := BS 0 d312_l0
private theorem d312_ok : checkDesubTree certSigmaS1Tbl h311_st A0 d312 = true := checkDesubTree_branchS_of rfl d312_l0_ok
private def h311 : HereWit := HD d312
private theorem h311_ok : checkHereWit certSigmaS1Tbl st_1926 3 [F,T] h311 = true := checkHereWit_deadDesub_of (st' := h311_st) rfl d312_ok
private def h324 : HereWit := (DF 2)
private theorem h324_ok : checkHereWit certSigmaS1Tbl st_1926 3 [F,F,T] h324 = true := rfl
private def t325 : ShortTree := PF
private theorem t325_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,F,F,T] t325 = true := rfl
private def h327_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,F,F,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,F,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,F,T,F]] [F] [])] 7)
private def d328_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d328_tl_ok : checkDesubChildren certSigmaS1Tbl h327_st A0 0 T 10 d328_tl = true := rfl
private def d329 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d329_ok : checkDesubTree certSigmaS1Tbl h327_st (A0.setS 0 9) d329 = true := rfl
private def d328_l9 : List DesubTree := d329 :: d328_tl
private theorem d328_l9_ok : checkDesubChildren certSigmaS1Tbl h327_st A0 0 T 9 d328_l9 = true := checkDesubChildren_cons_of d329_ok d328_tl_ok
private def d330 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d330_ok : checkDesubTree certSigmaS1Tbl h327_st (A0.setS 0 8) d330 = true := rfl
private def d328_l8 : List DesubTree := d330 :: d328_l9
private theorem d328_l8_ok : checkDesubChildren certSigmaS1Tbl h327_st A0 0 T 8 d328_l8 = true := checkDesubChildren_cons_of d330_ok d328_l9_ok
private def d331 : DesubTree := (DL 0)
private theorem d331_ok : checkDesubTree certSigmaS1Tbl h327_st (A0.setS 0 7) d331 = true := rfl
private def d328_l7 : List DesubTree := d331 :: d328_l8
private theorem d328_l7_ok : checkDesubChildren certSigmaS1Tbl h327_st A0 0 T 7 d328_l7 = true := checkDesubChildren_cons_of d331_ok d328_l8_ok
private def d332 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d332_ok : checkDesubTree certSigmaS1Tbl h327_st (A0.setS 0 6) d332 = true := rfl
private def d328_l6 : List DesubTree := d332 :: d328_l7
private theorem d328_l6_ok : checkDesubChildren certSigmaS1Tbl h327_st A0 0 T 6 d328_l6 = true := checkDesubChildren_cons_of d332_ok d328_l7_ok
private def d333 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d333_ok : checkDesubTree certSigmaS1Tbl h327_st (A0.setS 0 5) d333 = true := rfl
private def d328_l5 : List DesubTree := d333 :: d328_l6
private theorem d328_l5_ok : checkDesubChildren certSigmaS1Tbl h327_st A0 0 T 5 d328_l5 = true := checkDesubChildren_cons_of d333_ok d328_l6_ok
private def d334 : DesubTree := (DL 0)
private theorem d334_ok : checkDesubTree certSigmaS1Tbl h327_st (A0.setS 0 4) d334 = true := rfl
private def d328_l4 : List DesubTree := d334 :: d328_l5
private theorem d328_l4_ok : checkDesubChildren certSigmaS1Tbl h327_st A0 0 T 4 d328_l4 = true := checkDesubChildren_cons_of d334_ok d328_l5_ok
private def d335 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d335_ok : checkDesubTree certSigmaS1Tbl h327_st (A0.setS 0 3) d335 = true := rfl
private def d328_l3 : List DesubTree := d335 :: d328_l4
private theorem d328_l3_ok : checkDesubChildren certSigmaS1Tbl h327_st A0 0 T 3 d328_l3 = true := checkDesubChildren_cons_of d335_ok d328_l4_ok
private def d336 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d336_ok : checkDesubTree certSigmaS1Tbl h327_st (A0.setS 0 2) d336 = true := rfl
private def d328_l2 : List DesubTree := d336 :: d328_l3
private theorem d328_l2_ok : checkDesubChildren certSigmaS1Tbl h327_st A0 0 T 2 d328_l2 = true := checkDesubChildren_cons_of d336_ok d328_l3_ok
private def d337 : DesubTree := (DL 0)
private theorem d337_ok : checkDesubTree certSigmaS1Tbl h327_st (A0.setS 0 1) d337 = true := rfl
private def d328_l1 : List DesubTree := d337 :: d328_l2
private theorem d328_l1_ok : checkDesubChildren certSigmaS1Tbl h327_st A0 0 T 1 d328_l1 = true := checkDesubChildren_cons_of d337_ok d328_l2_ok
private def d338 : DesubTree := (DL 0)
private theorem d338_ok : checkDesubTree certSigmaS1Tbl h327_st (A0.setS 0 0) d338 = true := rfl
private def d328_l0 : List DesubTree := d338 :: d328_l1
private theorem d328_l0_ok : checkDesubChildren certSigmaS1Tbl h327_st A0 0 T 0 d328_l0 = true := checkDesubChildren_cons_of d338_ok d328_l1_ok
private def d328 : DesubTree := BS 0 d328_l0
private theorem d328_ok : checkDesubTree certSigmaS1Tbl h327_st A0 d328 = true := checkDesubTree_branchS_of rfl d328_l0_ok
private def h327 : HereWit := HD d328
private theorem h327_ok : checkHereWit certSigmaS1Tbl st_1926 3 [T,F,F,T] h327 = true := checkHereWit_deadDesub_of (st' := h327_st) rfl d328_ok
private def h340_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,F,T,F,F,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,F,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,F,T,F]] [F] [])] 7)
private def d341_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d341_tl_ok : checkDesubChildren certSigmaS1Tbl h340_st A0 0 T 10 d341_tl = true := rfl
private def d342 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d342_ok : checkDesubTree certSigmaS1Tbl h340_st (A0.setS 0 9) d342 = true := rfl
private def d341_l9 : List DesubTree := d342 :: d341_tl
private theorem d341_l9_ok : checkDesubChildren certSigmaS1Tbl h340_st A0 0 T 9 d341_l9 = true := checkDesubChildren_cons_of d342_ok d341_tl_ok
private def d343 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d343_ok : checkDesubTree certSigmaS1Tbl h340_st (A0.setS 0 8) d343 = true := rfl
private def d341_l8 : List DesubTree := d343 :: d341_l9
private theorem d341_l8_ok : checkDesubChildren certSigmaS1Tbl h340_st A0 0 T 8 d341_l8 = true := checkDesubChildren_cons_of d343_ok d341_l9_ok
private def d344 : DesubTree := (DL 0)
private theorem d344_ok : checkDesubTree certSigmaS1Tbl h340_st (A0.setS 0 7) d344 = true := rfl
private def d341_l7 : List DesubTree := d344 :: d341_l8
private theorem d341_l7_ok : checkDesubChildren certSigmaS1Tbl h340_st A0 0 T 7 d341_l7 = true := checkDesubChildren_cons_of d344_ok d341_l8_ok
private def d345 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d345_ok : checkDesubTree certSigmaS1Tbl h340_st (A0.setS 0 6) d345 = true := rfl
private def d341_l6 : List DesubTree := d345 :: d341_l7
private theorem d341_l6_ok : checkDesubChildren certSigmaS1Tbl h340_st A0 0 T 6 d341_l6 = true := checkDesubChildren_cons_of d345_ok d341_l7_ok
private def d346 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d346_ok : checkDesubTree certSigmaS1Tbl h340_st (A0.setS 0 5) d346 = true := rfl
private def d341_l5 : List DesubTree := d346 :: d341_l6
private theorem d341_l5_ok : checkDesubChildren certSigmaS1Tbl h340_st A0 0 T 5 d341_l5 = true := checkDesubChildren_cons_of d346_ok d341_l6_ok
private def d347 : DesubTree := (DL 0)
private theorem d347_ok : checkDesubTree certSigmaS1Tbl h340_st (A0.setS 0 4) d347 = true := rfl
private def d341_l4 : List DesubTree := d347 :: d341_l5
private theorem d341_l4_ok : checkDesubChildren certSigmaS1Tbl h340_st A0 0 T 4 d341_l4 = true := checkDesubChildren_cons_of d347_ok d341_l5_ok
private def d348 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d348_ok : checkDesubTree certSigmaS1Tbl h340_st (A0.setS 0 3) d348 = true := rfl
private def d341_l3 : List DesubTree := d348 :: d341_l4
private theorem d341_l3_ok : checkDesubChildren certSigmaS1Tbl h340_st A0 0 T 3 d341_l3 = true := checkDesubChildren_cons_of d348_ok d341_l4_ok
private def d349 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d349_ok : checkDesubTree certSigmaS1Tbl h340_st (A0.setS 0 2) d349 = true := rfl
private def d341_l2 : List DesubTree := d349 :: d341_l3
private theorem d341_l2_ok : checkDesubChildren certSigmaS1Tbl h340_st A0 0 T 2 d341_l2 = true := checkDesubChildren_cons_of d349_ok d341_l3_ok
private def d350 : DesubTree := (DL 0)
private theorem d350_ok : checkDesubTree certSigmaS1Tbl h340_st (A0.setS 0 1) d350 = true := rfl
private def d341_l1 : List DesubTree := d350 :: d341_l2
private theorem d341_l1_ok : checkDesubChildren certSigmaS1Tbl h340_st A0 0 T 1 d341_l1 = true := checkDesubChildren_cons_of d350_ok d341_l2_ok
private def d351 : DesubTree := (DL 0)
private theorem d351_ok : checkDesubTree certSigmaS1Tbl h340_st (A0.setS 0 0) d351 = true := rfl
private def d341_l0 : List DesubTree := d351 :: d341_l1
private theorem d341_l0_ok : checkDesubChildren certSigmaS1Tbl h340_st A0 0 T 0 d341_l0 = true := checkDesubChildren_cons_of d351_ok d341_l1_ok
private def d341 : DesubTree := BS 0 d341_l0
private theorem d341_ok : checkDesubTree certSigmaS1Tbl h340_st A0 d341 = true := checkDesubTree_branchS_of rfl d341_l0_ok
private def h340 : HereWit := HD d341
private theorem h340_ok : checkHereWit certSigmaS1Tbl st_1926 3 [F,T,F,F,T] h340 = true := checkHereWit_deadDesub_of (st' := h340_st) rfl d341_ok
private def h353 : HereWit := (DF 2)
private theorem h353_ok : checkHereWit certSigmaS1Tbl st_1926 3 [F,F,T,F,F,T] h353 = true := rfl
private def t354 : ShortTree := PF
private theorem t354_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,F,F,T,F,F,T] t354 = true := rfl
private def h356 : HereWit := (DF 2)
private theorem h356_ok : checkHereWit certSigmaS1Tbl st_1926 3 [T,F,F,T,F,F,T] h356 = true := rfl
private def t357 : ShortTree := PF
private theorem t357_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,T,F,F,T,F,F,T] t357 = true := rfl
private def h359_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,F,F,T,F]] [F] [])] 7)
private def d360_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d360_tl_ok : checkDesubChildren certSigmaS1Tbl h359_st A0 0 T 10 d360_tl = true := rfl
private def d361 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d361_ok : checkDesubTree certSigmaS1Tbl h359_st (A0.setS 0 9) d361 = true := rfl
private def d360_l9 : List DesubTree := d361 :: d360_tl
private theorem d360_l9_ok : checkDesubChildren certSigmaS1Tbl h359_st A0 0 T 9 d360_l9 = true := checkDesubChildren_cons_of d361_ok d360_tl_ok
private def d362 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d362_ok : checkDesubTree certSigmaS1Tbl h359_st (A0.setS 0 8) d362 = true := rfl
private def d360_l8 : List DesubTree := d362 :: d360_l9
private theorem d360_l8_ok : checkDesubChildren certSigmaS1Tbl h359_st A0 0 T 8 d360_l8 = true := checkDesubChildren_cons_of d362_ok d360_l9_ok
private def d363 : DesubTree := (DL 0)
private theorem d363_ok : checkDesubTree certSigmaS1Tbl h359_st (A0.setS 0 7) d363 = true := rfl
private def d360_l7 : List DesubTree := d363 :: d360_l8
private theorem d360_l7_ok : checkDesubChildren certSigmaS1Tbl h359_st A0 0 T 7 d360_l7 = true := checkDesubChildren_cons_of d363_ok d360_l8_ok
private def d364 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d364_ok : checkDesubTree certSigmaS1Tbl h359_st (A0.setS 0 6) d364 = true := rfl
private def d360_l6 : List DesubTree := d364 :: d360_l7
private theorem d360_l6_ok : checkDesubChildren certSigmaS1Tbl h359_st A0 0 T 6 d360_l6 = true := checkDesubChildren_cons_of d364_ok d360_l7_ok
private def d365 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d365_ok : checkDesubTree certSigmaS1Tbl h359_st (A0.setS 0 5) d365 = true := rfl
private def d360_l5 : List DesubTree := d365 :: d360_l6
private theorem d360_l5_ok : checkDesubChildren certSigmaS1Tbl h359_st A0 0 T 5 d360_l5 = true := checkDesubChildren_cons_of d365_ok d360_l6_ok
private def d366 : DesubTree := (DL 0)
private theorem d366_ok : checkDesubTree certSigmaS1Tbl h359_st (A0.setS 0 4) d366 = true := rfl
private def d360_l4 : List DesubTree := d366 :: d360_l5
private theorem d360_l4_ok : checkDesubChildren certSigmaS1Tbl h359_st A0 0 T 4 d360_l4 = true := checkDesubChildren_cons_of d366_ok d360_l5_ok
private def d367 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d367_ok : checkDesubTree certSigmaS1Tbl h359_st (A0.setS 0 3) d367 = true := rfl
private def d360_l3 : List DesubTree := d367 :: d360_l4
private theorem d360_l3_ok : checkDesubChildren certSigmaS1Tbl h359_st A0 0 T 3 d360_l3 = true := checkDesubChildren_cons_of d367_ok d360_l4_ok
private def d368 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d368_ok : checkDesubTree certSigmaS1Tbl h359_st (A0.setS 0 2) d368 = true := rfl
private def d360_l2 : List DesubTree := d368 :: d360_l3
private theorem d360_l2_ok : checkDesubChildren certSigmaS1Tbl h359_st A0 0 T 2 d360_l2 = true := checkDesubChildren_cons_of d368_ok d360_l3_ok
private def d369 : DesubTree := (DL 0)
private theorem d369_ok : checkDesubTree certSigmaS1Tbl h359_st (A0.setS 0 1) d369 = true := rfl
private def d360_l1 : List DesubTree := d369 :: d360_l2
private theorem d360_l1_ok : checkDesubChildren certSigmaS1Tbl h359_st A0 0 T 1 d360_l1 = true := checkDesubChildren_cons_of d369_ok d360_l2_ok
private def d370 : DesubTree := (DL 0)
private theorem d370_ok : checkDesubTree certSigmaS1Tbl h359_st (A0.setS 0 0) d370 = true := rfl
private def d360_l0 : List DesubTree := d370 :: d360_l1
private theorem d360_l0_ok : checkDesubChildren certSigmaS1Tbl h359_st A0 0 T 0 d360_l0 = true := checkDesubChildren_cons_of d370_ok d360_l1_ok
private def d360 : DesubTree := BS 0 d360_l0
private theorem d360_ok : checkDesubTree certSigmaS1Tbl h359_st A0 d360 = true := checkDesubTree_branchS_of rfl d360_l0_ok
private def h359 : HereWit := HD d360
private theorem h359_ok : checkHereWit certSigmaS1Tbl st_1926 3 [T,T,F,F,T,F,F,T] h359 = true := checkHereWit_deadDesub_of (st' := h359_st) rfl d360_ok
private def h372_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,T,F,F,T,F,F,T,F]] [F] [])] 7)
private def d373_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d373_tl_ok : checkDesubChildren certSigmaS1Tbl h372_st A0 0 T 10 d373_tl = true := rfl
private def d374 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d374_ok : checkDesubTree certSigmaS1Tbl h372_st (A0.setS 0 9) d374 = true := rfl
private def d373_l9 : List DesubTree := d374 :: d373_tl
private theorem d373_l9_ok : checkDesubChildren certSigmaS1Tbl h372_st A0 0 T 9 d373_l9 = true := checkDesubChildren_cons_of d374_ok d373_tl_ok
private def d375 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d375_ok : checkDesubTree certSigmaS1Tbl h372_st (A0.setS 0 8) d375 = true := rfl
private def d373_l8 : List DesubTree := d375 :: d373_l9
private theorem d373_l8_ok : checkDesubChildren certSigmaS1Tbl h372_st A0 0 T 8 d373_l8 = true := checkDesubChildren_cons_of d375_ok d373_l9_ok
private def d376 : DesubTree := (DL 0)
private theorem d376_ok : checkDesubTree certSigmaS1Tbl h372_st (A0.setS 0 7) d376 = true := rfl
private def d373_l7 : List DesubTree := d376 :: d373_l8
private theorem d373_l7_ok : checkDesubChildren certSigmaS1Tbl h372_st A0 0 T 7 d373_l7 = true := checkDesubChildren_cons_of d376_ok d373_l8_ok
private def d377 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d377_ok : checkDesubTree certSigmaS1Tbl h372_st (A0.setS 0 6) d377 = true := rfl
private def d373_l6 : List DesubTree := d377 :: d373_l7
private theorem d373_l6_ok : checkDesubChildren certSigmaS1Tbl h372_st A0 0 T 6 d373_l6 = true := checkDesubChildren_cons_of d377_ok d373_l7_ok
private def d378 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d378_ok : checkDesubTree certSigmaS1Tbl h372_st (A0.setS 0 5) d378 = true := rfl
private def d373_l5 : List DesubTree := d378 :: d373_l6
private theorem d373_l5_ok : checkDesubChildren certSigmaS1Tbl h372_st A0 0 T 5 d373_l5 = true := checkDesubChildren_cons_of d378_ok d373_l6_ok
private def d379 : DesubTree := (DL 0)
private theorem d379_ok : checkDesubTree certSigmaS1Tbl h372_st (A0.setS 0 4) d379 = true := rfl
private def d373_l4 : List DesubTree := d379 :: d373_l5
private theorem d373_l4_ok : checkDesubChildren certSigmaS1Tbl h372_st A0 0 T 4 d373_l4 = true := checkDesubChildren_cons_of d379_ok d373_l5_ok
private def d380 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d380_ok : checkDesubTree certSigmaS1Tbl h372_st (A0.setS 0 3) d380 = true := rfl
private def d373_l3 : List DesubTree := d380 :: d373_l4
private theorem d373_l3_ok : checkDesubChildren certSigmaS1Tbl h372_st A0 0 T 3 d373_l3 = true := checkDesubChildren_cons_of d380_ok d373_l4_ok
private def d381 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d381_ok : checkDesubTree certSigmaS1Tbl h372_st (A0.setS 0 2) d381 = true := rfl
private def d373_l2 : List DesubTree := d381 :: d373_l3
private theorem d373_l2_ok : checkDesubChildren certSigmaS1Tbl h372_st A0 0 T 2 d373_l2 = true := checkDesubChildren_cons_of d381_ok d373_l3_ok
private def d382 : DesubTree := (DL 0)
private theorem d382_ok : checkDesubTree certSigmaS1Tbl h372_st (A0.setS 0 1) d382 = true := rfl
private def d373_l1 : List DesubTree := d382 :: d373_l2
private theorem d373_l1_ok : checkDesubChildren certSigmaS1Tbl h372_st A0 0 T 1 d373_l1 = true := checkDesubChildren_cons_of d382_ok d373_l2_ok
private def d383 : DesubTree := (DL 0)
private theorem d383_ok : checkDesubTree certSigmaS1Tbl h372_st (A0.setS 0 0) d383 = true := rfl
private def d373_l0 : List DesubTree := d383 :: d373_l1
private theorem d373_l0_ok : checkDesubChildren certSigmaS1Tbl h372_st A0 0 T 0 d373_l0 = true := checkDesubChildren_cons_of d383_ok d373_l1_ok
private def d373 : DesubTree := BS 0 d373_l0
private theorem d373_ok : checkDesubTree certSigmaS1Tbl h372_st A0 d373 = true := checkDesubTree_branchS_of rfl d373_l0_ok
private def h372 : HereWit := HD d373
private theorem h372_ok : checkHereWit certSigmaS1Tbl st_1926 3 [F,T,T,F,F,T,F,F,T] h372 = true := checkHereWit_deadDesub_of (st' := h372_st) rfl d373_ok
private def h385 : HereWit := (DF 2)
private theorem h385_ok : checkHereWit certSigmaS1Tbl st_1926 3 [F,F,T,T,F,F,T,F,F,T] h385 = true := rfl
private def t386 : ShortTree := PF
private theorem t386_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,F,F,T,T,F,F,T,F,F,T] t386 = true := rfl
private def h388_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,F,T,T,F,F,T,F,F,T,F]] [F] [])] 7)
private def d389_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d389_tl_ok : checkDesubChildren certSigmaS1Tbl h388_st A0 0 T 10 d389_tl = true := rfl
private def d390 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d390_ok : checkDesubTree certSigmaS1Tbl h388_st (A0.setS 0 9) d390 = true := rfl
private def d389_l9 : List DesubTree := d390 :: d389_tl
private theorem d389_l9_ok : checkDesubChildren certSigmaS1Tbl h388_st A0 0 T 9 d389_l9 = true := checkDesubChildren_cons_of d390_ok d389_tl_ok
private def d391 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d391_ok : checkDesubTree certSigmaS1Tbl h388_st (A0.setS 0 8) d391 = true := rfl
private def d389_l8 : List DesubTree := d391 :: d389_l9
private theorem d389_l8_ok : checkDesubChildren certSigmaS1Tbl h388_st A0 0 T 8 d389_l8 = true := checkDesubChildren_cons_of d391_ok d389_l9_ok
private def d392 : DesubTree := (DL 0)
private theorem d392_ok : checkDesubTree certSigmaS1Tbl h388_st (A0.setS 0 7) d392 = true := rfl
private def d389_l7 : List DesubTree := d392 :: d389_l8
private theorem d389_l7_ok : checkDesubChildren certSigmaS1Tbl h388_st A0 0 T 7 d389_l7 = true := checkDesubChildren_cons_of d392_ok d389_l8_ok
private def d393 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d393_ok : checkDesubTree certSigmaS1Tbl h388_st (A0.setS 0 6) d393 = true := rfl
private def d389_l6 : List DesubTree := d393 :: d389_l7
private theorem d389_l6_ok : checkDesubChildren certSigmaS1Tbl h388_st A0 0 T 6 d389_l6 = true := checkDesubChildren_cons_of d393_ok d389_l7_ok
private def d394 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d394_ok : checkDesubTree certSigmaS1Tbl h388_st (A0.setS 0 5) d394 = true := rfl
private def d389_l5 : List DesubTree := d394 :: d389_l6
private theorem d389_l5_ok : checkDesubChildren certSigmaS1Tbl h388_st A0 0 T 5 d389_l5 = true := checkDesubChildren_cons_of d394_ok d389_l6_ok
private def d395 : DesubTree := (DL 0)
private theorem d395_ok : checkDesubTree certSigmaS1Tbl h388_st (A0.setS 0 4) d395 = true := rfl
private def d389_l4 : List DesubTree := d395 :: d389_l5
private theorem d389_l4_ok : checkDesubChildren certSigmaS1Tbl h388_st A0 0 T 4 d389_l4 = true := checkDesubChildren_cons_of d395_ok d389_l5_ok
private def d396 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d396_ok : checkDesubTree certSigmaS1Tbl h388_st (A0.setS 0 3) d396 = true := rfl
private def d389_l3 : List DesubTree := d396 :: d389_l4
private theorem d389_l3_ok : checkDesubChildren certSigmaS1Tbl h388_st A0 0 T 3 d389_l3 = true := checkDesubChildren_cons_of d396_ok d389_l4_ok
private def d397 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d397_ok : checkDesubTree certSigmaS1Tbl h388_st (A0.setS 0 2) d397 = true := rfl
private def d389_l2 : List DesubTree := d397 :: d389_l3
private theorem d389_l2_ok : checkDesubChildren certSigmaS1Tbl h388_st A0 0 T 2 d389_l2 = true := checkDesubChildren_cons_of d397_ok d389_l3_ok
private def d398 : DesubTree := (DL 0)
private theorem d398_ok : checkDesubTree certSigmaS1Tbl h388_st (A0.setS 0 1) d398 = true := rfl
private def d389_l1 : List DesubTree := d398 :: d389_l2
private theorem d389_l1_ok : checkDesubChildren certSigmaS1Tbl h388_st A0 0 T 1 d389_l1 = true := checkDesubChildren_cons_of d398_ok d389_l2_ok
private def d399 : DesubTree := (DL 0)
private theorem d399_ok : checkDesubTree certSigmaS1Tbl h388_st (A0.setS 0 0) d399 = true := rfl
private def d389_l0 : List DesubTree := d399 :: d389_l1
private theorem d389_l0_ok : checkDesubChildren certSigmaS1Tbl h388_st A0 0 T 0 d389_l0 = true := checkDesubChildren_cons_of d399_ok d389_l1_ok
private def d389 : DesubTree := BS 0 d389_l0
private theorem d389_ok : checkDesubTree certSigmaS1Tbl h388_st A0 d389 = true := checkDesubTree_branchS_of rfl d389_l0_ok
private def h388 : HereWit := HD d389
private theorem h388_ok : checkHereWit certSigmaS1Tbl st_1926 3 [T,F,F,T,T,F,F,T,F,F,T] h388 = true := checkHereWit_deadDesub_of (st' := h388_st) rfl d389_ok
private def h401_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,F,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,F,T,T,F,F,T,F,F,T,F]] [F] [])] 7)
private def d402_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d402_tl_ok : checkDesubChildren certSigmaS1Tbl h401_st A0 0 T 10 d402_tl = true := rfl
private def d403 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d403_ok : checkDesubTree certSigmaS1Tbl h401_st (A0.setS 0 9) d403 = true := rfl
private def d402_l9 : List DesubTree := d403 :: d402_tl
private theorem d402_l9_ok : checkDesubChildren certSigmaS1Tbl h401_st A0 0 T 9 d402_l9 = true := checkDesubChildren_cons_of d403_ok d402_tl_ok
private def d404 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d404_ok : checkDesubTree certSigmaS1Tbl h401_st (A0.setS 0 8) d404 = true := rfl
private def d402_l8 : List DesubTree := d404 :: d402_l9
private theorem d402_l8_ok : checkDesubChildren certSigmaS1Tbl h401_st A0 0 T 8 d402_l8 = true := checkDesubChildren_cons_of d404_ok d402_l9_ok
private def d405 : DesubTree := (DL 0)
private theorem d405_ok : checkDesubTree certSigmaS1Tbl h401_st (A0.setS 0 7) d405 = true := rfl
private def d402_l7 : List DesubTree := d405 :: d402_l8
private theorem d402_l7_ok : checkDesubChildren certSigmaS1Tbl h401_st A0 0 T 7 d402_l7 = true := checkDesubChildren_cons_of d405_ok d402_l8_ok
private def d406 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d406_ok : checkDesubTree certSigmaS1Tbl h401_st (A0.setS 0 6) d406 = true := rfl
private def d402_l6 : List DesubTree := d406 :: d402_l7
private theorem d402_l6_ok : checkDesubChildren certSigmaS1Tbl h401_st A0 0 T 6 d402_l6 = true := checkDesubChildren_cons_of d406_ok d402_l7_ok
private def d407 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d407_ok : checkDesubTree certSigmaS1Tbl h401_st (A0.setS 0 5) d407 = true := rfl
private def d402_l5 : List DesubTree := d407 :: d402_l6
private theorem d402_l5_ok : checkDesubChildren certSigmaS1Tbl h401_st A0 0 T 5 d402_l5 = true := checkDesubChildren_cons_of d407_ok d402_l6_ok
private def d408 : DesubTree := (DL 0)
private theorem d408_ok : checkDesubTree certSigmaS1Tbl h401_st (A0.setS 0 4) d408 = true := rfl
private def d402_l4 : List DesubTree := d408 :: d402_l5
private theorem d402_l4_ok : checkDesubChildren certSigmaS1Tbl h401_st A0 0 T 4 d402_l4 = true := checkDesubChildren_cons_of d408_ok d402_l5_ok
private def d409 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d409_ok : checkDesubTree certSigmaS1Tbl h401_st (A0.setS 0 3) d409 = true := rfl
private def d402_l3 : List DesubTree := d409 :: d402_l4
private theorem d402_l3_ok : checkDesubChildren certSigmaS1Tbl h401_st A0 0 T 3 d402_l3 = true := checkDesubChildren_cons_of d409_ok d402_l4_ok
private def d410 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d410_ok : checkDesubTree certSigmaS1Tbl h401_st (A0.setS 0 2) d410 = true := rfl
private def d402_l2 : List DesubTree := d410 :: d402_l3
private theorem d402_l2_ok : checkDesubChildren certSigmaS1Tbl h401_st A0 0 T 2 d402_l2 = true := checkDesubChildren_cons_of d410_ok d402_l3_ok
private def d411 : DesubTree := (DL 0)
private theorem d411_ok : checkDesubTree certSigmaS1Tbl h401_st (A0.setS 0 1) d411 = true := rfl
private def d402_l1 : List DesubTree := d411 :: d402_l2
private theorem d402_l1_ok : checkDesubChildren certSigmaS1Tbl h401_st A0 0 T 1 d402_l1 = true := checkDesubChildren_cons_of d411_ok d402_l2_ok
private def d412 : DesubTree := (DL 0)
private theorem d412_ok : checkDesubTree certSigmaS1Tbl h401_st (A0.setS 0 0) d412 = true := rfl
private def d402_l0 : List DesubTree := d412 :: d402_l1
private theorem d402_l0_ok : checkDesubChildren certSigmaS1Tbl h401_st A0 0 T 0 d402_l0 = true := checkDesubChildren_cons_of d412_ok d402_l1_ok
private def d402 : DesubTree := BS 0 d402_l0
private theorem d402_ok : checkDesubTree certSigmaS1Tbl h401_st A0 d402 = true := checkDesubTree_branchS_of rfl d402_l0_ok
private def h401 : HereWit := HD d402
private theorem h401_ok : checkHereWit certSigmaS1Tbl st_1926 3 [F,T,F,F,T,T,F,F,T,F,F,T] h401 = true := checkHereWit_deadDesub_of (st' := h401_st) rfl d402_ok
private def t400 : ShortTree := SL h401
private theorem t400_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,T,F,F,T,T,F,F,T,F,F,T] t400 = true := checkShortTree_leaf_of rfl h401_ok
private def t413 : ShortTree := (SL (HS (SW 2156 0 1 2 0 [2,0,1,3,5,4,6,7,8])))
private theorem t413_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,T,F,F,T,T,F,F,T,F,F,T] t413 = true := rfl
private def t387 : ShortTree := SN (some h388) t400 t413
private theorem t387_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,F,F,T,T,F,F,T,F,F,T] t387 = true := checkShortTree_node_of h388_ok t400_ok t413_ok
private def t384 : ShortTree := SN (some h385) t386 t387
private theorem t384_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,F,T,T,F,F,T,F,F,T] t384 = true := checkShortTree_node_of h385_ok t386_ok t387_ok
private def t414 : ShortTree := PF
private theorem t414_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,F,T,T,F,F,T,F,F,T] t414 = true := rfl
private def t371 : ShortTree := SN (some h372) t384 t414
private theorem t371_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,T,T,F,F,T,F,F,T] t371 = true := checkShortTree_node_of h372_ok t384_ok t414_ok
private def t415 : ShortTree := PF
private theorem t415_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,T,T,F,F,T,F,F,T] t415 = true := rfl
private def t358 : ShortTree := SN (some h359) t371 t415
private theorem t358_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,T,F,F,T,F,F,T] t358 = true := checkShortTree_node_of h359_ok t371_ok t415_ok
private def t355 : ShortTree := SN (some h356) t357 t358
private theorem t355_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,F,F,T,F,F,T] t355 = true := checkShortTree_node_of h356_ok t357_ok t358_ok
private def t352 : ShortTree := SN (some h353) t354 t355
private theorem t352_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,F,T,F,F,T] t352 = true := checkShortTree_node_of h353_ok t354_ok t355_ok
private def t416 : ShortTree := PF
private theorem t416_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,F,T,F,F,T] t416 = true := rfl
private def t339 : ShortTree := SN (some h340) t352 t416
private theorem t339_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,T,F,F,T] t339 = true := checkShortTree_node_of h340_ok t352_ok t416_ok
private def h418 : HereWit := (HS (SW 2157 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h418_ok : checkHereWit certSigmaS1Tbl st_1926 3 [T,T,F,F,T] h418 = true := rfl
private def h420 : HereWit := (HS (SW 2158 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h420_ok : checkHereWit certSigmaS1Tbl st_1926 3 [F,T,T,F,F,T] h420 = true := rfl
private def h422 : HereWit := (DF 2)
private theorem h422_ok : checkHereWit certSigmaS1Tbl st_1926 3 [F,F,T,T,F,F,T] h422 = true := rfl
private def t423 : ShortTree := PF
private theorem t423_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,F,F,T,T,F,F,T] t423 = true := rfl
private def h425_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,F,T,T,F,F,T,F]] [F] [])] 7)
private def d426_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d426_tl_ok : checkDesubChildren certSigmaS1Tbl h425_st A0 0 T 10 d426_tl = true := rfl
private def d427 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d427_ok : checkDesubTree certSigmaS1Tbl h425_st (A0.setS 0 9) d427 = true := rfl
private def d426_l9 : List DesubTree := d427 :: d426_tl
private theorem d426_l9_ok : checkDesubChildren certSigmaS1Tbl h425_st A0 0 T 9 d426_l9 = true := checkDesubChildren_cons_of d427_ok d426_tl_ok
private def d428 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d428_ok : checkDesubTree certSigmaS1Tbl h425_st (A0.setS 0 8) d428 = true := rfl
private def d426_l8 : List DesubTree := d428 :: d426_l9
private theorem d426_l8_ok : checkDesubChildren certSigmaS1Tbl h425_st A0 0 T 8 d426_l8 = true := checkDesubChildren_cons_of d428_ok d426_l9_ok
private def d429 : DesubTree := (DL 0)
private theorem d429_ok : checkDesubTree certSigmaS1Tbl h425_st (A0.setS 0 7) d429 = true := rfl
private def d426_l7 : List DesubTree := d429 :: d426_l8
private theorem d426_l7_ok : checkDesubChildren certSigmaS1Tbl h425_st A0 0 T 7 d426_l7 = true := checkDesubChildren_cons_of d429_ok d426_l8_ok
private def d430 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d430_ok : checkDesubTree certSigmaS1Tbl h425_st (A0.setS 0 6) d430 = true := rfl
private def d426_l6 : List DesubTree := d430 :: d426_l7
private theorem d426_l6_ok : checkDesubChildren certSigmaS1Tbl h425_st A0 0 T 6 d426_l6 = true := checkDesubChildren_cons_of d430_ok d426_l7_ok
private def d431 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d431_ok : checkDesubTree certSigmaS1Tbl h425_st (A0.setS 0 5) d431 = true := rfl
private def d426_l5 : List DesubTree := d431 :: d426_l6
private theorem d426_l5_ok : checkDesubChildren certSigmaS1Tbl h425_st A0 0 T 5 d426_l5 = true := checkDesubChildren_cons_of d431_ok d426_l6_ok
private def d432 : DesubTree := (DL 0)
private theorem d432_ok : checkDesubTree certSigmaS1Tbl h425_st (A0.setS 0 4) d432 = true := rfl
private def d426_l4 : List DesubTree := d432 :: d426_l5
private theorem d426_l4_ok : checkDesubChildren certSigmaS1Tbl h425_st A0 0 T 4 d426_l4 = true := checkDesubChildren_cons_of d432_ok d426_l5_ok
private def d433 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d433_ok : checkDesubTree certSigmaS1Tbl h425_st (A0.setS 0 3) d433 = true := rfl
private def d426_l3 : List DesubTree := d433 :: d426_l4
private theorem d426_l3_ok : checkDesubChildren certSigmaS1Tbl h425_st A0 0 T 3 d426_l3 = true := checkDesubChildren_cons_of d433_ok d426_l4_ok
private def d434 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d434_ok : checkDesubTree certSigmaS1Tbl h425_st (A0.setS 0 2) d434 = true := rfl
private def d426_l2 : List DesubTree := d434 :: d426_l3
private theorem d426_l2_ok : checkDesubChildren certSigmaS1Tbl h425_st A0 0 T 2 d426_l2 = true := checkDesubChildren_cons_of d434_ok d426_l3_ok
private def d435 : DesubTree := (DL 0)
private theorem d435_ok : checkDesubTree certSigmaS1Tbl h425_st (A0.setS 0 1) d435 = true := rfl
private def d426_l1 : List DesubTree := d435 :: d426_l2
private theorem d426_l1_ok : checkDesubChildren certSigmaS1Tbl h425_st A0 0 T 1 d426_l1 = true := checkDesubChildren_cons_of d435_ok d426_l2_ok
private def d436 : DesubTree := (DL 0)
private theorem d436_ok : checkDesubTree certSigmaS1Tbl h425_st (A0.setS 0 0) d436 = true := rfl
private def d426_l0 : List DesubTree := d436 :: d426_l1
private theorem d426_l0_ok : checkDesubChildren certSigmaS1Tbl h425_st A0 0 T 0 d426_l0 = true := checkDesubChildren_cons_of d436_ok d426_l1_ok
private def d426 : DesubTree := BS 0 d426_l0
private theorem d426_ok : checkDesubTree certSigmaS1Tbl h425_st A0 d426 = true := checkDesubTree_branchS_of rfl d426_l0_ok
private def h425 : HereWit := HD d426
private theorem h425_ok : checkHereWit certSigmaS1Tbl st_1926 3 [T,F,F,T,T,F,F,T] h425 = true := checkHereWit_deadDesub_of (st' := h425_st) rfl d426_ok
private def h438_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,F,T,F,F,T,T,F,F,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,F,T,T,F,F,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,F,T,T,F,F,T,F]] [F] [])] 7)
private def d439_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d439_tl_ok : checkDesubChildren certSigmaS1Tbl h438_st A0 0 T 10 d439_tl = true := rfl
private def d440 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d440_ok : checkDesubTree certSigmaS1Tbl h438_st (A0.setS 0 9) d440 = true := rfl
private def d439_l9 : List DesubTree := d440 :: d439_tl
private theorem d439_l9_ok : checkDesubChildren certSigmaS1Tbl h438_st A0 0 T 9 d439_l9 = true := checkDesubChildren_cons_of d440_ok d439_tl_ok
private def d441 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d441_ok : checkDesubTree certSigmaS1Tbl h438_st (A0.setS 0 8) d441 = true := rfl
private def d439_l8 : List DesubTree := d441 :: d439_l9
private theorem d439_l8_ok : checkDesubChildren certSigmaS1Tbl h438_st A0 0 T 8 d439_l8 = true := checkDesubChildren_cons_of d441_ok d439_l9_ok
private def d442 : DesubTree := (DL 0)
private theorem d442_ok : checkDesubTree certSigmaS1Tbl h438_st (A0.setS 0 7) d442 = true := rfl
private def d439_l7 : List DesubTree := d442 :: d439_l8
private theorem d439_l7_ok : checkDesubChildren certSigmaS1Tbl h438_st A0 0 T 7 d439_l7 = true := checkDesubChildren_cons_of d442_ok d439_l8_ok
private def d443 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d443_ok : checkDesubTree certSigmaS1Tbl h438_st (A0.setS 0 6) d443 = true := rfl
private def d439_l6 : List DesubTree := d443 :: d439_l7
private theorem d439_l6_ok : checkDesubChildren certSigmaS1Tbl h438_st A0 0 T 6 d439_l6 = true := checkDesubChildren_cons_of d443_ok d439_l7_ok
private def d444 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d444_ok : checkDesubTree certSigmaS1Tbl h438_st (A0.setS 0 5) d444 = true := rfl
private def d439_l5 : List DesubTree := d444 :: d439_l6
private theorem d439_l5_ok : checkDesubChildren certSigmaS1Tbl h438_st A0 0 T 5 d439_l5 = true := checkDesubChildren_cons_of d444_ok d439_l6_ok
private def d445 : DesubTree := (DL 0)
private theorem d445_ok : checkDesubTree certSigmaS1Tbl h438_st (A0.setS 0 4) d445 = true := rfl
private def d439_l4 : List DesubTree := d445 :: d439_l5
private theorem d439_l4_ok : checkDesubChildren certSigmaS1Tbl h438_st A0 0 T 4 d439_l4 = true := checkDesubChildren_cons_of d445_ok d439_l5_ok
private def d446 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d446_ok : checkDesubTree certSigmaS1Tbl h438_st (A0.setS 0 3) d446 = true := rfl
private def d439_l3 : List DesubTree := d446 :: d439_l4
private theorem d439_l3_ok : checkDesubChildren certSigmaS1Tbl h438_st A0 0 T 3 d439_l3 = true := checkDesubChildren_cons_of d446_ok d439_l4_ok
private def d447 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d447_ok : checkDesubTree certSigmaS1Tbl h438_st (A0.setS 0 2) d447 = true := rfl
private def d439_l2 : List DesubTree := d447 :: d439_l3
private theorem d439_l2_ok : checkDesubChildren certSigmaS1Tbl h438_st A0 0 T 2 d439_l2 = true := checkDesubChildren_cons_of d447_ok d439_l3_ok
private def d448 : DesubTree := (DL 0)
private theorem d448_ok : checkDesubTree certSigmaS1Tbl h438_st (A0.setS 0 1) d448 = true := rfl
private def d439_l1 : List DesubTree := d448 :: d439_l2
private theorem d439_l1_ok : checkDesubChildren certSigmaS1Tbl h438_st A0 0 T 1 d439_l1 = true := checkDesubChildren_cons_of d448_ok d439_l2_ok
private def d449 : DesubTree := (DL 0)
private theorem d449_ok : checkDesubTree certSigmaS1Tbl h438_st (A0.setS 0 0) d449 = true := rfl
private def d439_l0 : List DesubTree := d449 :: d439_l1
private theorem d439_l0_ok : checkDesubChildren certSigmaS1Tbl h438_st A0 0 T 0 d439_l0 = true := checkDesubChildren_cons_of d449_ok d439_l1_ok
private def d439 : DesubTree := BS 0 d439_l0
private theorem d439_ok : checkDesubTree certSigmaS1Tbl h438_st A0 d439 = true := checkDesubTree_branchS_of rfl d439_l0_ok
private def h438 : HereWit := HD d439
private theorem h438_ok : checkHereWit certSigmaS1Tbl st_1926 3 [F,T,F,F,T,T,F,F,T] h438 = true := checkHereWit_deadDesub_of (st' := h438_st) rfl d439_ok
private def h451 : HereWit := (DF 2)
private theorem h451_ok : checkHereWit certSigmaS1Tbl st_1926 3 [F,F,T,F,F,T,T,F,F,T] h451 = true := rfl
private def t452 : ShortTree := PF
private theorem t452_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,F,F,T,F,F,T,T,F,F,T] t452 = true := rfl
private def h454 : HereWit := (DF 2)
private theorem h454_ok : checkHereWit certSigmaS1Tbl st_1926 3 [T,F,F,T,F,F,T,T,F,F,T] h454 = true := rfl
private def t455 : ShortTree := PF
private theorem t455_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,T,F,F,T,F,F,T,T,F,F,T] t455 = true := rfl
private def h457_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F,F,T,T,F,F,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,T,F,F,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,F,F,T,T,F,F,T,F]] [F] [])] 7)
private def d458_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d458_tl_ok : checkDesubChildren certSigmaS1Tbl h457_st A0 0 T 10 d458_tl = true := rfl
private def d459 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d459_ok : checkDesubTree certSigmaS1Tbl h457_st (A0.setS 0 9) d459 = true := rfl
private def d458_l9 : List DesubTree := d459 :: d458_tl
private theorem d458_l9_ok : checkDesubChildren certSigmaS1Tbl h457_st A0 0 T 9 d458_l9 = true := checkDesubChildren_cons_of d459_ok d458_tl_ok
private def d460 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d460_ok : checkDesubTree certSigmaS1Tbl h457_st (A0.setS 0 8) d460 = true := rfl
private def d458_l8 : List DesubTree := d460 :: d458_l9
private theorem d458_l8_ok : checkDesubChildren certSigmaS1Tbl h457_st A0 0 T 8 d458_l8 = true := checkDesubChildren_cons_of d460_ok d458_l9_ok
private def d461 : DesubTree := (DL 0)
private theorem d461_ok : checkDesubTree certSigmaS1Tbl h457_st (A0.setS 0 7) d461 = true := rfl
private def d458_l7 : List DesubTree := d461 :: d458_l8
private theorem d458_l7_ok : checkDesubChildren certSigmaS1Tbl h457_st A0 0 T 7 d458_l7 = true := checkDesubChildren_cons_of d461_ok d458_l8_ok
private def d462 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d462_ok : checkDesubTree certSigmaS1Tbl h457_st (A0.setS 0 6) d462 = true := rfl
private def d458_l6 : List DesubTree := d462 :: d458_l7
private theorem d458_l6_ok : checkDesubChildren certSigmaS1Tbl h457_st A0 0 T 6 d458_l6 = true := checkDesubChildren_cons_of d462_ok d458_l7_ok
private def d463 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d463_ok : checkDesubTree certSigmaS1Tbl h457_st (A0.setS 0 5) d463 = true := rfl
private def d458_l5 : List DesubTree := d463 :: d458_l6
private theorem d458_l5_ok : checkDesubChildren certSigmaS1Tbl h457_st A0 0 T 5 d458_l5 = true := checkDesubChildren_cons_of d463_ok d458_l6_ok
private def d464 : DesubTree := (DL 0)
private theorem d464_ok : checkDesubTree certSigmaS1Tbl h457_st (A0.setS 0 4) d464 = true := rfl
private def d458_l4 : List DesubTree := d464 :: d458_l5
private theorem d458_l4_ok : checkDesubChildren certSigmaS1Tbl h457_st A0 0 T 4 d458_l4 = true := checkDesubChildren_cons_of d464_ok d458_l5_ok
private def d465 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d465_ok : checkDesubTree certSigmaS1Tbl h457_st (A0.setS 0 3) d465 = true := rfl
private def d458_l3 : List DesubTree := d465 :: d458_l4
private theorem d458_l3_ok : checkDesubChildren certSigmaS1Tbl h457_st A0 0 T 3 d458_l3 = true := checkDesubChildren_cons_of d465_ok d458_l4_ok
private def d466 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d466_ok : checkDesubTree certSigmaS1Tbl h457_st (A0.setS 0 2) d466 = true := rfl
private def d458_l2 : List DesubTree := d466 :: d458_l3
private theorem d458_l2_ok : checkDesubChildren certSigmaS1Tbl h457_st A0 0 T 2 d458_l2 = true := checkDesubChildren_cons_of d466_ok d458_l3_ok
private def d467 : DesubTree := (DL 0)
private theorem d467_ok : checkDesubTree certSigmaS1Tbl h457_st (A0.setS 0 1) d467 = true := rfl
private def d458_l1 : List DesubTree := d467 :: d458_l2
private theorem d458_l1_ok : checkDesubChildren certSigmaS1Tbl h457_st A0 0 T 1 d458_l1 = true := checkDesubChildren_cons_of d467_ok d458_l2_ok
private def d468 : DesubTree := (DL 0)
private theorem d468_ok : checkDesubTree certSigmaS1Tbl h457_st (A0.setS 0 0) d468 = true := rfl
private def d458_l0 : List DesubTree := d468 :: d458_l1
private theorem d458_l0_ok : checkDesubChildren certSigmaS1Tbl h457_st A0 0 T 0 d458_l0 = true := checkDesubChildren_cons_of d468_ok d458_l1_ok
private def d458 : DesubTree := BS 0 d458_l0
private theorem d458_ok : checkDesubTree certSigmaS1Tbl h457_st A0 d458 = true := checkDesubTree_branchS_of rfl d458_l0_ok
private def h457 : HereWit := HD d458
private theorem h457_ok : checkHereWit certSigmaS1Tbl st_1926 3 [T,T,F,F,T,F,F,T,T,F,F,T] h457 = true := checkHereWit_deadDesub_of (st' := h457_st) rfl d458_ok
private def t456 : ShortTree := SL h457
private theorem t456_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,T,F,F,T,F,F,T,T,F,F,T] t456 = true := checkShortTree_leaf_of rfl h457_ok
private def t453 : ShortTree := SN (some h454) t455 t456
private theorem t453_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,F,F,T,F,F,T,T,F,F,T] t453 = true := checkShortTree_node_of h454_ok t455_ok t456_ok
private def t450 : ShortTree := SN (some h451) t452 t453
private theorem t450_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,F,T,F,F,T,T,F,F,T] t450 = true := checkShortTree_node_of h451_ok t452_ok t453_ok
private def t469 : ShortTree := PF
private theorem t469_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,F,T,F,F,T,T,F,F,T] t469 = true := rfl
private def t437 : ShortTree := SN (some h438) t450 t469
private theorem t437_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,T,F,F,T,T,F,F,T] t437 = true := checkShortTree_node_of h438_ok t450_ok t469_ok
private def h471_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F]] [F] [])] 7)
private def d472_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d472_tl_ok : checkDesubChildren certSigmaS1Tbl h471_st A0 0 T 10 d472_tl = true := rfl
private def d473 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d473_ok : checkDesubTree certSigmaS1Tbl h471_st (A0.setS 0 9) d473 = true := rfl
private def d472_l9 : List DesubTree := d473 :: d472_tl
private theorem d472_l9_ok : checkDesubChildren certSigmaS1Tbl h471_st A0 0 T 9 d472_l9 = true := checkDesubChildren_cons_of d473_ok d472_tl_ok
private def d474 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d474_ok : checkDesubTree certSigmaS1Tbl h471_st (A0.setS 0 8) d474 = true := rfl
private def d472_l8 : List DesubTree := d474 :: d472_l9
private theorem d472_l8_ok : checkDesubChildren certSigmaS1Tbl h471_st A0 0 T 8 d472_l8 = true := checkDesubChildren_cons_of d474_ok d472_l9_ok
private def d475 : DesubTree := (DL 0)
private theorem d475_ok : checkDesubTree certSigmaS1Tbl h471_st (A0.setS 0 7) d475 = true := rfl
private def d472_l7 : List DesubTree := d475 :: d472_l8
private theorem d472_l7_ok : checkDesubChildren certSigmaS1Tbl h471_st A0 0 T 7 d472_l7 = true := checkDesubChildren_cons_of d475_ok d472_l8_ok
private def d476 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d476_ok : checkDesubTree certSigmaS1Tbl h471_st (A0.setS 0 6) d476 = true := rfl
private def d472_l6 : List DesubTree := d476 :: d472_l7
private theorem d472_l6_ok : checkDesubChildren certSigmaS1Tbl h471_st A0 0 T 6 d472_l6 = true := checkDesubChildren_cons_of d476_ok d472_l7_ok
private def d477 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d477_ok : checkDesubTree certSigmaS1Tbl h471_st (A0.setS 0 5) d477 = true := rfl
private def d472_l5 : List DesubTree := d477 :: d472_l6
private theorem d472_l5_ok : checkDesubChildren certSigmaS1Tbl h471_st A0 0 T 5 d472_l5 = true := checkDesubChildren_cons_of d477_ok d472_l6_ok
private def d478 : DesubTree := (DL 0)
private theorem d478_ok : checkDesubTree certSigmaS1Tbl h471_st (A0.setS 0 4) d478 = true := rfl
private def d472_l4 : List DesubTree := d478 :: d472_l5
private theorem d472_l4_ok : checkDesubChildren certSigmaS1Tbl h471_st A0 0 T 4 d472_l4 = true := checkDesubChildren_cons_of d478_ok d472_l5_ok
private def d479 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d479_ok : checkDesubTree certSigmaS1Tbl h471_st (A0.setS 0 3) d479 = true := rfl
private def d472_l3 : List DesubTree := d479 :: d472_l4
private theorem d472_l3_ok : checkDesubChildren certSigmaS1Tbl h471_st A0 0 T 3 d472_l3 = true := checkDesubChildren_cons_of d479_ok d472_l4_ok
private def d480 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d480_ok : checkDesubTree certSigmaS1Tbl h471_st (A0.setS 0 2) d480 = true := rfl
private def d472_l2 : List DesubTree := d480 :: d472_l3
private theorem d472_l2_ok : checkDesubChildren certSigmaS1Tbl h471_st A0 0 T 2 d472_l2 = true := checkDesubChildren_cons_of d480_ok d472_l3_ok
private def d481 : DesubTree := (DL 0)
private theorem d481_ok : checkDesubTree certSigmaS1Tbl h471_st (A0.setS 0 1) d481 = true := rfl
private def d472_l1 : List DesubTree := d481 :: d472_l2
private theorem d472_l1_ok : checkDesubChildren certSigmaS1Tbl h471_st A0 0 T 1 d472_l1 = true := checkDesubChildren_cons_of d481_ok d472_l2_ok
private def d482 : DesubTree := (DL 0)
private theorem d482_ok : checkDesubTree certSigmaS1Tbl h471_st (A0.setS 0 0) d482 = true := rfl
private def d472_l0 : List DesubTree := d482 :: d472_l1
private theorem d472_l0_ok : checkDesubChildren certSigmaS1Tbl h471_st A0 0 T 0 d472_l0 = true := checkDesubChildren_cons_of d482_ok d472_l1_ok
private def d472 : DesubTree := BS 0 d472_l0
private theorem d472_ok : checkDesubTree certSigmaS1Tbl h471_st A0 d472 = true := checkDesubTree_branchS_of rfl d472_l0_ok
private def h471 : HereWit := HD d472
private theorem h471_ok : checkHereWit certSigmaS1Tbl st_1926 3 [T,T,F,F,T,T,F,F,T] h471 = true := checkHereWit_deadDesub_of (st' := h471_st) rfl d472_ok
private def h484 : HereWit := (DF 2)
private theorem h484_ok : checkHereWit certSigmaS1Tbl st_1926 3 [F,T,T,F,F,T,T,F,F,T] h484 = true := rfl
private def t485 : ShortTree := PF
private theorem t485_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,F,T,T,F,F,T,T,F,F,T] t485 = true := rfl
private def h487_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] [])] 7)
private def d488_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d488_tl_ok : checkDesubChildren certSigmaS1Tbl h487_st A0 0 T 10 d488_tl = true := rfl
private def d489 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d489_ok : checkDesubTree certSigmaS1Tbl h487_st (A0.setS 0 9) d489 = true := rfl
private def d488_l9 : List DesubTree := d489 :: d488_tl
private theorem d488_l9_ok : checkDesubChildren certSigmaS1Tbl h487_st A0 0 T 9 d488_l9 = true := checkDesubChildren_cons_of d489_ok d488_tl_ok
private def d490 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d490_ok : checkDesubTree certSigmaS1Tbl h487_st (A0.setS 0 8) d490 = true := rfl
private def d488_l8 : List DesubTree := d490 :: d488_l9
private theorem d488_l8_ok : checkDesubChildren certSigmaS1Tbl h487_st A0 0 T 8 d488_l8 = true := checkDesubChildren_cons_of d490_ok d488_l9_ok
private def d491 : DesubTree := (DL 0)
private theorem d491_ok : checkDesubTree certSigmaS1Tbl h487_st (A0.setS 0 7) d491 = true := rfl
private def d488_l7 : List DesubTree := d491 :: d488_l8
private theorem d488_l7_ok : checkDesubChildren certSigmaS1Tbl h487_st A0 0 T 7 d488_l7 = true := checkDesubChildren_cons_of d491_ok d488_l8_ok
private def d492 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d492_ok : checkDesubTree certSigmaS1Tbl h487_st (A0.setS 0 6) d492 = true := rfl
private def d488_l6 : List DesubTree := d492 :: d488_l7
private theorem d488_l6_ok : checkDesubChildren certSigmaS1Tbl h487_st A0 0 T 6 d488_l6 = true := checkDesubChildren_cons_of d492_ok d488_l7_ok
private def d493 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d493_ok : checkDesubTree certSigmaS1Tbl h487_st (A0.setS 0 5) d493 = true := rfl
private def d488_l5 : List DesubTree := d493 :: d488_l6
private theorem d488_l5_ok : checkDesubChildren certSigmaS1Tbl h487_st A0 0 T 5 d488_l5 = true := checkDesubChildren_cons_of d493_ok d488_l6_ok
private def d494 : DesubTree := (DL 0)
private theorem d494_ok : checkDesubTree certSigmaS1Tbl h487_st (A0.setS 0 4) d494 = true := rfl
private def d488_l4 : List DesubTree := d494 :: d488_l5
private theorem d488_l4_ok : checkDesubChildren certSigmaS1Tbl h487_st A0 0 T 4 d488_l4 = true := checkDesubChildren_cons_of d494_ok d488_l5_ok
private def d495 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d495_ok : checkDesubTree certSigmaS1Tbl h487_st (A0.setS 0 3) d495 = true := rfl
private def d488_l3 : List DesubTree := d495 :: d488_l4
private theorem d488_l3_ok : checkDesubChildren certSigmaS1Tbl h487_st A0 0 T 3 d488_l3 = true := checkDesubChildren_cons_of d495_ok d488_l4_ok
private def d496 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d496_ok : checkDesubTree certSigmaS1Tbl h487_st (A0.setS 0 2) d496 = true := rfl
private def d488_l2 : List DesubTree := d496 :: d488_l3
private theorem d488_l2_ok : checkDesubChildren certSigmaS1Tbl h487_st A0 0 T 2 d488_l2 = true := checkDesubChildren_cons_of d496_ok d488_l3_ok
private def d497 : DesubTree := (DL 0)
private theorem d497_ok : checkDesubTree certSigmaS1Tbl h487_st (A0.setS 0 1) d497 = true := rfl
private def d488_l1 : List DesubTree := d497 :: d488_l2
private theorem d488_l1_ok : checkDesubChildren certSigmaS1Tbl h487_st A0 0 T 1 d488_l1 = true := checkDesubChildren_cons_of d497_ok d488_l2_ok
private def d498 : DesubTree := (DL 0)
private theorem d498_ok : checkDesubTree certSigmaS1Tbl h487_st (A0.setS 0 0) d498 = true := rfl
private def d488_l0 : List DesubTree := d498 :: d488_l1
private theorem d488_l0_ok : checkDesubChildren certSigmaS1Tbl h487_st A0 0 T 0 d488_l0 = true := checkDesubChildren_cons_of d498_ok d488_l1_ok
private def d488 : DesubTree := BS 0 d488_l0
private theorem d488_ok : checkDesubTree certSigmaS1Tbl h487_st A0 d488 = true := checkDesubTree_branchS_of rfl d488_l0_ok
private def h487 : HereWit := HD d488
private theorem h487_ok : checkHereWit certSigmaS1Tbl st_1926 3 [T,F,T,T,F,F,T,T,F,F,T] h487 = true := checkHereWit_deadDesub_of (st' := h487_st) rfl d488_ok
private def t499 : ShortTree := (SL (HS (SW 2159 0 1 2 0 [2,0,1,3,5,4,6,7,8])))
private theorem t499_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,T,F,T,T,F,F,T,T,F,F,T] t499 = true := rfl
private def t500 : ShortTree := PF
private theorem t500_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,T,F,T,T,F,F,T,T,F,F,T] t500 = true := rfl
private def t486 : ShortTree := SN (some h487) t499 t500
private theorem t486_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,F,T,T,F,F,T,T,F,F,T] t486 = true := checkShortTree_node_of h487_ok t499_ok t500_ok
private def t483 : ShortTree := SN (some h484) t485 t486
private theorem t483_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,T,T,F,F,T,T,F,F,T] t483 = true := checkShortTree_node_of h484_ok t485_ok t486_ok
private def t501 : ShortTree := PF
private theorem t501_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,T,T,F,F,T,T,F,F,T] t501 = true := rfl
private def t470 : ShortTree := SN (some h471) t483 t501
private theorem t470_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,T,F,F,T,T,F,F,T] t470 = true := checkShortTree_node_of h471_ok t483_ok t501_ok
private def t424 : ShortTree := SN (some h425) t437 t470
private theorem t424_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,F,F,T,T,F,F,T] t424 = true := checkShortTree_node_of h425_ok t437_ok t470_ok
private def t421 : ShortTree := SN (some h422) t423 t424
private theorem t421_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,F,T,T,F,F,T] t421 = true := checkShortTree_node_of h422_ok t423_ok t424_ok
private def h503_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,F,T,T,F,F,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,T,T,F,F,T,F]] [F] [])] 7)
private def d504_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d504_tl_ok : checkDesubChildren certSigmaS1Tbl h503_st A0 0 T 10 d504_tl = true := rfl
private def d505 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d505_ok : checkDesubTree certSigmaS1Tbl h503_st (A0.setS 0 9) d505 = true := rfl
private def d504_l9 : List DesubTree := d505 :: d504_tl
private theorem d504_l9_ok : checkDesubChildren certSigmaS1Tbl h503_st A0 0 T 9 d504_l9 = true := checkDesubChildren_cons_of d505_ok d504_tl_ok
private def d506 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d506_ok : checkDesubTree certSigmaS1Tbl h503_st (A0.setS 0 8) d506 = true := rfl
private def d504_l8 : List DesubTree := d506 :: d504_l9
private theorem d504_l8_ok : checkDesubChildren certSigmaS1Tbl h503_st A0 0 T 8 d504_l8 = true := checkDesubChildren_cons_of d506_ok d504_l9_ok
private def d507 : DesubTree := (DL 0)
private theorem d507_ok : checkDesubTree certSigmaS1Tbl h503_st (A0.setS 0 7) d507 = true := rfl
private def d504_l7 : List DesubTree := d507 :: d504_l8
private theorem d504_l7_ok : checkDesubChildren certSigmaS1Tbl h503_st A0 0 T 7 d504_l7 = true := checkDesubChildren_cons_of d507_ok d504_l8_ok
private def d508 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d508_ok : checkDesubTree certSigmaS1Tbl h503_st (A0.setS 0 6) d508 = true := rfl
private def d504_l6 : List DesubTree := d508 :: d504_l7
private theorem d504_l6_ok : checkDesubChildren certSigmaS1Tbl h503_st A0 0 T 6 d504_l6 = true := checkDesubChildren_cons_of d508_ok d504_l7_ok
private def d509 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d509_ok : checkDesubTree certSigmaS1Tbl h503_st (A0.setS 0 5) d509 = true := rfl
private def d504_l5 : List DesubTree := d509 :: d504_l6
private theorem d504_l5_ok : checkDesubChildren certSigmaS1Tbl h503_st A0 0 T 5 d504_l5 = true := checkDesubChildren_cons_of d509_ok d504_l6_ok
private def d510 : DesubTree := (DL 0)
private theorem d510_ok : checkDesubTree certSigmaS1Tbl h503_st (A0.setS 0 4) d510 = true := rfl
private def d504_l4 : List DesubTree := d510 :: d504_l5
private theorem d504_l4_ok : checkDesubChildren certSigmaS1Tbl h503_st A0 0 T 4 d504_l4 = true := checkDesubChildren_cons_of d510_ok d504_l5_ok
private def d511 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d511_ok : checkDesubTree certSigmaS1Tbl h503_st (A0.setS 0 3) d511 = true := rfl
private def d504_l3 : List DesubTree := d511 :: d504_l4
private theorem d504_l3_ok : checkDesubChildren certSigmaS1Tbl h503_st A0 0 T 3 d504_l3 = true := checkDesubChildren_cons_of d511_ok d504_l4_ok
private def d512 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d512_ok : checkDesubTree certSigmaS1Tbl h503_st (A0.setS 0 2) d512 = true := rfl
private def d504_l2 : List DesubTree := d512 :: d504_l3
private theorem d504_l2_ok : checkDesubChildren certSigmaS1Tbl h503_st A0 0 T 2 d504_l2 = true := checkDesubChildren_cons_of d512_ok d504_l3_ok
private def d513 : DesubTree := (DL 0)
private theorem d513_ok : checkDesubTree certSigmaS1Tbl h503_st (A0.setS 0 1) d513 = true := rfl
private def d504_l1 : List DesubTree := d513 :: d504_l2
private theorem d504_l1_ok : checkDesubChildren certSigmaS1Tbl h503_st A0 0 T 1 d504_l1 = true := checkDesubChildren_cons_of d513_ok d504_l2_ok
private def d514 : DesubTree := (DL 0)
private theorem d514_ok : checkDesubTree certSigmaS1Tbl h503_st (A0.setS 0 0) d514 = true := rfl
private def d504_l0 : List DesubTree := d514 :: d504_l1
private theorem d504_l0_ok : checkDesubChildren certSigmaS1Tbl h503_st A0 0 T 0 d504_l0 = true := checkDesubChildren_cons_of d514_ok d504_l1_ok
private def d504 : DesubTree := BS 0 d504_l0
private theorem d504_ok : checkDesubTree certSigmaS1Tbl h503_st A0 d504 = true := checkDesubTree_branchS_of rfl d504_l0_ok
private def h503 : HereWit := HD d504
private theorem h503_ok : checkHereWit certSigmaS1Tbl st_1926 3 [T,F,T,T,F,F,T] h503 = true := checkHereWit_deadDesub_of (st' := h503_st) rfl d504_ok
private def h516_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,T,T,F,F,T,F]] [F] [])] 7)
private def d517_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d517_tl_ok : checkDesubChildren certSigmaS1Tbl h516_st A0 0 T 10 d517_tl = true := rfl
private def d518 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d518_ok : checkDesubTree certSigmaS1Tbl h516_st (A0.setS 0 9) d518 = true := rfl
private def d517_l9 : List DesubTree := d518 :: d517_tl
private theorem d517_l9_ok : checkDesubChildren certSigmaS1Tbl h516_st A0 0 T 9 d517_l9 = true := checkDesubChildren_cons_of d518_ok d517_tl_ok
private def d519 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d519_ok : checkDesubTree certSigmaS1Tbl h516_st (A0.setS 0 8) d519 = true := rfl
private def d517_l8 : List DesubTree := d519 :: d517_l9
private theorem d517_l8_ok : checkDesubChildren certSigmaS1Tbl h516_st A0 0 T 8 d517_l8 = true := checkDesubChildren_cons_of d519_ok d517_l9_ok
private def d520 : DesubTree := (DL 0)
private theorem d520_ok : checkDesubTree certSigmaS1Tbl h516_st (A0.setS 0 7) d520 = true := rfl
private def d517_l7 : List DesubTree := d520 :: d517_l8
private theorem d517_l7_ok : checkDesubChildren certSigmaS1Tbl h516_st A0 0 T 7 d517_l7 = true := checkDesubChildren_cons_of d520_ok d517_l8_ok
private def d521 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d521_ok : checkDesubTree certSigmaS1Tbl h516_st (A0.setS 0 6) d521 = true := rfl
private def d517_l6 : List DesubTree := d521 :: d517_l7
private theorem d517_l6_ok : checkDesubChildren certSigmaS1Tbl h516_st A0 0 T 6 d517_l6 = true := checkDesubChildren_cons_of d521_ok d517_l7_ok
private def d522 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d522_ok : checkDesubTree certSigmaS1Tbl h516_st (A0.setS 0 5) d522 = true := rfl
private def d517_l5 : List DesubTree := d522 :: d517_l6
private theorem d517_l5_ok : checkDesubChildren certSigmaS1Tbl h516_st A0 0 T 5 d517_l5 = true := checkDesubChildren_cons_of d522_ok d517_l6_ok
private def d523 : DesubTree := (DL 0)
private theorem d523_ok : checkDesubTree certSigmaS1Tbl h516_st (A0.setS 0 4) d523 = true := rfl
private def d517_l4 : List DesubTree := d523 :: d517_l5
private theorem d517_l4_ok : checkDesubChildren certSigmaS1Tbl h516_st A0 0 T 4 d517_l4 = true := checkDesubChildren_cons_of d523_ok d517_l5_ok
private def d524 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d524_ok : checkDesubTree certSigmaS1Tbl h516_st (A0.setS 0 3) d524 = true := rfl
private def d517_l3 : List DesubTree := d524 :: d517_l4
private theorem d517_l3_ok : checkDesubChildren certSigmaS1Tbl h516_st A0 0 T 3 d517_l3 = true := checkDesubChildren_cons_of d524_ok d517_l4_ok
private def d525 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d525_ok : checkDesubTree certSigmaS1Tbl h516_st (A0.setS 0 2) d525 = true := rfl
private def d517_l2 : List DesubTree := d525 :: d517_l3
private theorem d517_l2_ok : checkDesubChildren certSigmaS1Tbl h516_st A0 0 T 2 d517_l2 = true := checkDesubChildren_cons_of d525_ok d517_l3_ok
private def d526 : DesubTree := (DL 0)
private theorem d526_ok : checkDesubTree certSigmaS1Tbl h516_st (A0.setS 0 1) d526 = true := rfl
private def d517_l1 : List DesubTree := d526 :: d517_l2
private theorem d517_l1_ok : checkDesubChildren certSigmaS1Tbl h516_st A0 0 T 1 d517_l1 = true := checkDesubChildren_cons_of d526_ok d517_l2_ok
private def d527 : DesubTree := (DL 0)
private theorem d527_ok : checkDesubTree certSigmaS1Tbl h516_st (A0.setS 0 0) d527 = true := rfl
private def d517_l0 : List DesubTree := d527 :: d517_l1
private theorem d517_l0_ok : checkDesubChildren certSigmaS1Tbl h516_st A0 0 T 0 d517_l0 = true := checkDesubChildren_cons_of d527_ok d517_l1_ok
private def d517 : DesubTree := BS 0 d517_l0
private theorem d517_ok : checkDesubTree certSigmaS1Tbl h516_st A0 d517 = true := checkDesubTree_branchS_of rfl d517_l0_ok
private def h516 : HereWit := HD d517
private theorem h516_ok : checkHereWit certSigmaS1Tbl st_1926 3 [F,T,F,T,T,F,F,T] h516 = true := checkHereWit_deadDesub_of (st' := h516_st) rfl d517_ok
private def h529 : HereWit := (DF 2)
private theorem h529_ok : checkHereWit certSigmaS1Tbl st_1926 3 [F,F,T,F,T,T,F,F,T] h529 = true := rfl
private def t530 : ShortTree := PF
private theorem t530_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,F,F,T,F,T,T,F,F,T] t530 = true := rfl
private def h532_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 7)
private def d533_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d533_tl_ok : checkDesubChildren certSigmaS1Tbl h532_st A0 0 T 10 d533_tl = true := rfl
private def d534 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d534_ok : checkDesubTree certSigmaS1Tbl h532_st (A0.setS 0 9) d534 = true := rfl
private def d533_l9 : List DesubTree := d534 :: d533_tl
private theorem d533_l9_ok : checkDesubChildren certSigmaS1Tbl h532_st A0 0 T 9 d533_l9 = true := checkDesubChildren_cons_of d534_ok d533_tl_ok
private def d535 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d535_ok : checkDesubTree certSigmaS1Tbl h532_st (A0.setS 0 8) d535 = true := rfl
private def d533_l8 : List DesubTree := d535 :: d533_l9
private theorem d533_l8_ok : checkDesubChildren certSigmaS1Tbl h532_st A0 0 T 8 d533_l8 = true := checkDesubChildren_cons_of d535_ok d533_l9_ok
private def d536 : DesubTree := (DL 0)
private theorem d536_ok : checkDesubTree certSigmaS1Tbl h532_st (A0.setS 0 7) d536 = true := rfl
private def d533_l7 : List DesubTree := d536 :: d533_l8
private theorem d533_l7_ok : checkDesubChildren certSigmaS1Tbl h532_st A0 0 T 7 d533_l7 = true := checkDesubChildren_cons_of d536_ok d533_l8_ok
private def d537 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d537_ok : checkDesubTree certSigmaS1Tbl h532_st (A0.setS 0 6) d537 = true := rfl
private def d533_l6 : List DesubTree := d537 :: d533_l7
private theorem d533_l6_ok : checkDesubChildren certSigmaS1Tbl h532_st A0 0 T 6 d533_l6 = true := checkDesubChildren_cons_of d537_ok d533_l7_ok
private def d538 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d538_ok : checkDesubTree certSigmaS1Tbl h532_st (A0.setS 0 5) d538 = true := rfl
private def d533_l5 : List DesubTree := d538 :: d533_l6
private theorem d533_l5_ok : checkDesubChildren certSigmaS1Tbl h532_st A0 0 T 5 d533_l5 = true := checkDesubChildren_cons_of d538_ok d533_l6_ok
private def d539 : DesubTree := (DL 0)
private theorem d539_ok : checkDesubTree certSigmaS1Tbl h532_st (A0.setS 0 4) d539 = true := rfl
private def d533_l4 : List DesubTree := d539 :: d533_l5
private theorem d533_l4_ok : checkDesubChildren certSigmaS1Tbl h532_st A0 0 T 4 d533_l4 = true := checkDesubChildren_cons_of d539_ok d533_l5_ok
private def d540 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d540_ok : checkDesubTree certSigmaS1Tbl h532_st (A0.setS 0 3) d540 = true := rfl
private def d533_l3 : List DesubTree := d540 :: d533_l4
private theorem d533_l3_ok : checkDesubChildren certSigmaS1Tbl h532_st A0 0 T 3 d533_l3 = true := checkDesubChildren_cons_of d540_ok d533_l4_ok
private def d541 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d541_ok : checkDesubTree certSigmaS1Tbl h532_st (A0.setS 0 2) d541 = true := rfl
private def d533_l2 : List DesubTree := d541 :: d533_l3
private theorem d533_l2_ok : checkDesubChildren certSigmaS1Tbl h532_st A0 0 T 2 d533_l2 = true := checkDesubChildren_cons_of d541_ok d533_l3_ok
private def d542 : DesubTree := (DL 0)
private theorem d542_ok : checkDesubTree certSigmaS1Tbl h532_st (A0.setS 0 1) d542 = true := rfl
private def d533_l1 : List DesubTree := d542 :: d533_l2
private theorem d533_l1_ok : checkDesubChildren certSigmaS1Tbl h532_st A0 0 T 1 d533_l1 = true := checkDesubChildren_cons_of d542_ok d533_l2_ok
private def d543 : DesubTree := (DL 0)
private theorem d543_ok : checkDesubTree certSigmaS1Tbl h532_st (A0.setS 0 0) d543 = true := rfl
private def d533_l0 : List DesubTree := d543 :: d533_l1
private theorem d533_l0_ok : checkDesubChildren certSigmaS1Tbl h532_st A0 0 T 0 d533_l0 = true := checkDesubChildren_cons_of d543_ok d533_l1_ok
private def d533 : DesubTree := BS 0 d533_l0
private theorem d533_ok : checkDesubTree certSigmaS1Tbl h532_st A0 d533 = true := checkDesubTree_branchS_of rfl d533_l0_ok
private def h532 : HereWit := HD d533
private theorem h532_ok : checkHereWit certSigmaS1Tbl st_1926 3 [T,F,F,T,F,T,T,F,F,T] h532 = true := checkHereWit_deadDesub_of (st' := h532_st) rfl d533_ok
private def h545_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] [])] 7)
private def d546_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d546_tl_ok : checkDesubChildren certSigmaS1Tbl h545_st A0 0 T 10 d546_tl = true := rfl
private def d547 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d547_ok : checkDesubTree certSigmaS1Tbl h545_st (A0.setS 0 9) d547 = true := rfl
private def d546_l9 : List DesubTree := d547 :: d546_tl
private theorem d546_l9_ok : checkDesubChildren certSigmaS1Tbl h545_st A0 0 T 9 d546_l9 = true := checkDesubChildren_cons_of d547_ok d546_tl_ok
private def d548 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d548_ok : checkDesubTree certSigmaS1Tbl h545_st (A0.setS 0 8) d548 = true := rfl
private def d546_l8 : List DesubTree := d548 :: d546_l9
private theorem d546_l8_ok : checkDesubChildren certSigmaS1Tbl h545_st A0 0 T 8 d546_l8 = true := checkDesubChildren_cons_of d548_ok d546_l9_ok
private def d549 : DesubTree := (DL 0)
private theorem d549_ok : checkDesubTree certSigmaS1Tbl h545_st (A0.setS 0 7) d549 = true := rfl
private def d546_l7 : List DesubTree := d549 :: d546_l8
private theorem d546_l7_ok : checkDesubChildren certSigmaS1Tbl h545_st A0 0 T 7 d546_l7 = true := checkDesubChildren_cons_of d549_ok d546_l8_ok
private def d550 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d550_ok : checkDesubTree certSigmaS1Tbl h545_st (A0.setS 0 6) d550 = true := rfl
private def d546_l6 : List DesubTree := d550 :: d546_l7
private theorem d546_l6_ok : checkDesubChildren certSigmaS1Tbl h545_st A0 0 T 6 d546_l6 = true := checkDesubChildren_cons_of d550_ok d546_l7_ok
private def d551 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d551_ok : checkDesubTree certSigmaS1Tbl h545_st (A0.setS 0 5) d551 = true := rfl
private def d546_l5 : List DesubTree := d551 :: d546_l6
private theorem d546_l5_ok : checkDesubChildren certSigmaS1Tbl h545_st A0 0 T 5 d546_l5 = true := checkDesubChildren_cons_of d551_ok d546_l6_ok
private def d552 : DesubTree := (DL 0)
private theorem d552_ok : checkDesubTree certSigmaS1Tbl h545_st (A0.setS 0 4) d552 = true := rfl
private def d546_l4 : List DesubTree := d552 :: d546_l5
private theorem d546_l4_ok : checkDesubChildren certSigmaS1Tbl h545_st A0 0 T 4 d546_l4 = true := checkDesubChildren_cons_of d552_ok d546_l5_ok
private def d553 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d553_ok : checkDesubTree certSigmaS1Tbl h545_st (A0.setS 0 3) d553 = true := rfl
private def d546_l3 : List DesubTree := d553 :: d546_l4
private theorem d546_l3_ok : checkDesubChildren certSigmaS1Tbl h545_st A0 0 T 3 d546_l3 = true := checkDesubChildren_cons_of d553_ok d546_l4_ok
private def d554 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d554_ok : checkDesubTree certSigmaS1Tbl h545_st (A0.setS 0 2) d554 = true := rfl
private def d546_l2 : List DesubTree := d554 :: d546_l3
private theorem d546_l2_ok : checkDesubChildren certSigmaS1Tbl h545_st A0 0 T 2 d546_l2 = true := checkDesubChildren_cons_of d554_ok d546_l3_ok
private def d555 : DesubTree := (DL 0)
private theorem d555_ok : checkDesubTree certSigmaS1Tbl h545_st (A0.setS 0 1) d555 = true := rfl
private def d546_l1 : List DesubTree := d555 :: d546_l2
private theorem d546_l1_ok : checkDesubChildren certSigmaS1Tbl h545_st A0 0 T 1 d546_l1 = true := checkDesubChildren_cons_of d555_ok d546_l2_ok
private def d556 : DesubTree := (DL 0)
private theorem d556_ok : checkDesubTree certSigmaS1Tbl h545_st (A0.setS 0 0) d556 = true := rfl
private def d546_l0 : List DesubTree := d556 :: d546_l1
private theorem d546_l0_ok : checkDesubChildren certSigmaS1Tbl h545_st A0 0 T 0 d546_l0 = true := checkDesubChildren_cons_of d556_ok d546_l1_ok
private def d546 : DesubTree := BS 0 d546_l0
private theorem d546_ok : checkDesubTree certSigmaS1Tbl h545_st A0 d546 = true := checkDesubTree_branchS_of rfl d546_l0_ok
private def h545 : HereWit := HD d546
private theorem h545_ok : checkHereWit certSigmaS1Tbl st_1926 3 [F,T,F,F,T,F,T,T,F,F,T] h545 = true := checkHereWit_deadDesub_of (st' := h545_st) rfl d546_ok
private def t557 : ShortTree := (SL (DF 2))
private theorem t557_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,F,T,F,F,T,F,T,T,F,F,T] t557 = true := rfl
private def t558 : ShortTree := PF
private theorem t558_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,F,T,F,F,T,F,T,T,F,F,T] t558 = true := rfl
private def t544 : ShortTree := SN (some h545) t557 t558
private theorem t544_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,T,F,F,T,F,T,T,F,F,T] t544 = true := checkShortTree_node_of h545_ok t557_ok t558_ok
private def t559 : ShortTree := (PR 2 2)
private theorem t559_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,T,F,F,T,F,T,T,F,F,T] t559 = true := rfl
private def t531 : ShortTree := SN (some h532) t544 t559
private theorem t531_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,F,F,T,F,T,T,F,F,T] t531 = true := checkShortTree_node_of h532_ok t544_ok t559_ok
private def t528 : ShortTree := SN (some h529) t530 t531
private theorem t528_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,F,T,F,T,T,F,F,T] t528 = true := checkShortTree_node_of h529_ok t530_ok t531_ok
private def t560 : ShortTree := PF
private theorem t560_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,F,T,F,T,T,F,F,T] t560 = true := rfl
private def t515 : ShortTree := SN (some h516) t528 t560
private theorem t515_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,T,F,T,T,F,F,T] t515 = true := checkShortTree_node_of h516_ok t528_ok t560_ok
private def t561 : ShortTree := PF
private theorem t561_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,T,F,T,T,F,F,T] t561 = true := rfl
private def t502 : ShortTree := SN (some h503) t515 t561
private theorem t502_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,F,T,T,F,F,T] t502 = true := checkShortTree_node_of h503_ok t515_ok t561_ok
private def t419 : ShortTree := SN (some h420) t421 t502
private theorem t419_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,T,T,F,F,T] t419 = true := checkShortTree_node_of h420_ok t421_ok t502_ok
private def t562 : ShortTree := PF
private theorem t562_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,T,T,F,F,T] t562 = true := rfl
private def t417 : ShortTree := SN (some h418) t419 t562
private theorem t417_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,T,F,F,T] t417 = true := checkShortTree_node_of h418_ok t419_ok t562_ok
private def t326 : ShortTree := SN (some h327) t339 t417
private theorem t326_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,F,F,T] t326 = true := checkShortTree_node_of h327_ok t339_ok t417_ok
private def t323 : ShortTree := SN (some h324) t325 t326
private theorem t323_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,F,T] t323 = true := checkShortTree_node_of h324_ok t325_ok t326_ok
private def t563 : ShortTree := (PR 2 2)
private theorem t563_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,F,T] t563 = true := rfl
private def t310 : ShortTree := SN (some h311) t323 t563
private theorem t310_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,T] t310 = true := checkShortTree_node_of h311_ok t323_ok t563_ok
private def h565_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F]] [F] [])] 7)
private def d566_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d566_tl_ok : checkDesubChildren certSigmaS1Tbl h565_st A0 0 T 10 d566_tl = true := rfl
private def d567 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d567_ok : checkDesubTree certSigmaS1Tbl h565_st (A0.setS 0 9) d567 = true := rfl
private def d566_l9 : List DesubTree := d567 :: d566_tl
private theorem d566_l9_ok : checkDesubChildren certSigmaS1Tbl h565_st A0 0 T 9 d566_l9 = true := checkDesubChildren_cons_of d567_ok d566_tl_ok
private def d568 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d568_ok : checkDesubTree certSigmaS1Tbl h565_st (A0.setS 0 8) d568 = true := rfl
private def d566_l8 : List DesubTree := d568 :: d566_l9
private theorem d566_l8_ok : checkDesubChildren certSigmaS1Tbl h565_st A0 0 T 8 d566_l8 = true := checkDesubChildren_cons_of d568_ok d566_l9_ok
private def d569 : DesubTree := (DL 0)
private theorem d569_ok : checkDesubTree certSigmaS1Tbl h565_st (A0.setS 0 7) d569 = true := rfl
private def d566_l7 : List DesubTree := d569 :: d566_l8
private theorem d566_l7_ok : checkDesubChildren certSigmaS1Tbl h565_st A0 0 T 7 d566_l7 = true := checkDesubChildren_cons_of d569_ok d566_l8_ok
private def d570 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d570_ok : checkDesubTree certSigmaS1Tbl h565_st (A0.setS 0 6) d570 = true := rfl
private def d566_l6 : List DesubTree := d570 :: d566_l7
private theorem d566_l6_ok : checkDesubChildren certSigmaS1Tbl h565_st A0 0 T 6 d566_l6 = true := checkDesubChildren_cons_of d570_ok d566_l7_ok
private def d571 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d571_ok : checkDesubTree certSigmaS1Tbl h565_st (A0.setS 0 5) d571 = true := rfl
private def d566_l5 : List DesubTree := d571 :: d566_l6
private theorem d566_l5_ok : checkDesubChildren certSigmaS1Tbl h565_st A0 0 T 5 d566_l5 = true := checkDesubChildren_cons_of d571_ok d566_l6_ok
private def d572 : DesubTree := (DL 0)
private theorem d572_ok : checkDesubTree certSigmaS1Tbl h565_st (A0.setS 0 4) d572 = true := rfl
private def d566_l4 : List DesubTree := d572 :: d566_l5
private theorem d566_l4_ok : checkDesubChildren certSigmaS1Tbl h565_st A0 0 T 4 d566_l4 = true := checkDesubChildren_cons_of d572_ok d566_l5_ok
private def d573 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d573_ok : checkDesubTree certSigmaS1Tbl h565_st (A0.setS 0 3) d573 = true := rfl
private def d566_l3 : List DesubTree := d573 :: d566_l4
private theorem d566_l3_ok : checkDesubChildren certSigmaS1Tbl h565_st A0 0 T 3 d566_l3 = true := checkDesubChildren_cons_of d573_ok d566_l4_ok
private def d574 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d574_ok : checkDesubTree certSigmaS1Tbl h565_st (A0.setS 0 2) d574 = true := rfl
private def d566_l2 : List DesubTree := d574 :: d566_l3
private theorem d566_l2_ok : checkDesubChildren certSigmaS1Tbl h565_st A0 0 T 2 d566_l2 = true := checkDesubChildren_cons_of d574_ok d566_l3_ok
private def d575 : DesubTree := (DL 0)
private theorem d575_ok : checkDesubTree certSigmaS1Tbl h565_st (A0.setS 0 1) d575 = true := rfl
private def d566_l1 : List DesubTree := d575 :: d566_l2
private theorem d566_l1_ok : checkDesubChildren certSigmaS1Tbl h565_st A0 0 T 1 d566_l1 = true := checkDesubChildren_cons_of d575_ok d566_l2_ok
private def d576 : DesubTree := (DL 0)
private theorem d576_ok : checkDesubTree certSigmaS1Tbl h565_st (A0.setS 0 0) d576 = true := rfl
private def d566_l0 : List DesubTree := d576 :: d566_l1
private theorem d566_l0_ok : checkDesubChildren certSigmaS1Tbl h565_st A0 0 T 0 d566_l0 = true := checkDesubChildren_cons_of d576_ok d566_l1_ok
private def d566 : DesubTree := BS 0 d566_l0
private theorem d566_ok : checkDesubTree certSigmaS1Tbl h565_st A0 d566 = true := checkDesubTree_branchS_of rfl d566_l0_ok
private def h565 : HereWit := HD d566
private theorem h565_ok : checkHereWit certSigmaS1Tbl st_1926 3 [T,T] h565 = true := checkHereWit_deadDesub_of (st' := h565_st) rfl d566_ok
private def h578_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,F,T,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,T,F]] [F] [])] 7)
private def d579_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d579_tl_ok : checkDesubChildren certSigmaS1Tbl h578_st A0 0 T 10 d579_tl = true := rfl
private def d580 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d580_ok : checkDesubTree certSigmaS1Tbl h578_st (A0.setS 0 9) d580 = true := rfl
private def d579_l9 : List DesubTree := d580 :: d579_tl
private theorem d579_l9_ok : checkDesubChildren certSigmaS1Tbl h578_st A0 0 T 9 d579_l9 = true := checkDesubChildren_cons_of d580_ok d579_tl_ok
private def d581 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d581_ok : checkDesubTree certSigmaS1Tbl h578_st (A0.setS 0 8) d581 = true := rfl
private def d579_l8 : List DesubTree := d581 :: d579_l9
private theorem d579_l8_ok : checkDesubChildren certSigmaS1Tbl h578_st A0 0 T 8 d579_l8 = true := checkDesubChildren_cons_of d581_ok d579_l9_ok
private def d582 : DesubTree := (DL 0)
private theorem d582_ok : checkDesubTree certSigmaS1Tbl h578_st (A0.setS 0 7) d582 = true := rfl
private def d579_l7 : List DesubTree := d582 :: d579_l8
private theorem d579_l7_ok : checkDesubChildren certSigmaS1Tbl h578_st A0 0 T 7 d579_l7 = true := checkDesubChildren_cons_of d582_ok d579_l8_ok
private def d583 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d583_ok : checkDesubTree certSigmaS1Tbl h578_st (A0.setS 0 6) d583 = true := rfl
private def d579_l6 : List DesubTree := d583 :: d579_l7
private theorem d579_l6_ok : checkDesubChildren certSigmaS1Tbl h578_st A0 0 T 6 d579_l6 = true := checkDesubChildren_cons_of d583_ok d579_l7_ok
private def d584 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d584_ok : checkDesubTree certSigmaS1Tbl h578_st (A0.setS 0 5) d584 = true := rfl
private def d579_l5 : List DesubTree := d584 :: d579_l6
private theorem d579_l5_ok : checkDesubChildren certSigmaS1Tbl h578_st A0 0 T 5 d579_l5 = true := checkDesubChildren_cons_of d584_ok d579_l6_ok
private def d585 : DesubTree := (DL 0)
private theorem d585_ok : checkDesubTree certSigmaS1Tbl h578_st (A0.setS 0 4) d585 = true := rfl
private def d579_l4 : List DesubTree := d585 :: d579_l5
private theorem d579_l4_ok : checkDesubChildren certSigmaS1Tbl h578_st A0 0 T 4 d579_l4 = true := checkDesubChildren_cons_of d585_ok d579_l5_ok
private def d586 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d586_ok : checkDesubTree certSigmaS1Tbl h578_st (A0.setS 0 3) d586 = true := rfl
private def d579_l3 : List DesubTree := d586 :: d579_l4
private theorem d579_l3_ok : checkDesubChildren certSigmaS1Tbl h578_st A0 0 T 3 d579_l3 = true := checkDesubChildren_cons_of d586_ok d579_l4_ok
private def d587 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d587_ok : checkDesubTree certSigmaS1Tbl h578_st (A0.setS 0 2) d587 = true := rfl
private def d579_l2 : List DesubTree := d587 :: d579_l3
private theorem d579_l2_ok : checkDesubChildren certSigmaS1Tbl h578_st A0 0 T 2 d579_l2 = true := checkDesubChildren_cons_of d587_ok d579_l3_ok
private def d588 : DesubTree := (DL 0)
private theorem d588_ok : checkDesubTree certSigmaS1Tbl h578_st (A0.setS 0 1) d588 = true := rfl
private def d579_l1 : List DesubTree := d588 :: d579_l2
private theorem d579_l1_ok : checkDesubChildren certSigmaS1Tbl h578_st A0 0 T 1 d579_l1 = true := checkDesubChildren_cons_of d588_ok d579_l2_ok
private def d589 : DesubTree := (DL 0)
private theorem d589_ok : checkDesubTree certSigmaS1Tbl h578_st (A0.setS 0 0) d589 = true := rfl
private def d579_l0 : List DesubTree := d589 :: d579_l1
private theorem d579_l0_ok : checkDesubChildren certSigmaS1Tbl h578_st A0 0 T 0 d579_l0 = true := checkDesubChildren_cons_of d589_ok d579_l1_ok
private def d579 : DesubTree := BS 0 d579_l0
private theorem d579_ok : checkDesubTree certSigmaS1Tbl h578_st A0 d579 = true := checkDesubTree_branchS_of rfl d579_l0_ok
private def h578 : HereWit := HD d579
private theorem h578_ok : checkHereWit certSigmaS1Tbl st_1926 3 [F,T,T] h578 = true := checkHereWit_deadDesub_of (st' := h578_st) rfl d579_ok
private def h591 : HereWit := (DF 2)
private theorem h591_ok : checkHereWit certSigmaS1Tbl st_1926 3 [F,F,T,T] h591 = true := rfl
private def t592 : ShortTree := PF
private theorem t592_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,F,F,T,T] t592 = true := rfl
private def h594_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,F,F,T,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,F,T,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,F,T,T,F]] [F] [])] 7)
private def d595_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d595_tl_ok : checkDesubChildren certSigmaS1Tbl h594_st A0 0 T 10 d595_tl = true := rfl
private def d596 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d596_ok : checkDesubTree certSigmaS1Tbl h594_st (A0.setS 0 9) d596 = true := rfl
private def d595_l9 : List DesubTree := d596 :: d595_tl
private theorem d595_l9_ok : checkDesubChildren certSigmaS1Tbl h594_st A0 0 T 9 d595_l9 = true := checkDesubChildren_cons_of d596_ok d595_tl_ok
private def d597 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d597_ok : checkDesubTree certSigmaS1Tbl h594_st (A0.setS 0 8) d597 = true := rfl
private def d595_l8 : List DesubTree := d597 :: d595_l9
private theorem d595_l8_ok : checkDesubChildren certSigmaS1Tbl h594_st A0 0 T 8 d595_l8 = true := checkDesubChildren_cons_of d597_ok d595_l9_ok
private def d598 : DesubTree := (DL 0)
private theorem d598_ok : checkDesubTree certSigmaS1Tbl h594_st (A0.setS 0 7) d598 = true := rfl
private def d595_l7 : List DesubTree := d598 :: d595_l8
private theorem d595_l7_ok : checkDesubChildren certSigmaS1Tbl h594_st A0 0 T 7 d595_l7 = true := checkDesubChildren_cons_of d598_ok d595_l8_ok
private def d599 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d599_ok : checkDesubTree certSigmaS1Tbl h594_st (A0.setS 0 6) d599 = true := rfl
private def d595_l6 : List DesubTree := d599 :: d595_l7
private theorem d595_l6_ok : checkDesubChildren certSigmaS1Tbl h594_st A0 0 T 6 d595_l6 = true := checkDesubChildren_cons_of d599_ok d595_l7_ok
private def d600 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d600_ok : checkDesubTree certSigmaS1Tbl h594_st (A0.setS 0 5) d600 = true := rfl
private def d595_l5 : List DesubTree := d600 :: d595_l6
private theorem d595_l5_ok : checkDesubChildren certSigmaS1Tbl h594_st A0 0 T 5 d595_l5 = true := checkDesubChildren_cons_of d600_ok d595_l6_ok
private def d601 : DesubTree := (DL 0)
private theorem d601_ok : checkDesubTree certSigmaS1Tbl h594_st (A0.setS 0 4) d601 = true := rfl
private def d595_l4 : List DesubTree := d601 :: d595_l5
private theorem d595_l4_ok : checkDesubChildren certSigmaS1Tbl h594_st A0 0 T 4 d595_l4 = true := checkDesubChildren_cons_of d601_ok d595_l5_ok
private def d602 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d602_ok : checkDesubTree certSigmaS1Tbl h594_st (A0.setS 0 3) d602 = true := rfl
private def d595_l3 : List DesubTree := d602 :: d595_l4
private theorem d595_l3_ok : checkDesubChildren certSigmaS1Tbl h594_st A0 0 T 3 d595_l3 = true := checkDesubChildren_cons_of d602_ok d595_l4_ok
private def d603 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d603_ok : checkDesubTree certSigmaS1Tbl h594_st (A0.setS 0 2) d603 = true := rfl
private def d595_l2 : List DesubTree := d603 :: d595_l3
private theorem d595_l2_ok : checkDesubChildren certSigmaS1Tbl h594_st A0 0 T 2 d595_l2 = true := checkDesubChildren_cons_of d603_ok d595_l3_ok
private def d604 : DesubTree := (DL 0)
private theorem d604_ok : checkDesubTree certSigmaS1Tbl h594_st (A0.setS 0 1) d604 = true := rfl
private def d595_l1 : List DesubTree := d604 :: d595_l2
private theorem d595_l1_ok : checkDesubChildren certSigmaS1Tbl h594_st A0 0 T 1 d595_l1 = true := checkDesubChildren_cons_of d604_ok d595_l2_ok
private def d605 : DesubTree := (DL 0)
private theorem d605_ok : checkDesubTree certSigmaS1Tbl h594_st (A0.setS 0 0) d605 = true := rfl
private def d595_l0 : List DesubTree := d605 :: d595_l1
private theorem d595_l0_ok : checkDesubChildren certSigmaS1Tbl h594_st A0 0 T 0 d595_l0 = true := checkDesubChildren_cons_of d605_ok d595_l1_ok
private def d595 : DesubTree := BS 0 d595_l0
private theorem d595_ok : checkDesubTree certSigmaS1Tbl h594_st A0 d595 = true := checkDesubTree_branchS_of rfl d595_l0_ok
private def h594 : HereWit := HD d595
private theorem h594_ok : checkHereWit certSigmaS1Tbl st_1926 3 [T,F,F,T,T] h594 = true := checkHereWit_deadDesub_of (st' := h594_st) rfl d595_ok
private def h607 : HereWit := (HS (SW 2160 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h607_ok : checkHereWit certSigmaS1Tbl st_1926 3 [F,T,F,F,T,T] h607 = true := rfl
private def h609 : HereWit := (DF 2)
private theorem h609_ok : checkHereWit certSigmaS1Tbl st_1926 3 [F,F,T,F,F,T,T] h609 = true := rfl
private def t610 : ShortTree := PF
private theorem t610_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,F,F,T,F,F,T,T] t610 = true := rfl
private def h612 : HereWit := (DF 2)
private theorem h612_ok : checkHereWit certSigmaS1Tbl st_1926 3 [T,F,F,T,F,F,T,T] h612 = true := rfl
private def t613 : ShortTree := PF
private theorem t613_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,T,F,F,T,F,F,T,T] t613 = true := rfl
private def h615_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F,F,T,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,F,F,T,T,F]] [F] [])] 7)
private def d616_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d616_tl_ok : checkDesubChildren certSigmaS1Tbl h615_st A0 0 T 10 d616_tl = true := rfl
private def d617 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d617_ok : checkDesubTree certSigmaS1Tbl h615_st (A0.setS 0 9) d617 = true := rfl
private def d616_l9 : List DesubTree := d617 :: d616_tl
private theorem d616_l9_ok : checkDesubChildren certSigmaS1Tbl h615_st A0 0 T 9 d616_l9 = true := checkDesubChildren_cons_of d617_ok d616_tl_ok
private def d618 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d618_ok : checkDesubTree certSigmaS1Tbl h615_st (A0.setS 0 8) d618 = true := rfl
private def d616_l8 : List DesubTree := d618 :: d616_l9
private theorem d616_l8_ok : checkDesubChildren certSigmaS1Tbl h615_st A0 0 T 8 d616_l8 = true := checkDesubChildren_cons_of d618_ok d616_l9_ok
private def d619 : DesubTree := (DL 0)
private theorem d619_ok : checkDesubTree certSigmaS1Tbl h615_st (A0.setS 0 7) d619 = true := rfl
private def d616_l7 : List DesubTree := d619 :: d616_l8
private theorem d616_l7_ok : checkDesubChildren certSigmaS1Tbl h615_st A0 0 T 7 d616_l7 = true := checkDesubChildren_cons_of d619_ok d616_l8_ok
private def d620 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d620_ok : checkDesubTree certSigmaS1Tbl h615_st (A0.setS 0 6) d620 = true := rfl
private def d616_l6 : List DesubTree := d620 :: d616_l7
private theorem d616_l6_ok : checkDesubChildren certSigmaS1Tbl h615_st A0 0 T 6 d616_l6 = true := checkDesubChildren_cons_of d620_ok d616_l7_ok
private def d621 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d621_ok : checkDesubTree certSigmaS1Tbl h615_st (A0.setS 0 5) d621 = true := rfl
private def d616_l5 : List DesubTree := d621 :: d616_l6
private theorem d616_l5_ok : checkDesubChildren certSigmaS1Tbl h615_st A0 0 T 5 d616_l5 = true := checkDesubChildren_cons_of d621_ok d616_l6_ok
private def d622 : DesubTree := (DL 0)
private theorem d622_ok : checkDesubTree certSigmaS1Tbl h615_st (A0.setS 0 4) d622 = true := rfl
private def d616_l4 : List DesubTree := d622 :: d616_l5
private theorem d616_l4_ok : checkDesubChildren certSigmaS1Tbl h615_st A0 0 T 4 d616_l4 = true := checkDesubChildren_cons_of d622_ok d616_l5_ok
private def d623 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d623_ok : checkDesubTree certSigmaS1Tbl h615_st (A0.setS 0 3) d623 = true := rfl
private def d616_l3 : List DesubTree := d623 :: d616_l4
private theorem d616_l3_ok : checkDesubChildren certSigmaS1Tbl h615_st A0 0 T 3 d616_l3 = true := checkDesubChildren_cons_of d623_ok d616_l4_ok
private def d624 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d624_ok : checkDesubTree certSigmaS1Tbl h615_st (A0.setS 0 2) d624 = true := rfl
private def d616_l2 : List DesubTree := d624 :: d616_l3
private theorem d616_l2_ok : checkDesubChildren certSigmaS1Tbl h615_st A0 0 T 2 d616_l2 = true := checkDesubChildren_cons_of d624_ok d616_l3_ok
private def d625 : DesubTree := (DL 0)
private theorem d625_ok : checkDesubTree certSigmaS1Tbl h615_st (A0.setS 0 1) d625 = true := rfl
private def d616_l1 : List DesubTree := d625 :: d616_l2
private theorem d616_l1_ok : checkDesubChildren certSigmaS1Tbl h615_st A0 0 T 1 d616_l1 = true := checkDesubChildren_cons_of d625_ok d616_l2_ok
private def d626 : DesubTree := (DL 0)
private theorem d626_ok : checkDesubTree certSigmaS1Tbl h615_st (A0.setS 0 0) d626 = true := rfl
private def d616_l0 : List DesubTree := d626 :: d616_l1
private theorem d616_l0_ok : checkDesubChildren certSigmaS1Tbl h615_st A0 0 T 0 d616_l0 = true := checkDesubChildren_cons_of d626_ok d616_l1_ok
private def d616 : DesubTree := BS 0 d616_l0
private theorem d616_ok : checkDesubTree certSigmaS1Tbl h615_st A0 d616 = true := checkDesubTree_branchS_of rfl d616_l0_ok
private def h615 : HereWit := HD d616
private theorem h615_ok : checkHereWit certSigmaS1Tbl st_1926 3 [T,T,F,F,T,F,F,T,T] h615 = true := checkHereWit_deadDesub_of (st' := h615_st) rfl d616_ok
private def h628_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,T,F,F,T,F,F,T,T,F]] [F] [])] 7)
private def d629_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d629_tl_ok : checkDesubChildren certSigmaS1Tbl h628_st A0 0 T 10 d629_tl = true := rfl
private def d630 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d630_ok : checkDesubTree certSigmaS1Tbl h628_st (A0.setS 0 9) d630 = true := rfl
private def d629_l9 : List DesubTree := d630 :: d629_tl
private theorem d629_l9_ok : checkDesubChildren certSigmaS1Tbl h628_st A0 0 T 9 d629_l9 = true := checkDesubChildren_cons_of d630_ok d629_tl_ok
private def d631 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d631_ok : checkDesubTree certSigmaS1Tbl h628_st (A0.setS 0 8) d631 = true := rfl
private def d629_l8 : List DesubTree := d631 :: d629_l9
private theorem d629_l8_ok : checkDesubChildren certSigmaS1Tbl h628_st A0 0 T 8 d629_l8 = true := checkDesubChildren_cons_of d631_ok d629_l9_ok
private def d632 : DesubTree := (DL 0)
private theorem d632_ok : checkDesubTree certSigmaS1Tbl h628_st (A0.setS 0 7) d632 = true := rfl
private def d629_l7 : List DesubTree := d632 :: d629_l8
private theorem d629_l7_ok : checkDesubChildren certSigmaS1Tbl h628_st A0 0 T 7 d629_l7 = true := checkDesubChildren_cons_of d632_ok d629_l8_ok
private def d633 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d633_ok : checkDesubTree certSigmaS1Tbl h628_st (A0.setS 0 6) d633 = true := rfl
private def d629_l6 : List DesubTree := d633 :: d629_l7
private theorem d629_l6_ok : checkDesubChildren certSigmaS1Tbl h628_st A0 0 T 6 d629_l6 = true := checkDesubChildren_cons_of d633_ok d629_l7_ok
private def d634 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d634_ok : checkDesubTree certSigmaS1Tbl h628_st (A0.setS 0 5) d634 = true := rfl
private def d629_l5 : List DesubTree := d634 :: d629_l6
private theorem d629_l5_ok : checkDesubChildren certSigmaS1Tbl h628_st A0 0 T 5 d629_l5 = true := checkDesubChildren_cons_of d634_ok d629_l6_ok
private def d635 : DesubTree := (DL 0)
private theorem d635_ok : checkDesubTree certSigmaS1Tbl h628_st (A0.setS 0 4) d635 = true := rfl
private def d629_l4 : List DesubTree := d635 :: d629_l5
private theorem d629_l4_ok : checkDesubChildren certSigmaS1Tbl h628_st A0 0 T 4 d629_l4 = true := checkDesubChildren_cons_of d635_ok d629_l5_ok
private def d636 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d636_ok : checkDesubTree certSigmaS1Tbl h628_st (A0.setS 0 3) d636 = true := rfl
private def d629_l3 : List DesubTree := d636 :: d629_l4
private theorem d629_l3_ok : checkDesubChildren certSigmaS1Tbl h628_st A0 0 T 3 d629_l3 = true := checkDesubChildren_cons_of d636_ok d629_l4_ok
private def d637 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d637_ok : checkDesubTree certSigmaS1Tbl h628_st (A0.setS 0 2) d637 = true := rfl
private def d629_l2 : List DesubTree := d637 :: d629_l3
private theorem d629_l2_ok : checkDesubChildren certSigmaS1Tbl h628_st A0 0 T 2 d629_l2 = true := checkDesubChildren_cons_of d637_ok d629_l3_ok
private def d638 : DesubTree := (DL 0)
private theorem d638_ok : checkDesubTree certSigmaS1Tbl h628_st (A0.setS 0 1) d638 = true := rfl
private def d629_l1 : List DesubTree := d638 :: d629_l2
private theorem d629_l1_ok : checkDesubChildren certSigmaS1Tbl h628_st A0 0 T 1 d629_l1 = true := checkDesubChildren_cons_of d638_ok d629_l2_ok
private def d639 : DesubTree := (DL 0)
private theorem d639_ok : checkDesubTree certSigmaS1Tbl h628_st (A0.setS 0 0) d639 = true := rfl
private def d629_l0 : List DesubTree := d639 :: d629_l1
private theorem d629_l0_ok : checkDesubChildren certSigmaS1Tbl h628_st A0 0 T 0 d629_l0 = true := checkDesubChildren_cons_of d639_ok d629_l1_ok
private def d629 : DesubTree := BS 0 d629_l0
private theorem d629_ok : checkDesubTree certSigmaS1Tbl h628_st A0 d629 = true := checkDesubTree_branchS_of rfl d629_l0_ok
private def h628 : HereWit := HD d629
private theorem h628_ok : checkHereWit certSigmaS1Tbl st_1926 3 [F,T,T,F,F,T,F,F,T,T] h628 = true := checkHereWit_deadDesub_of (st' := h628_st) rfl d629_ok
private def t640 : ShortTree := (SN (some (DF 2)) PF (SL (DF 2)))
private theorem t640_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,F,T,T,F,F,T,F,F,T,T] t640 = true := rfl
private def t641 : ShortTree := PF
private theorem t641_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,F,T,T,F,F,T,F,F,T,T] t641 = true := rfl
private def t627 : ShortTree := SN (some h628) t640 t641
private theorem t627_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,T,T,F,F,T,F,F,T,T] t627 = true := checkShortTree_node_of h628_ok t640_ok t641_ok
private def t642 : ShortTree := PF
private theorem t642_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,T,T,F,F,T,F,F,T,T] t642 = true := rfl
private def t614 : ShortTree := SN (some h615) t627 t642
private theorem t614_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,T,F,F,T,F,F,T,T] t614 = true := checkShortTree_node_of h615_ok t627_ok t642_ok
private def t611 : ShortTree := SN (some h612) t613 t614
private theorem t611_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,F,F,T,F,F,T,T] t611 = true := checkShortTree_node_of h612_ok t613_ok t614_ok
private def t608 : ShortTree := SN (some h609) t610 t611
private theorem t608_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,F,T,F,F,T,T] t608 = true := checkShortTree_node_of h609_ok t610_ok t611_ok
private def t643 : ShortTree := PF
private theorem t643_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,F,T,F,F,T,T] t643 = true := rfl
private def t606 : ShortTree := SN (some h607) t608 t643
private theorem t606_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,T,F,F,T,T] t606 = true := checkShortTree_node_of h607_ok t608_ok t643_ok
private def h645_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,T,F]] [F] [])] 7)
private def d646_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d646_tl_ok : checkDesubChildren certSigmaS1Tbl h645_st A0 0 T 10 d646_tl = true := rfl
private def d647 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d647_ok : checkDesubTree certSigmaS1Tbl h645_st (A0.setS 0 9) d647 = true := rfl
private def d646_l9 : List DesubTree := d647 :: d646_tl
private theorem d646_l9_ok : checkDesubChildren certSigmaS1Tbl h645_st A0 0 T 9 d646_l9 = true := checkDesubChildren_cons_of d647_ok d646_tl_ok
private def d648 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d648_ok : checkDesubTree certSigmaS1Tbl h645_st (A0.setS 0 8) d648 = true := rfl
private def d646_l8 : List DesubTree := d648 :: d646_l9
private theorem d646_l8_ok : checkDesubChildren certSigmaS1Tbl h645_st A0 0 T 8 d646_l8 = true := checkDesubChildren_cons_of d648_ok d646_l9_ok
private def d649 : DesubTree := (DL 0)
private theorem d649_ok : checkDesubTree certSigmaS1Tbl h645_st (A0.setS 0 7) d649 = true := rfl
private def d646_l7 : List DesubTree := d649 :: d646_l8
private theorem d646_l7_ok : checkDesubChildren certSigmaS1Tbl h645_st A0 0 T 7 d646_l7 = true := checkDesubChildren_cons_of d649_ok d646_l8_ok
private def d650 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d650_ok : checkDesubTree certSigmaS1Tbl h645_st (A0.setS 0 6) d650 = true := rfl
private def d646_l6 : List DesubTree := d650 :: d646_l7
private theorem d646_l6_ok : checkDesubChildren certSigmaS1Tbl h645_st A0 0 T 6 d646_l6 = true := checkDesubChildren_cons_of d650_ok d646_l7_ok
private def d651 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d651_ok : checkDesubTree certSigmaS1Tbl h645_st (A0.setS 0 5) d651 = true := rfl
private def d646_l5 : List DesubTree := d651 :: d646_l6
private theorem d646_l5_ok : checkDesubChildren certSigmaS1Tbl h645_st A0 0 T 5 d646_l5 = true := checkDesubChildren_cons_of d651_ok d646_l6_ok
private def d652 : DesubTree := (DL 0)
private theorem d652_ok : checkDesubTree certSigmaS1Tbl h645_st (A0.setS 0 4) d652 = true := rfl
private def d646_l4 : List DesubTree := d652 :: d646_l5
private theorem d646_l4_ok : checkDesubChildren certSigmaS1Tbl h645_st A0 0 T 4 d646_l4 = true := checkDesubChildren_cons_of d652_ok d646_l5_ok
private def d653 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d653_ok : checkDesubTree certSigmaS1Tbl h645_st (A0.setS 0 3) d653 = true := rfl
private def d646_l3 : List DesubTree := d653 :: d646_l4
private theorem d646_l3_ok : checkDesubChildren certSigmaS1Tbl h645_st A0 0 T 3 d646_l3 = true := checkDesubChildren_cons_of d653_ok d646_l4_ok
private def d654 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d654_ok : checkDesubTree certSigmaS1Tbl h645_st (A0.setS 0 2) d654 = true := rfl
private def d646_l2 : List DesubTree := d654 :: d646_l3
private theorem d646_l2_ok : checkDesubChildren certSigmaS1Tbl h645_st A0 0 T 2 d646_l2 = true := checkDesubChildren_cons_of d654_ok d646_l3_ok
private def d655 : DesubTree := (DL 0)
private theorem d655_ok : checkDesubTree certSigmaS1Tbl h645_st (A0.setS 0 1) d655 = true := rfl
private def d646_l1 : List DesubTree := d655 :: d646_l2
private theorem d646_l1_ok : checkDesubChildren certSigmaS1Tbl h645_st A0 0 T 1 d646_l1 = true := checkDesubChildren_cons_of d655_ok d646_l2_ok
private def d656 : DesubTree := (DL 0)
private theorem d656_ok : checkDesubTree certSigmaS1Tbl h645_st (A0.setS 0 0) d656 = true := rfl
private def d646_l0 : List DesubTree := d656 :: d646_l1
private theorem d646_l0_ok : checkDesubChildren certSigmaS1Tbl h645_st A0 0 T 0 d646_l0 = true := checkDesubChildren_cons_of d656_ok d646_l1_ok
private def d646 : DesubTree := BS 0 d646_l0
private theorem d646_ok : checkDesubTree certSigmaS1Tbl h645_st A0 d646 = true := checkDesubTree_branchS_of rfl d646_l0_ok
private def h645 : HereWit := HD d646
private theorem h645_ok : checkHereWit certSigmaS1Tbl st_1926 3 [T,T,F,F,T,T] h645 = true := checkHereWit_deadDesub_of (st' := h645_st) rfl d646_ok
private def h658 : HereWit := (DF 2)
private theorem h658_ok : checkHereWit certSigmaS1Tbl st_1926 3 [F,T,T,F,F,T,T] h658 = true := rfl
private def t659 : ShortTree := PF
private theorem t659_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,F,T,T,F,F,T,T] t659 = true := rfl
private def h661_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,T,T,F,F,T,T,F]] [F] [])] 7)
private def d662_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d662_tl_ok : checkDesubChildren certSigmaS1Tbl h661_st A0 0 T 10 d662_tl = true := rfl
private def d663 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d663_ok : checkDesubTree certSigmaS1Tbl h661_st (A0.setS 0 9) d663 = true := rfl
private def d662_l9 : List DesubTree := d663 :: d662_tl
private theorem d662_l9_ok : checkDesubChildren certSigmaS1Tbl h661_st A0 0 T 9 d662_l9 = true := checkDesubChildren_cons_of d663_ok d662_tl_ok
private def d664 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d664_ok : checkDesubTree certSigmaS1Tbl h661_st (A0.setS 0 8) d664 = true := rfl
private def d662_l8 : List DesubTree := d664 :: d662_l9
private theorem d662_l8_ok : checkDesubChildren certSigmaS1Tbl h661_st A0 0 T 8 d662_l8 = true := checkDesubChildren_cons_of d664_ok d662_l9_ok
private def d665 : DesubTree := (DL 0)
private theorem d665_ok : checkDesubTree certSigmaS1Tbl h661_st (A0.setS 0 7) d665 = true := rfl
private def d662_l7 : List DesubTree := d665 :: d662_l8
private theorem d662_l7_ok : checkDesubChildren certSigmaS1Tbl h661_st A0 0 T 7 d662_l7 = true := checkDesubChildren_cons_of d665_ok d662_l8_ok
private def d666 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d666_ok : checkDesubTree certSigmaS1Tbl h661_st (A0.setS 0 6) d666 = true := rfl
private def d662_l6 : List DesubTree := d666 :: d662_l7
private theorem d662_l6_ok : checkDesubChildren certSigmaS1Tbl h661_st A0 0 T 6 d662_l6 = true := checkDesubChildren_cons_of d666_ok d662_l7_ok
private def d667 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d667_ok : checkDesubTree certSigmaS1Tbl h661_st (A0.setS 0 5) d667 = true := rfl
private def d662_l5 : List DesubTree := d667 :: d662_l6
private theorem d662_l5_ok : checkDesubChildren certSigmaS1Tbl h661_st A0 0 T 5 d662_l5 = true := checkDesubChildren_cons_of d667_ok d662_l6_ok
private def d668 : DesubTree := (DL 0)
private theorem d668_ok : checkDesubTree certSigmaS1Tbl h661_st (A0.setS 0 4) d668 = true := rfl
private def d662_l4 : List DesubTree := d668 :: d662_l5
private theorem d662_l4_ok : checkDesubChildren certSigmaS1Tbl h661_st A0 0 T 4 d662_l4 = true := checkDesubChildren_cons_of d668_ok d662_l5_ok
private def d669 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d669_ok : checkDesubTree certSigmaS1Tbl h661_st (A0.setS 0 3) d669 = true := rfl
private def d662_l3 : List DesubTree := d669 :: d662_l4
private theorem d662_l3_ok : checkDesubChildren certSigmaS1Tbl h661_st A0 0 T 3 d662_l3 = true := checkDesubChildren_cons_of d669_ok d662_l4_ok
private def d670 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d670_ok : checkDesubTree certSigmaS1Tbl h661_st (A0.setS 0 2) d670 = true := rfl
private def d662_l2 : List DesubTree := d670 :: d662_l3
private theorem d662_l2_ok : checkDesubChildren certSigmaS1Tbl h661_st A0 0 T 2 d662_l2 = true := checkDesubChildren_cons_of d670_ok d662_l3_ok
private def d671 : DesubTree := (DL 0)
private theorem d671_ok : checkDesubTree certSigmaS1Tbl h661_st (A0.setS 0 1) d671 = true := rfl
private def d662_l1 : List DesubTree := d671 :: d662_l2
private theorem d662_l1_ok : checkDesubChildren certSigmaS1Tbl h661_st A0 0 T 1 d662_l1 = true := checkDesubChildren_cons_of d671_ok d662_l2_ok
private def d672 : DesubTree := (DL 0)
private theorem d672_ok : checkDesubTree certSigmaS1Tbl h661_st (A0.setS 0 0) d672 = true := rfl
private def d662_l0 : List DesubTree := d672 :: d662_l1
private theorem d662_l0_ok : checkDesubChildren certSigmaS1Tbl h661_st A0 0 T 0 d662_l0 = true := checkDesubChildren_cons_of d672_ok d662_l1_ok
private def d662 : DesubTree := BS 0 d662_l0
private theorem d662_ok : checkDesubTree certSigmaS1Tbl h661_st A0 d662 = true := checkDesubTree_branchS_of rfl d662_l0_ok
private def h661 : HereWit := HD d662
private theorem h661_ok : checkHereWit certSigmaS1Tbl st_1926 3 [T,F,T,T,F,F,T,T] h661 = true := checkHereWit_deadDesub_of (st' := h661_st) rfl d662_ok
private def h674_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,T,T,F,F,T,T,F]] [F] [])] 7)
private def d675_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d675_tl_ok : checkDesubChildren certSigmaS1Tbl h674_st A0 0 T 10 d675_tl = true := rfl
private def d676 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d676_ok : checkDesubTree certSigmaS1Tbl h674_st (A0.setS 0 9) d676 = true := rfl
private def d675_l9 : List DesubTree := d676 :: d675_tl
private theorem d675_l9_ok : checkDesubChildren certSigmaS1Tbl h674_st A0 0 T 9 d675_l9 = true := checkDesubChildren_cons_of d676_ok d675_tl_ok
private def d677 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d677_ok : checkDesubTree certSigmaS1Tbl h674_st (A0.setS 0 8) d677 = true := rfl
private def d675_l8 : List DesubTree := d677 :: d675_l9
private theorem d675_l8_ok : checkDesubChildren certSigmaS1Tbl h674_st A0 0 T 8 d675_l8 = true := checkDesubChildren_cons_of d677_ok d675_l9_ok
private def d678 : DesubTree := (DL 0)
private theorem d678_ok : checkDesubTree certSigmaS1Tbl h674_st (A0.setS 0 7) d678 = true := rfl
private def d675_l7 : List DesubTree := d678 :: d675_l8
private theorem d675_l7_ok : checkDesubChildren certSigmaS1Tbl h674_st A0 0 T 7 d675_l7 = true := checkDesubChildren_cons_of d678_ok d675_l8_ok
private def d679 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d679_ok : checkDesubTree certSigmaS1Tbl h674_st (A0.setS 0 6) d679 = true := rfl
private def d675_l6 : List DesubTree := d679 :: d675_l7
private theorem d675_l6_ok : checkDesubChildren certSigmaS1Tbl h674_st A0 0 T 6 d675_l6 = true := checkDesubChildren_cons_of d679_ok d675_l7_ok
private def d680 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d680_ok : checkDesubTree certSigmaS1Tbl h674_st (A0.setS 0 5) d680 = true := rfl
private def d675_l5 : List DesubTree := d680 :: d675_l6
private theorem d675_l5_ok : checkDesubChildren certSigmaS1Tbl h674_st A0 0 T 5 d675_l5 = true := checkDesubChildren_cons_of d680_ok d675_l6_ok
private def d681 : DesubTree := (DL 0)
private theorem d681_ok : checkDesubTree certSigmaS1Tbl h674_st (A0.setS 0 4) d681 = true := rfl
private def d675_l4 : List DesubTree := d681 :: d675_l5
private theorem d675_l4_ok : checkDesubChildren certSigmaS1Tbl h674_st A0 0 T 4 d675_l4 = true := checkDesubChildren_cons_of d681_ok d675_l5_ok
private def d682 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d682_ok : checkDesubTree certSigmaS1Tbl h674_st (A0.setS 0 3) d682 = true := rfl
private def d675_l3 : List DesubTree := d682 :: d675_l4
private theorem d675_l3_ok : checkDesubChildren certSigmaS1Tbl h674_st A0 0 T 3 d675_l3 = true := checkDesubChildren_cons_of d682_ok d675_l4_ok
private def d683 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d683_ok : checkDesubTree certSigmaS1Tbl h674_st (A0.setS 0 2) d683 = true := rfl
private def d675_l2 : List DesubTree := d683 :: d675_l3
private theorem d675_l2_ok : checkDesubChildren certSigmaS1Tbl h674_st A0 0 T 2 d675_l2 = true := checkDesubChildren_cons_of d683_ok d675_l3_ok
private def d684 : DesubTree := (DL 0)
private theorem d684_ok : checkDesubTree certSigmaS1Tbl h674_st (A0.setS 0 1) d684 = true := rfl
private def d675_l1 : List DesubTree := d684 :: d675_l2
private theorem d675_l1_ok : checkDesubChildren certSigmaS1Tbl h674_st A0 0 T 1 d675_l1 = true := checkDesubChildren_cons_of d684_ok d675_l2_ok
private def d685 : DesubTree := (DL 0)
private theorem d685_ok : checkDesubTree certSigmaS1Tbl h674_st (A0.setS 0 0) d685 = true := rfl
private def d675_l0 : List DesubTree := d685 :: d675_l1
private theorem d675_l0_ok : checkDesubChildren certSigmaS1Tbl h674_st A0 0 T 0 d675_l0 = true := checkDesubChildren_cons_of d685_ok d675_l1_ok
private def d675 : DesubTree := BS 0 d675_l0
private theorem d675_ok : checkDesubTree certSigmaS1Tbl h674_st A0 d675 = true := checkDesubTree_branchS_of rfl d675_l0_ok
private def h674 : HereWit := HD d675
private theorem h674_ok : checkHereWit certSigmaS1Tbl st_1926 3 [F,T,F,T,T,F,F,T,T] h674 = true := checkHereWit_deadDesub_of (st' := h674_st) rfl d675_ok
private def h687 : HereWit := (DF 2)
private theorem h687_ok : checkHereWit certSigmaS1Tbl st_1926 3 [F,F,T,F,T,T,F,F,T,T] h687 = true := rfl
private def t688 : ShortTree := PF
private theorem t688_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,F,F,T,F,T,T,F,F,T,T] t688 = true := rfl
private def h690_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,F,T,F,T,T,F,F,T,T,F]] [F] [])] 7)
private def d691_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d691_tl_ok : checkDesubChildren certSigmaS1Tbl h690_st A0 0 T 10 d691_tl = true := rfl
private def d692 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d692_ok : checkDesubTree certSigmaS1Tbl h690_st (A0.setS 0 9) d692 = true := rfl
private def d691_l9 : List DesubTree := d692 :: d691_tl
private theorem d691_l9_ok : checkDesubChildren certSigmaS1Tbl h690_st A0 0 T 9 d691_l9 = true := checkDesubChildren_cons_of d692_ok d691_tl_ok
private def d693 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d693_ok : checkDesubTree certSigmaS1Tbl h690_st (A0.setS 0 8) d693 = true := rfl
private def d691_l8 : List DesubTree := d693 :: d691_l9
private theorem d691_l8_ok : checkDesubChildren certSigmaS1Tbl h690_st A0 0 T 8 d691_l8 = true := checkDesubChildren_cons_of d693_ok d691_l9_ok
private def d694 : DesubTree := (DL 0)
private theorem d694_ok : checkDesubTree certSigmaS1Tbl h690_st (A0.setS 0 7) d694 = true := rfl
private def d691_l7 : List DesubTree := d694 :: d691_l8
private theorem d691_l7_ok : checkDesubChildren certSigmaS1Tbl h690_st A0 0 T 7 d691_l7 = true := checkDesubChildren_cons_of d694_ok d691_l8_ok
private def d695 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d695_ok : checkDesubTree certSigmaS1Tbl h690_st (A0.setS 0 6) d695 = true := rfl
private def d691_l6 : List DesubTree := d695 :: d691_l7
private theorem d691_l6_ok : checkDesubChildren certSigmaS1Tbl h690_st A0 0 T 6 d691_l6 = true := checkDesubChildren_cons_of d695_ok d691_l7_ok
private def d696 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d696_ok : checkDesubTree certSigmaS1Tbl h690_st (A0.setS 0 5) d696 = true := rfl
private def d691_l5 : List DesubTree := d696 :: d691_l6
private theorem d691_l5_ok : checkDesubChildren certSigmaS1Tbl h690_st A0 0 T 5 d691_l5 = true := checkDesubChildren_cons_of d696_ok d691_l6_ok
private def d697 : DesubTree := (DL 0)
private theorem d697_ok : checkDesubTree certSigmaS1Tbl h690_st (A0.setS 0 4) d697 = true := rfl
private def d691_l4 : List DesubTree := d697 :: d691_l5
private theorem d691_l4_ok : checkDesubChildren certSigmaS1Tbl h690_st A0 0 T 4 d691_l4 = true := checkDesubChildren_cons_of d697_ok d691_l5_ok
private def d698 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d698_ok : checkDesubTree certSigmaS1Tbl h690_st (A0.setS 0 3) d698 = true := rfl
private def d691_l3 : List DesubTree := d698 :: d691_l4
private theorem d691_l3_ok : checkDesubChildren certSigmaS1Tbl h690_st A0 0 T 3 d691_l3 = true := checkDesubChildren_cons_of d698_ok d691_l4_ok
private def d699 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d699_ok : checkDesubTree certSigmaS1Tbl h690_st (A0.setS 0 2) d699 = true := rfl
private def d691_l2 : List DesubTree := d699 :: d691_l3
private theorem d691_l2_ok : checkDesubChildren certSigmaS1Tbl h690_st A0 0 T 2 d691_l2 = true := checkDesubChildren_cons_of d699_ok d691_l3_ok
private def d700 : DesubTree := (DL 0)
private theorem d700_ok : checkDesubTree certSigmaS1Tbl h690_st (A0.setS 0 1) d700 = true := rfl
private def d691_l1 : List DesubTree := d700 :: d691_l2
private theorem d691_l1_ok : checkDesubChildren certSigmaS1Tbl h690_st A0 0 T 1 d691_l1 = true := checkDesubChildren_cons_of d700_ok d691_l2_ok
private def d701 : DesubTree := (DL 0)
private theorem d701_ok : checkDesubTree certSigmaS1Tbl h690_st (A0.setS 0 0) d701 = true := rfl
private def d691_l0 : List DesubTree := d701 :: d691_l1
private theorem d691_l0_ok : checkDesubChildren certSigmaS1Tbl h690_st A0 0 T 0 d691_l0 = true := checkDesubChildren_cons_of d701_ok d691_l1_ok
private def d691 : DesubTree := BS 0 d691_l0
private theorem d691_ok : checkDesubTree certSigmaS1Tbl h690_st A0 d691 = true := checkDesubTree_branchS_of rfl d691_l0_ok
private def h690 : HereWit := HD d691
private theorem h690_ok : checkHereWit certSigmaS1Tbl st_1926 3 [T,F,F,T,F,T,T,F,F,T,T] h690 = true := checkHereWit_deadDesub_of (st' := h690_st) rfl d691_ok
private def t702 : ShortTree := (SL (HS (SW 2161 0 1 2 0 [2,0,1,3,5,4,6,7,8])))
private theorem t702_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,T,F,F,T,F,T,T,F,F,T,T] t702 = true := rfl
private def h704_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F,T,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,T,T,F,F,T,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,F,T,T,F,F,T,T,F]] [F] [])] 7)
private def d705_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d705_tl_ok : checkDesubChildren certSigmaS1Tbl h704_st A0 0 T 10 d705_tl = true := rfl
private def d706 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d706_ok : checkDesubTree certSigmaS1Tbl h704_st (A0.setS 0 9) d706 = true := rfl
private def d705_l9 : List DesubTree := d706 :: d705_tl
private theorem d705_l9_ok : checkDesubChildren certSigmaS1Tbl h704_st A0 0 T 9 d705_l9 = true := checkDesubChildren_cons_of d706_ok d705_tl_ok
private def d707 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d707_ok : checkDesubTree certSigmaS1Tbl h704_st (A0.setS 0 8) d707 = true := rfl
private def d705_l8 : List DesubTree := d707 :: d705_l9
private theorem d705_l8_ok : checkDesubChildren certSigmaS1Tbl h704_st A0 0 T 8 d705_l8 = true := checkDesubChildren_cons_of d707_ok d705_l9_ok
private def d708 : DesubTree := (DL 0)
private theorem d708_ok : checkDesubTree certSigmaS1Tbl h704_st (A0.setS 0 7) d708 = true := rfl
private def d705_l7 : List DesubTree := d708 :: d705_l8
private theorem d705_l7_ok : checkDesubChildren certSigmaS1Tbl h704_st A0 0 T 7 d705_l7 = true := checkDesubChildren_cons_of d708_ok d705_l8_ok
private def d709 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d709_ok : checkDesubTree certSigmaS1Tbl h704_st (A0.setS 0 6) d709 = true := rfl
private def d705_l6 : List DesubTree := d709 :: d705_l7
private theorem d705_l6_ok : checkDesubChildren certSigmaS1Tbl h704_st A0 0 T 6 d705_l6 = true := checkDesubChildren_cons_of d709_ok d705_l7_ok
private def d710 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d710_ok : checkDesubTree certSigmaS1Tbl h704_st (A0.setS 0 5) d710 = true := rfl
private def d705_l5 : List DesubTree := d710 :: d705_l6
private theorem d705_l5_ok : checkDesubChildren certSigmaS1Tbl h704_st A0 0 T 5 d705_l5 = true := checkDesubChildren_cons_of d710_ok d705_l6_ok
private def d711 : DesubTree := (DL 0)
private theorem d711_ok : checkDesubTree certSigmaS1Tbl h704_st (A0.setS 0 4) d711 = true := rfl
private def d705_l4 : List DesubTree := d711 :: d705_l5
private theorem d705_l4_ok : checkDesubChildren certSigmaS1Tbl h704_st A0 0 T 4 d705_l4 = true := checkDesubChildren_cons_of d711_ok d705_l5_ok
private def d712 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d712_ok : checkDesubTree certSigmaS1Tbl h704_st (A0.setS 0 3) d712 = true := rfl
private def d705_l3 : List DesubTree := d712 :: d705_l4
private theorem d705_l3_ok : checkDesubChildren certSigmaS1Tbl h704_st A0 0 T 3 d705_l3 = true := checkDesubChildren_cons_of d712_ok d705_l4_ok
private def d713 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d713_ok : checkDesubTree certSigmaS1Tbl h704_st (A0.setS 0 2) d713 = true := rfl
private def d705_l2 : List DesubTree := d713 :: d705_l3
private theorem d705_l2_ok : checkDesubChildren certSigmaS1Tbl h704_st A0 0 T 2 d705_l2 = true := checkDesubChildren_cons_of d713_ok d705_l3_ok
private def d714 : DesubTree := (DL 0)
private theorem d714_ok : checkDesubTree certSigmaS1Tbl h704_st (A0.setS 0 1) d714 = true := rfl
private def d705_l1 : List DesubTree := d714 :: d705_l2
private theorem d705_l1_ok : checkDesubChildren certSigmaS1Tbl h704_st A0 0 T 1 d705_l1 = true := checkDesubChildren_cons_of d714_ok d705_l2_ok
private def d715 : DesubTree := (DL 0)
private theorem d715_ok : checkDesubTree certSigmaS1Tbl h704_st (A0.setS 0 0) d715 = true := rfl
private def d705_l0 : List DesubTree := d715 :: d705_l1
private theorem d705_l0_ok : checkDesubChildren certSigmaS1Tbl h704_st A0 0 T 0 d705_l0 = true := checkDesubChildren_cons_of d715_ok d705_l1_ok
private def d705 : DesubTree := BS 0 d705_l0
private theorem d705_ok : checkDesubTree certSigmaS1Tbl h704_st A0 d705 = true := checkDesubTree_branchS_of rfl d705_l0_ok
private def h704 : HereWit := HD d705
private theorem h704_ok : checkHereWit certSigmaS1Tbl st_1926 3 [T,T,F,F,T,F,T,T,F,F,T,T] h704 = true := checkHereWit_deadDesub_of (st' := h704_st) rfl d705_ok
private def t703 : ShortTree := SL h704
private theorem t703_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,T,F,F,T,F,T,T,F,F,T,T] t703 = true := checkShortTree_leaf_of rfl h704_ok
private def t689 : ShortTree := SN (some h690) t702 t703
private theorem t689_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,F,F,T,F,T,T,F,F,T,T] t689 = true := checkShortTree_node_of h690_ok t702_ok t703_ok
private def t686 : ShortTree := SN (some h687) t688 t689
private theorem t686_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,F,T,F,T,T,F,F,T,T] t686 = true := checkShortTree_node_of h687_ok t688_ok t689_ok
private def t716 : ShortTree := PF
private theorem t716_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,F,T,F,T,T,F,F,T,T] t716 = true := rfl
private def t673 : ShortTree := SN (some h674) t686 t716
private theorem t673_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,T,F,T,T,F,F,T,T] t673 = true := checkShortTree_node_of h674_ok t686_ok t716_ok
private def t717 : ShortTree := PF
private theorem t717_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,T,F,T,T,F,F,T,T] t717 = true := rfl
private def t660 : ShortTree := SN (some h661) t673 t717
private theorem t660_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,F,T,T,F,F,T,T] t660 = true := checkShortTree_node_of h661_ok t673_ok t717_ok
private def t657 : ShortTree := SN (some h658) t659 t660
private theorem t657_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,T,T,F,F,T,T] t657 = true := checkShortTree_node_of h658_ok t659_ok t660_ok
private def t718 : ShortTree := PF
private theorem t718_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,T,T,F,F,T,T] t718 = true := rfl
private def t644 : ShortTree := SN (some h645) t657 t718
private theorem t644_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,T,F,F,T,T] t644 = true := checkShortTree_node_of h645_ok t657_ok t718_ok
private def t593 : ShortTree := SN (some h594) t606 t644
private theorem t593_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,F,F,T,T] t593 = true := checkShortTree_node_of h594_ok t606_ok t644_ok
private def t590 : ShortTree := SN (some h591) t592 t593
private theorem t590_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,F,T,T] t590 = true := checkShortTree_node_of h591_ok t592_ok t593_ok
private def h720_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,F,T,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,T,T,F]] [F] [])] 7)
private def d721_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d721_tl_ok : checkDesubChildren certSigmaS1Tbl h720_st A0 0 T 10 d721_tl = true := rfl
private def d722 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d722_ok : checkDesubTree certSigmaS1Tbl h720_st (A0.setS 0 9) d722 = true := rfl
private def d721_l9 : List DesubTree := d722 :: d721_tl
private theorem d721_l9_ok : checkDesubChildren certSigmaS1Tbl h720_st A0 0 T 9 d721_l9 = true := checkDesubChildren_cons_of d722_ok d721_tl_ok
private def d723 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d723_ok : checkDesubTree certSigmaS1Tbl h720_st (A0.setS 0 8) d723 = true := rfl
private def d721_l8 : List DesubTree := d723 :: d721_l9
private theorem d721_l8_ok : checkDesubChildren certSigmaS1Tbl h720_st A0 0 T 8 d721_l8 = true := checkDesubChildren_cons_of d723_ok d721_l9_ok
private def d724 : DesubTree := (DL 0)
private theorem d724_ok : checkDesubTree certSigmaS1Tbl h720_st (A0.setS 0 7) d724 = true := rfl
private def d721_l7 : List DesubTree := d724 :: d721_l8
private theorem d721_l7_ok : checkDesubChildren certSigmaS1Tbl h720_st A0 0 T 7 d721_l7 = true := checkDesubChildren_cons_of d724_ok d721_l8_ok
private def d725 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d725_ok : checkDesubTree certSigmaS1Tbl h720_st (A0.setS 0 6) d725 = true := rfl
private def d721_l6 : List DesubTree := d725 :: d721_l7
private theorem d721_l6_ok : checkDesubChildren certSigmaS1Tbl h720_st A0 0 T 6 d721_l6 = true := checkDesubChildren_cons_of d725_ok d721_l7_ok
private def d726 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d726_ok : checkDesubTree certSigmaS1Tbl h720_st (A0.setS 0 5) d726 = true := rfl
private def d721_l5 : List DesubTree := d726 :: d721_l6
private theorem d721_l5_ok : checkDesubChildren certSigmaS1Tbl h720_st A0 0 T 5 d721_l5 = true := checkDesubChildren_cons_of d726_ok d721_l6_ok
private def d727 : DesubTree := (DL 0)
private theorem d727_ok : checkDesubTree certSigmaS1Tbl h720_st (A0.setS 0 4) d727 = true := rfl
private def d721_l4 : List DesubTree := d727 :: d721_l5
private theorem d721_l4_ok : checkDesubChildren certSigmaS1Tbl h720_st A0 0 T 4 d721_l4 = true := checkDesubChildren_cons_of d727_ok d721_l5_ok
private def d728 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d728_ok : checkDesubTree certSigmaS1Tbl h720_st (A0.setS 0 3) d728 = true := rfl
private def d721_l3 : List DesubTree := d728 :: d721_l4
private theorem d721_l3_ok : checkDesubChildren certSigmaS1Tbl h720_st A0 0 T 3 d721_l3 = true := checkDesubChildren_cons_of d728_ok d721_l4_ok
private def d729 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d729_ok : checkDesubTree certSigmaS1Tbl h720_st (A0.setS 0 2) d729 = true := rfl
private def d721_l2 : List DesubTree := d729 :: d721_l3
private theorem d721_l2_ok : checkDesubChildren certSigmaS1Tbl h720_st A0 0 T 2 d721_l2 = true := checkDesubChildren_cons_of d729_ok d721_l3_ok
private def d730 : DesubTree := (DL 0)
private theorem d730_ok : checkDesubTree certSigmaS1Tbl h720_st (A0.setS 0 1) d730 = true := rfl
private def d721_l1 : List DesubTree := d730 :: d721_l2
private theorem d721_l1_ok : checkDesubChildren certSigmaS1Tbl h720_st A0 0 T 1 d721_l1 = true := checkDesubChildren_cons_of d730_ok d721_l2_ok
private def d731 : DesubTree := (DL 0)
private theorem d731_ok : checkDesubTree certSigmaS1Tbl h720_st (A0.setS 0 0) d731 = true := rfl
private def d721_l0 : List DesubTree := d731 :: d721_l1
private theorem d721_l0_ok : checkDesubChildren certSigmaS1Tbl h720_st A0 0 T 0 d721_l0 = true := checkDesubChildren_cons_of d731_ok d721_l1_ok
private def d721 : DesubTree := BS 0 d721_l0
private theorem d721_ok : checkDesubTree certSigmaS1Tbl h720_st A0 d721 = true := checkDesubTree_branchS_of rfl d721_l0_ok
private def h720 : HereWit := HD d721
private theorem h720_ok : checkHereWit certSigmaS1Tbl st_1926 3 [T,F,T,T] h720 = true := checkHereWit_deadDesub_of (st' := h720_st) rfl d721_ok
private def h733 : HereWit := (HS (SW 2162 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h733_ok : checkHereWit certSigmaS1Tbl st_1926 3 [F,T,F,T,T] h733 = true := rfl
private def h735 : HereWit := (DF 2)
private theorem h735_ok : checkHereWit certSigmaS1Tbl st_1926 3 [F,F,T,F,T,T] h735 = true := rfl
private def t736 : ShortTree := PF
private theorem t736_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,F,F,T,F,T,T] t736 = true := rfl
private def h738_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,F,F,T,F,T,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,F,T,F,T,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,F,T,F,T,T,F]] [F] [])] 7)
private def d739_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d739_tl_ok : checkDesubChildren certSigmaS1Tbl h738_st A0 0 T 10 d739_tl = true := rfl
private def d740 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d740_ok : checkDesubTree certSigmaS1Tbl h738_st (A0.setS 0 9) d740 = true := rfl
private def d739_l9 : List DesubTree := d740 :: d739_tl
private theorem d739_l9_ok : checkDesubChildren certSigmaS1Tbl h738_st A0 0 T 9 d739_l9 = true := checkDesubChildren_cons_of d740_ok d739_tl_ok
private def d741 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d741_ok : checkDesubTree certSigmaS1Tbl h738_st (A0.setS 0 8) d741 = true := rfl
private def d739_l8 : List DesubTree := d741 :: d739_l9
private theorem d739_l8_ok : checkDesubChildren certSigmaS1Tbl h738_st A0 0 T 8 d739_l8 = true := checkDesubChildren_cons_of d741_ok d739_l9_ok
private def d742 : DesubTree := (DL 0)
private theorem d742_ok : checkDesubTree certSigmaS1Tbl h738_st (A0.setS 0 7) d742 = true := rfl
private def d739_l7 : List DesubTree := d742 :: d739_l8
private theorem d739_l7_ok : checkDesubChildren certSigmaS1Tbl h738_st A0 0 T 7 d739_l7 = true := checkDesubChildren_cons_of d742_ok d739_l8_ok
private def d743 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d743_ok : checkDesubTree certSigmaS1Tbl h738_st (A0.setS 0 6) d743 = true := rfl
private def d739_l6 : List DesubTree := d743 :: d739_l7
private theorem d739_l6_ok : checkDesubChildren certSigmaS1Tbl h738_st A0 0 T 6 d739_l6 = true := checkDesubChildren_cons_of d743_ok d739_l7_ok
private def d744 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d744_ok : checkDesubTree certSigmaS1Tbl h738_st (A0.setS 0 5) d744 = true := rfl
private def d739_l5 : List DesubTree := d744 :: d739_l6
private theorem d739_l5_ok : checkDesubChildren certSigmaS1Tbl h738_st A0 0 T 5 d739_l5 = true := checkDesubChildren_cons_of d744_ok d739_l6_ok
private def d745 : DesubTree := (DL 0)
private theorem d745_ok : checkDesubTree certSigmaS1Tbl h738_st (A0.setS 0 4) d745 = true := rfl
private def d739_l4 : List DesubTree := d745 :: d739_l5
private theorem d739_l4_ok : checkDesubChildren certSigmaS1Tbl h738_st A0 0 T 4 d739_l4 = true := checkDesubChildren_cons_of d745_ok d739_l5_ok
private def d746 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d746_ok : checkDesubTree certSigmaS1Tbl h738_st (A0.setS 0 3) d746 = true := rfl
private def d739_l3 : List DesubTree := d746 :: d739_l4
private theorem d739_l3_ok : checkDesubChildren certSigmaS1Tbl h738_st A0 0 T 3 d739_l3 = true := checkDesubChildren_cons_of d746_ok d739_l4_ok
private def d747 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d747_ok : checkDesubTree certSigmaS1Tbl h738_st (A0.setS 0 2) d747 = true := rfl
private def d739_l2 : List DesubTree := d747 :: d739_l3
private theorem d739_l2_ok : checkDesubChildren certSigmaS1Tbl h738_st A0 0 T 2 d739_l2 = true := checkDesubChildren_cons_of d747_ok d739_l3_ok
private def d748 : DesubTree := (DL 0)
private theorem d748_ok : checkDesubTree certSigmaS1Tbl h738_st (A0.setS 0 1) d748 = true := rfl
private def d739_l1 : List DesubTree := d748 :: d739_l2
private theorem d739_l1_ok : checkDesubChildren certSigmaS1Tbl h738_st A0 0 T 1 d739_l1 = true := checkDesubChildren_cons_of d748_ok d739_l2_ok
private def d749 : DesubTree := (DL 0)
private theorem d749_ok : checkDesubTree certSigmaS1Tbl h738_st (A0.setS 0 0) d749 = true := rfl
private def d739_l0 : List DesubTree := d749 :: d739_l1
private theorem d739_l0_ok : checkDesubChildren certSigmaS1Tbl h738_st A0 0 T 0 d739_l0 = true := checkDesubChildren_cons_of d749_ok d739_l1_ok
private def d739 : DesubTree := BS 0 d739_l0
private theorem d739_ok : checkDesubTree certSigmaS1Tbl h738_st A0 d739 = true := checkDesubTree_branchS_of rfl d739_l0_ok
private def h738 : HereWit := HD d739
private theorem h738_ok : checkHereWit certSigmaS1Tbl st_1926 3 [T,F,F,T,F,T,T] h738 = true := checkHereWit_deadDesub_of (st' := h738_st) rfl d739_ok
private def h751_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F,T,F,F,T,F,T,T,F]] [F] [])] 7)
private def d752_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d752_tl_ok : checkDesubChildren certSigmaS1Tbl h751_st A0 0 T 10 d752_tl = true := rfl
private def d753 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d753_ok : checkDesubTree certSigmaS1Tbl h751_st (A0.setS 0 9) d753 = true := rfl
private def d752_l9 : List DesubTree := d753 :: d752_tl
private theorem d752_l9_ok : checkDesubChildren certSigmaS1Tbl h751_st A0 0 T 9 d752_l9 = true := checkDesubChildren_cons_of d753_ok d752_tl_ok
private def d754 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d754_ok : checkDesubTree certSigmaS1Tbl h751_st (A0.setS 0 8) d754 = true := rfl
private def d752_l8 : List DesubTree := d754 :: d752_l9
private theorem d752_l8_ok : checkDesubChildren certSigmaS1Tbl h751_st A0 0 T 8 d752_l8 = true := checkDesubChildren_cons_of d754_ok d752_l9_ok
private def d755 : DesubTree := (DL 0)
private theorem d755_ok : checkDesubTree certSigmaS1Tbl h751_st (A0.setS 0 7) d755 = true := rfl
private def d752_l7 : List DesubTree := d755 :: d752_l8
private theorem d752_l7_ok : checkDesubChildren certSigmaS1Tbl h751_st A0 0 T 7 d752_l7 = true := checkDesubChildren_cons_of d755_ok d752_l8_ok
private def d756 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d756_ok : checkDesubTree certSigmaS1Tbl h751_st (A0.setS 0 6) d756 = true := rfl
private def d752_l6 : List DesubTree := d756 :: d752_l7
private theorem d752_l6_ok : checkDesubChildren certSigmaS1Tbl h751_st A0 0 T 6 d752_l6 = true := checkDesubChildren_cons_of d756_ok d752_l7_ok
private def d757 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d757_ok : checkDesubTree certSigmaS1Tbl h751_st (A0.setS 0 5) d757 = true := rfl
private def d752_l5 : List DesubTree := d757 :: d752_l6
private theorem d752_l5_ok : checkDesubChildren certSigmaS1Tbl h751_st A0 0 T 5 d752_l5 = true := checkDesubChildren_cons_of d757_ok d752_l6_ok
private def d758 : DesubTree := (DL 0)
private theorem d758_ok : checkDesubTree certSigmaS1Tbl h751_st (A0.setS 0 4) d758 = true := rfl
private def d752_l4 : List DesubTree := d758 :: d752_l5
private theorem d752_l4_ok : checkDesubChildren certSigmaS1Tbl h751_st A0 0 T 4 d752_l4 = true := checkDesubChildren_cons_of d758_ok d752_l5_ok
private def d759 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d759_ok : checkDesubTree certSigmaS1Tbl h751_st (A0.setS 0 3) d759 = true := rfl
private def d752_l3 : List DesubTree := d759 :: d752_l4
private theorem d752_l3_ok : checkDesubChildren certSigmaS1Tbl h751_st A0 0 T 3 d752_l3 = true := checkDesubChildren_cons_of d759_ok d752_l4_ok
private def d760 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d760_ok : checkDesubTree certSigmaS1Tbl h751_st (A0.setS 0 2) d760 = true := rfl
private def d752_l2 : List DesubTree := d760 :: d752_l3
private theorem d752_l2_ok : checkDesubChildren certSigmaS1Tbl h751_st A0 0 T 2 d752_l2 = true := checkDesubChildren_cons_of d760_ok d752_l3_ok
private def d761 : DesubTree := (DL 0)
private theorem d761_ok : checkDesubTree certSigmaS1Tbl h751_st (A0.setS 0 1) d761 = true := rfl
private def d752_l1 : List DesubTree := d761 :: d752_l2
private theorem d752_l1_ok : checkDesubChildren certSigmaS1Tbl h751_st A0 0 T 1 d752_l1 = true := checkDesubChildren_cons_of d761_ok d752_l2_ok
private def d762 : DesubTree := (DL 0)
private theorem d762_ok : checkDesubTree certSigmaS1Tbl h751_st (A0.setS 0 0) d762 = true := rfl
private def d752_l0 : List DesubTree := d762 :: d752_l1
private theorem d752_l0_ok : checkDesubChildren certSigmaS1Tbl h751_st A0 0 T 0 d752_l0 = true := checkDesubChildren_cons_of d762_ok d752_l1_ok
private def d752 : DesubTree := BS 0 d752_l0
private theorem d752_ok : checkDesubTree certSigmaS1Tbl h751_st A0 d752 = true := checkDesubTree_branchS_of rfl d752_l0_ok
private def h751 : HereWit := HD d752
private theorem h751_ok : checkHereWit certSigmaS1Tbl st_1926 3 [F,T,F,F,T,F,T,T] h751 = true := checkHereWit_deadDesub_of (st' := h751_st) rfl d752_ok
private def h764 : HereWit := (DF 2)
private theorem h764_ok : checkHereWit certSigmaS1Tbl st_1926 3 [F,F,T,F,F,T,F,T,T] h764 = true := rfl
private def t765 : ShortTree := PF
private theorem t765_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,F,F,T,F,F,T,F,T,T] t765 = true := rfl
private def h767 : HereWit := (DF 2)
private theorem h767_ok : checkHereWit certSigmaS1Tbl st_1926 3 [T,F,F,T,F,F,T,F,T,T] h767 = true := rfl
private def t768 : ShortTree := PF
private theorem t768_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,T,F,F,T,F,F,T,F,T,T] t768 = true := rfl
private def h770_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] [])] 7)
private def d771_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d771_tl_ok : checkDesubChildren certSigmaS1Tbl h770_st A0 0 T 10 d771_tl = true := rfl
private def d772 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d772_ok : checkDesubTree certSigmaS1Tbl h770_st (A0.setS 0 9) d772 = true := rfl
private def d771_l9 : List DesubTree := d772 :: d771_tl
private theorem d771_l9_ok : checkDesubChildren certSigmaS1Tbl h770_st A0 0 T 9 d771_l9 = true := checkDesubChildren_cons_of d772_ok d771_tl_ok
private def d773 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d773_ok : checkDesubTree certSigmaS1Tbl h770_st (A0.setS 0 8) d773 = true := rfl
private def d771_l8 : List DesubTree := d773 :: d771_l9
private theorem d771_l8_ok : checkDesubChildren certSigmaS1Tbl h770_st A0 0 T 8 d771_l8 = true := checkDesubChildren_cons_of d773_ok d771_l9_ok
private def d774 : DesubTree := (DL 0)
private theorem d774_ok : checkDesubTree certSigmaS1Tbl h770_st (A0.setS 0 7) d774 = true := rfl
private def d771_l7 : List DesubTree := d774 :: d771_l8
private theorem d771_l7_ok : checkDesubChildren certSigmaS1Tbl h770_st A0 0 T 7 d771_l7 = true := checkDesubChildren_cons_of d774_ok d771_l8_ok
private def d775 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d775_ok : checkDesubTree certSigmaS1Tbl h770_st (A0.setS 0 6) d775 = true := rfl
private def d771_l6 : List DesubTree := d775 :: d771_l7
private theorem d771_l6_ok : checkDesubChildren certSigmaS1Tbl h770_st A0 0 T 6 d771_l6 = true := checkDesubChildren_cons_of d775_ok d771_l7_ok
private def d776 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d776_ok : checkDesubTree certSigmaS1Tbl h770_st (A0.setS 0 5) d776 = true := rfl
private def d771_l5 : List DesubTree := d776 :: d771_l6
private theorem d771_l5_ok : checkDesubChildren certSigmaS1Tbl h770_st A0 0 T 5 d771_l5 = true := checkDesubChildren_cons_of d776_ok d771_l6_ok
private def d777 : DesubTree := (DL 0)
private theorem d777_ok : checkDesubTree certSigmaS1Tbl h770_st (A0.setS 0 4) d777 = true := rfl
private def d771_l4 : List DesubTree := d777 :: d771_l5
private theorem d771_l4_ok : checkDesubChildren certSigmaS1Tbl h770_st A0 0 T 4 d771_l4 = true := checkDesubChildren_cons_of d777_ok d771_l5_ok
private def d778 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d778_ok : checkDesubTree certSigmaS1Tbl h770_st (A0.setS 0 3) d778 = true := rfl
private def d771_l3 : List DesubTree := d778 :: d771_l4
private theorem d771_l3_ok : checkDesubChildren certSigmaS1Tbl h770_st A0 0 T 3 d771_l3 = true := checkDesubChildren_cons_of d778_ok d771_l4_ok
private def d779 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d779_ok : checkDesubTree certSigmaS1Tbl h770_st (A0.setS 0 2) d779 = true := rfl
private def d771_l2 : List DesubTree := d779 :: d771_l3
private theorem d771_l2_ok : checkDesubChildren certSigmaS1Tbl h770_st A0 0 T 2 d771_l2 = true := checkDesubChildren_cons_of d779_ok d771_l3_ok
private def d780 : DesubTree := (DL 0)
private theorem d780_ok : checkDesubTree certSigmaS1Tbl h770_st (A0.setS 0 1) d780 = true := rfl
private def d771_l1 : List DesubTree := d780 :: d771_l2
private theorem d771_l1_ok : checkDesubChildren certSigmaS1Tbl h770_st A0 0 T 1 d771_l1 = true := checkDesubChildren_cons_of d780_ok d771_l2_ok
private def d781 : DesubTree := (DL 0)
private theorem d781_ok : checkDesubTree certSigmaS1Tbl h770_st (A0.setS 0 0) d781 = true := rfl
private def d771_l0 : List DesubTree := d781 :: d771_l1
private theorem d771_l0_ok : checkDesubChildren certSigmaS1Tbl h770_st A0 0 T 0 d771_l0 = true := checkDesubChildren_cons_of d781_ok d771_l1_ok
private def d771 : DesubTree := BS 0 d771_l0
private theorem d771_ok : checkDesubTree certSigmaS1Tbl h770_st A0 d771 = true := checkDesubTree_branchS_of rfl d771_l0_ok
private def h770 : HereWit := HD d771
private theorem h770_ok : checkHereWit certSigmaS1Tbl st_1926 3 [T,T,F,F,T,F,F,T,F,T,T] h770 = true := checkHereWit_deadDesub_of (st' := h770_st) rfl d771_ok
private def t782 : ShortTree := (SL (HS (SW 2163 0 1 2 0 [2,0,1,3,5,4,6,7,8])))
private theorem t782_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,T,T,F,F,T,F,F,T,F,T,T] t782 = true := rfl
private def t783 : ShortTree := PF
private theorem t783_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,T,T,F,F,T,F,F,T,F,T,T] t783 = true := rfl
private def t769 : ShortTree := SN (some h770) t782 t783
private theorem t769_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,T,F,F,T,F,F,T,F,T,T] t769 = true := checkShortTree_node_of h770_ok t782_ok t783_ok
private def t766 : ShortTree := SN (some h767) t768 t769
private theorem t766_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,F,F,T,F,F,T,F,T,T] t766 = true := checkShortTree_node_of h767_ok t768_ok t769_ok
private def t763 : ShortTree := SN (some h764) t765 t766
private theorem t763_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,F,T,F,F,T,F,T,T] t763 = true := checkShortTree_node_of h764_ok t765_ok t766_ok
private def t784 : ShortTree := PF
private theorem t784_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,F,T,F,F,T,F,T,T] t784 = true := rfl
private def t750 : ShortTree := SN (some h751) t763 t784
private theorem t750_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,T,F,F,T,F,T,T] t750 = true := checkShortTree_node_of h751_ok t763_ok t784_ok
private def h786_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,T,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,T,F,F,T,F,T,T,F]] [F] [])] 7)
private def d787_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d787_tl_ok : checkDesubChildren certSigmaS1Tbl h786_st A0 0 T 10 d787_tl = true := rfl
private def d788 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d788_ok : checkDesubTree certSigmaS1Tbl h786_st (A0.setS 0 9) d788 = true := rfl
private def d787_l9 : List DesubTree := d788 :: d787_tl
private theorem d787_l9_ok : checkDesubChildren certSigmaS1Tbl h786_st A0 0 T 9 d787_l9 = true := checkDesubChildren_cons_of d788_ok d787_tl_ok
private def d789 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d789_ok : checkDesubTree certSigmaS1Tbl h786_st (A0.setS 0 8) d789 = true := rfl
private def d787_l8 : List DesubTree := d789 :: d787_l9
private theorem d787_l8_ok : checkDesubChildren certSigmaS1Tbl h786_st A0 0 T 8 d787_l8 = true := checkDesubChildren_cons_of d789_ok d787_l9_ok
private def d790 : DesubTree := (DL 0)
private theorem d790_ok : checkDesubTree certSigmaS1Tbl h786_st (A0.setS 0 7) d790 = true := rfl
private def d787_l7 : List DesubTree := d790 :: d787_l8
private theorem d787_l7_ok : checkDesubChildren certSigmaS1Tbl h786_st A0 0 T 7 d787_l7 = true := checkDesubChildren_cons_of d790_ok d787_l8_ok
private def d791 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d791_ok : checkDesubTree certSigmaS1Tbl h786_st (A0.setS 0 6) d791 = true := rfl
private def d787_l6 : List DesubTree := d791 :: d787_l7
private theorem d787_l6_ok : checkDesubChildren certSigmaS1Tbl h786_st A0 0 T 6 d787_l6 = true := checkDesubChildren_cons_of d791_ok d787_l7_ok
private def d792 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d792_ok : checkDesubTree certSigmaS1Tbl h786_st (A0.setS 0 5) d792 = true := rfl
private def d787_l5 : List DesubTree := d792 :: d787_l6
private theorem d787_l5_ok : checkDesubChildren certSigmaS1Tbl h786_st A0 0 T 5 d787_l5 = true := checkDesubChildren_cons_of d792_ok d787_l6_ok
private def d793 : DesubTree := (DL 0)
private theorem d793_ok : checkDesubTree certSigmaS1Tbl h786_st (A0.setS 0 4) d793 = true := rfl
private def d787_l4 : List DesubTree := d793 :: d787_l5
private theorem d787_l4_ok : checkDesubChildren certSigmaS1Tbl h786_st A0 0 T 4 d787_l4 = true := checkDesubChildren_cons_of d793_ok d787_l5_ok
private def d794 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d794_ok : checkDesubTree certSigmaS1Tbl h786_st (A0.setS 0 3) d794 = true := rfl
private def d787_l3 : List DesubTree := d794 :: d787_l4
private theorem d787_l3_ok : checkDesubChildren certSigmaS1Tbl h786_st A0 0 T 3 d787_l3 = true := checkDesubChildren_cons_of d794_ok d787_l4_ok
private def d795 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d795_ok : checkDesubTree certSigmaS1Tbl h786_st (A0.setS 0 2) d795 = true := rfl
private def d787_l2 : List DesubTree := d795 :: d787_l3
private theorem d787_l2_ok : checkDesubChildren certSigmaS1Tbl h786_st A0 0 T 2 d787_l2 = true := checkDesubChildren_cons_of d795_ok d787_l3_ok
private def d796 : DesubTree := (DL 0)
private theorem d796_ok : checkDesubTree certSigmaS1Tbl h786_st (A0.setS 0 1) d796 = true := rfl
private def d787_l1 : List DesubTree := d796 :: d787_l2
private theorem d787_l1_ok : checkDesubChildren certSigmaS1Tbl h786_st A0 0 T 1 d787_l1 = true := checkDesubChildren_cons_of d796_ok d787_l2_ok
private def d797 : DesubTree := (DL 0)
private theorem d797_ok : checkDesubTree certSigmaS1Tbl h786_st (A0.setS 0 0) d797 = true := rfl
private def d787_l0 : List DesubTree := d797 :: d787_l1
private theorem d787_l0_ok : checkDesubChildren certSigmaS1Tbl h786_st A0 0 T 0 d787_l0 = true := checkDesubChildren_cons_of d797_ok d787_l1_ok
private def d787 : DesubTree := BS 0 d787_l0
private theorem d787_ok : checkDesubTree certSigmaS1Tbl h786_st A0 d787 = true := checkDesubTree_branchS_of rfl d787_l0_ok
private def h786 : HereWit := HD d787
private theorem h786_ok : checkHereWit certSigmaS1Tbl st_1926 3 [T,T,F,F,T,F,T,T] h786 = true := checkHereWit_deadDesub_of (st' := h786_st) rfl d787_ok
private def h799 : HereWit := (DF 2)
private theorem h799_ok : checkHereWit certSigmaS1Tbl st_1926 3 [F,T,T,F,F,T,F,T,T] h799 = true := rfl
private def t800 : ShortTree := PF
private theorem t800_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,F,T,T,F,F,T,F,T,T] t800 = true := rfl
private def h802_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T,F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,T,F,T,T,F,F,T,F,T,T,F]] [F] [])] 7)
private def d803_tl : List DesubTree := [(BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]
private theorem d803_tl_ok : checkDesubChildren certSigmaS1Tbl h802_st A0 0 T 10 d803_tl = true := rfl
private def d804 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d804_ok : checkDesubTree certSigmaS1Tbl h802_st (A0.setS 0 9) d804 = true := rfl
private def d803_l9 : List DesubTree := d804 :: d803_tl
private theorem d803_l9_ok : checkDesubChildren certSigmaS1Tbl h802_st A0 0 T 9 d803_l9 = true := checkDesubChildren_cons_of d804_ok d803_tl_ok
private def d805 : DesubTree := (BP 1 [(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d805_ok : checkDesubTree certSigmaS1Tbl h802_st (A0.setS 0 8) d805 = true := rfl
private def d803_l8 : List DesubTree := d805 :: d803_l9
private theorem d803_l8_ok : checkDesubChildren certSigmaS1Tbl h802_st A0 0 T 8 d803_l8 = true := checkDesubChildren_cons_of d805_ok d803_l9_ok
private def d806 : DesubTree := (DL 0)
private theorem d806_ok : checkDesubTree certSigmaS1Tbl h802_st (A0.setS 0 7) d806 = true := rfl
private def d803_l7 : List DesubTree := d806 :: d803_l8
private theorem d803_l7_ok : checkDesubChildren certSigmaS1Tbl h802_st A0 0 T 7 d803_l7 = true := checkDesubChildren_cons_of d806_ok d803_l8_ok
private def d807 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1)])
private theorem d807_ok : checkDesubTree certSigmaS1Tbl h802_st (A0.setS 0 6) d807 = true := rfl
private def d803_l6 : List DesubTree := d807 :: d803_l7
private theorem d803_l6_ok : checkDesubChildren certSigmaS1Tbl h802_st A0 0 T 6 d803_l6 = true := checkDesubChildren_cons_of d807_ok d803_l7_ok
private def d808 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d808_ok : checkDesubTree certSigmaS1Tbl h802_st (A0.setS 0 5) d808 = true := rfl
private def d803_l5 : List DesubTree := d808 :: d803_l6
private theorem d803_l5_ok : checkDesubChildren certSigmaS1Tbl h802_st A0 0 T 5 d803_l5 = true := checkDesubChildren_cons_of d808_ok d803_l6_ok
private def d809 : DesubTree := (DL 0)
private theorem d809_ok : checkDesubTree certSigmaS1Tbl h802_st (A0.setS 0 4) d809 = true := rfl
private def d803_l4 : List DesubTree := d809 :: d803_l5
private theorem d803_l4_ok : checkDesubChildren certSigmaS1Tbl h802_st A0 0 T 4 d803_l4 = true := checkDesubChildren_cons_of d809_ok d803_l5_ok
private def d810 : DesubTree := (BP 1 [(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(BP 0 [(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d810_ok : checkDesubTree certSigmaS1Tbl h802_st (A0.setS 0 3) d810 = true := rfl
private def d803_l3 : List DesubTree := d810 :: d803_l4
private theorem d803_l3_ok : checkDesubChildren certSigmaS1Tbl h802_st A0 0 T 3 d803_l3 = true := checkDesubChildren_cons_of d810_ok d803_l4_ok
private def d811 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1)])
private theorem d811_ok : checkDesubTree certSigmaS1Tbl h802_st (A0.setS 0 2) d811 = true := rfl
private def d803_l2 : List DesubTree := d811 :: d803_l3
private theorem d803_l2_ok : checkDesubChildren certSigmaS1Tbl h802_st A0 0 T 2 d803_l2 = true := checkDesubChildren_cons_of d811_ok d803_l3_ok
private def d812 : DesubTree := (DL 0)
private theorem d812_ok : checkDesubTree certSigmaS1Tbl h802_st (A0.setS 0 1) d812 = true := rfl
private def d803_l1 : List DesubTree := d812 :: d803_l2
private theorem d803_l1_ok : checkDesubChildren certSigmaS1Tbl h802_st A0 0 T 1 d803_l1 = true := checkDesubChildren_cons_of d812_ok d803_l2_ok
private def d813 : DesubTree := (DL 0)
private theorem d813_ok : checkDesubTree certSigmaS1Tbl h802_st (A0.setS 0 0) d813 = true := rfl
private def d803_l0 : List DesubTree := d813 :: d803_l1
private theorem d803_l0_ok : checkDesubChildren certSigmaS1Tbl h802_st A0 0 T 0 d803_l0 = true := checkDesubChildren_cons_of d813_ok d803_l1_ok
private def d803 : DesubTree := BS 0 d803_l0
private theorem d803_ok : checkDesubTree certSigmaS1Tbl h802_st A0 d803 = true := checkDesubTree_branchS_of rfl d803_l0_ok
private def h802 : HereWit := HD d803
private theorem h802_ok : checkHereWit certSigmaS1Tbl st_1926 3 [T,F,T,T,F,F,T,F,T,T] h802 = true := checkHereWit_deadDesub_of (st' := h802_st) rfl d803_ok
private def t814 : ShortTree := (SN (some (HS (SW 2164 0 1 2 0 [2,0,1,3,5,4,6,7,8]))) (SL (DF 2)) PF)
private theorem t814_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,T,F,T,T,F,F,T,F,T,T] t814 = true := rfl
private def t815 : ShortTree := PF
private theorem t815_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,T,F,T,T,F,F,T,F,T,T] t815 = true := rfl
private def t801 : ShortTree := SN (some h802) t814 t815
private theorem t801_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,F,T,T,F,F,T,F,T,T] t801 = true := checkShortTree_node_of h802_ok t814_ok t815_ok
private def t798 : ShortTree := SN (some h799) t800 t801
private theorem t798_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,T,T,F,F,T,F,T,T] t798 = true := checkShortTree_node_of h799_ok t800_ok t801_ok
private def t816 : ShortTree := PF
private theorem t816_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,T,T,F,F,T,F,T,T] t816 = true := rfl
private def t785 : ShortTree := SN (some h786) t798 t816
private theorem t785_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,T,F,F,T,F,T,T] t785 = true := checkShortTree_node_of h786_ok t798_ok t816_ok
private def t737 : ShortTree := SN (some h738) t750 t785
private theorem t737_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,F,F,T,F,T,T] t737 = true := checkShortTree_node_of h738_ok t750_ok t785_ok
private def t734 : ShortTree := SN (some h735) t736 t737
private theorem t734_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,F,T,F,T,T] t734 = true := checkShortTree_node_of h735_ok t736_ok t737_ok
private def t817 : ShortTree := PF
private theorem t817_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,F,T,F,T,T] t817 = true := rfl
private def t732 : ShortTree := SN (some h733) t734 t817
private theorem t732_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,T,F,T,T] t732 = true := checkShortTree_node_of h733_ok t734_ok t817_ok
private def t818 : ShortTree := PF
private theorem t818_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,T,F,T,T] t818 = true := rfl
private def t719 : ShortTree := SN (some h720) t732 t818
private theorem t719_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,F,T,T] t719 = true := checkShortTree_node_of h720_ok t732_ok t818_ok
private def t577 : ShortTree := SN (some h578) t590 t719
private theorem t577_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [F,T,T] t577 = true := checkShortTree_node_of h578_ok t590_ok t719_ok
private def t819 : ShortTree := PF
private theorem t819_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,T,T] t819 = true := rfl
private def t564 : ShortTree := SN (some h565) t577 t819
private theorem t564_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T,T] t564 = true := checkShortTree_node_of h565_ok t577_ok t819_ok
private def t308 : ShortTree := SN (some h309) t310 t564
private theorem t308_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [T] t308 = true := checkShortTree_node_of h309_ok t310_ok t564_ok
private def t0 : ShortTree := SN none t1 t308
private theorem t0_ok : checkShortTree certSigmaS1Tbl st_1926 3 F [] t0 = true := checkShortTree_node_of rfl t1_ok t308_ok
private theorem st_1926_ok : ∃ st mv, certSigmaS1Tbl.get 1926 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1926) (mv := MF 3 F (LS (SW 2148 0 1 2 3 [0,1,2,3,4,5,6,7,8])) t0) rfl (checkSigmaMove_freeze_of rfl rfl t0_ok)

theorem sigmaS1P19_ok :
    ∀ i, 1926 ≤ i → i < 1927 →
      ∃ st mv, certSigmaS1Tbl.get i = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true := by
  intro i hlo hhi
  exact (by omega : 1926 = i) ▸ st_1926_ok

end SigmaS1P19

end XYXAvoid
