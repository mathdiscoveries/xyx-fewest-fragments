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
# Pure-Kernel `W_sigma` Verification Part 27 for `S1` (states 2067..2067)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS1P27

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

private def st_2067 : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,3,1] [[F],[T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,3,2] [[F],[T]] [] [F])] 7)
private def h2 : HereWit := (HS (SW 2712 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h2_ok : checkHereWit certSigmaS1Tbl st_2067 3 [F] h2 = true := rfl
private def h4 : HereWit := (DF 2)
private theorem h4_ok : checkHereWit certSigmaS1Tbl st_2067 3 [F,F] h4 = true := rfl
private def t5 : ShortTree := PF
private theorem t5_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,F,F] t5 = true := rfl
private def h7_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,F,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T]] [] [F])] 7)
private def d8_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d8_tl_ok : checkDesubChildren certSigmaS1Tbl h7_st A0 0 F 7 d8_tl = true := rfl
private def d9 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d9_ok : checkDesubTree certSigmaS1Tbl h7_st (A0.setP 0 6) d9 = true := rfl
private def d8_l6 : List DesubTree := d9 :: d8_tl
private theorem d8_l6_ok : checkDesubChildren certSigmaS1Tbl h7_st A0 0 F 6 d8_l6 = true := checkDesubChildren_cons_of d9_ok d8_tl_ok
private def d10 : DesubTree := (DR 0)
private theorem d10_ok : checkDesubTree certSigmaS1Tbl h7_st (A0.setP 0 5) d10 = true := rfl
private def d8_l5 : List DesubTree := d10 :: d8_l6
private theorem d8_l5_ok : checkDesubChildren certSigmaS1Tbl h7_st A0 0 F 5 d8_l5 = true := checkDesubChildren_cons_of d10_ok d8_l6_ok
private def d11 : DesubTree := (DR 0)
private theorem d11_ok : checkDesubTree certSigmaS1Tbl h7_st (A0.setP 0 4) d11 = true := rfl
private def d8_l4 : List DesubTree := d11 :: d8_l5
private theorem d8_l4_ok : checkDesubChildren certSigmaS1Tbl h7_st A0 0 F 4 d8_l4 = true := checkDesubChildren_cons_of d11_ok d8_l5_ok
private def d12 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d12_ok : checkDesubTree certSigmaS1Tbl h7_st (A0.setP 0 3) d12 = true := rfl
private def d8_l3 : List DesubTree := d12 :: d8_l4
private theorem d8_l3_ok : checkDesubChildren certSigmaS1Tbl h7_st A0 0 F 3 d8_l3 = true := checkDesubChildren_cons_of d12_ok d8_l4_ok
private def d13 : DesubTree := (DR 0)
private theorem d13_ok : checkDesubTree certSigmaS1Tbl h7_st (A0.setP 0 2) d13 = true := rfl
private def d8_l2 : List DesubTree := d13 :: d8_l3
private theorem d8_l2_ok : checkDesubChildren certSigmaS1Tbl h7_st A0 0 F 2 d8_l2 = true := checkDesubChildren_cons_of d13_ok d8_l3_ok
private def d14_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d14_tl_ok : checkDesubChildren certSigmaS1Tbl h7_st (A0.setP 0 1) 1 T 6 d14_tl = true := rfl
private def d15 : DesubTree := (DG 0 0)
private theorem d15_ok : checkDesubTree certSigmaS1Tbl h7_st ((A0.setP 0 1).setS 1 5) d15 = true := rfl
private def d14_l5 : List DesubTree := d15 :: d14_tl
private theorem d14_l5_ok : checkDesubChildren certSigmaS1Tbl h7_st (A0.setP 0 1) 1 T 5 d14_l5 = true := checkDesubChildren_cons_of d15_ok d14_tl_ok
private def d16 : DesubTree := (DG 0 0)
private theorem d16_ok : checkDesubTree certSigmaS1Tbl h7_st ((A0.setP 0 1).setS 1 4) d16 = true := rfl
private def d14_l4 : List DesubTree := d16 :: d14_l5
private theorem d14_l4_ok : checkDesubChildren certSigmaS1Tbl h7_st (A0.setP 0 1) 1 T 4 d14_l4 = true := checkDesubChildren_cons_of d16_ok d14_l5_ok
private def d17 : DesubTree := (DG 0 0)
private theorem d17_ok : checkDesubTree certSigmaS1Tbl h7_st ((A0.setP 0 1).setS 1 3) d17 = true := rfl
private def d14_l3 : List DesubTree := d17 :: d14_l4
private theorem d14_l3_ok : checkDesubChildren certSigmaS1Tbl h7_st (A0.setP 0 1) 1 T 3 d14_l3 = true := checkDesubChildren_cons_of d17_ok d14_l4_ok
private def d18 : DesubTree := (DG 0 0)
private theorem d18_ok : checkDesubTree certSigmaS1Tbl h7_st ((A0.setP 0 1).setS 1 2) d18 = true := rfl
private def d14_l2 : List DesubTree := d18 :: d14_l3
private theorem d14_l2_ok : checkDesubChildren certSigmaS1Tbl h7_st (A0.setP 0 1) 1 T 2 d14_l2 = true := checkDesubChildren_cons_of d18_ok d14_l3_ok
private def d19 : DesubTree := (DG 0 0)
private theorem d19_ok : checkDesubTree certSigmaS1Tbl h7_st ((A0.setP 0 1).setS 1 1) d19 = true := rfl
private def d14_l1 : List DesubTree := d19 :: d14_l2
private theorem d14_l1_ok : checkDesubChildren certSigmaS1Tbl h7_st (A0.setP 0 1) 1 T 1 d14_l1 = true := checkDesubChildren_cons_of d19_ok d14_l2_ok
private def d20 : DesubTree := (DG 0 0)
private theorem d20_ok : checkDesubTree certSigmaS1Tbl h7_st ((A0.setP 0 1).setS 1 0) d20 = true := rfl
private def d14_l0 : List DesubTree := d20 :: d14_l1
private theorem d14_l0_ok : checkDesubChildren certSigmaS1Tbl h7_st (A0.setP 0 1) 1 T 0 d14_l0 = true := checkDesubChildren_cons_of d20_ok d14_l1_ok
private def d14 : DesubTree := BS 1 d14_l0
private theorem d14_ok : checkDesubTree certSigmaS1Tbl h7_st (A0.setP 0 1) d14 = true := checkDesubTree_branchS_of rfl d14_l0_ok
private def d8_l1 : List DesubTree := d14 :: d8_l2
private theorem d8_l1_ok : checkDesubChildren certSigmaS1Tbl h7_st A0 0 F 1 d8_l1 = true := checkDesubChildren_cons_of d14_ok d8_l2_ok
private def d21_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d21_tl_ok : checkDesubChildren certSigmaS1Tbl h7_st (A0.setP 0 0) 1 T 4 d21_tl = true := rfl
private def d22 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d22_ok : checkDesubTree certSigmaS1Tbl h7_st ((A0.setP 0 0).setS 1 3) d22 = true := rfl
private def d21_l3 : List DesubTree := d22 :: d21_tl
private theorem d21_l3_ok : checkDesubChildren certSigmaS1Tbl h7_st (A0.setP 0 0) 1 T 3 d21_l3 = true := checkDesubChildren_cons_of d22_ok d21_tl_ok
private def d23 : DesubTree := (DG 0 0)
private theorem d23_ok : checkDesubTree certSigmaS1Tbl h7_st ((A0.setP 0 0).setS 1 2) d23 = true := rfl
private def d21_l2 : List DesubTree := d23 :: d21_l3
private theorem d21_l2_ok : checkDesubChildren certSigmaS1Tbl h7_st (A0.setP 0 0) 1 T 2 d21_l2 = true := checkDesubChildren_cons_of d23_ok d21_l3_ok
private def d24 : DesubTree := (DG 0 0)
private theorem d24_ok : checkDesubTree certSigmaS1Tbl h7_st ((A0.setP 0 0).setS 1 1) d24 = true := rfl
private def d21_l1 : List DesubTree := d24 :: d21_l2
private theorem d21_l1_ok : checkDesubChildren certSigmaS1Tbl h7_st (A0.setP 0 0) 1 T 1 d21_l1 = true := checkDesubChildren_cons_of d24_ok d21_l2_ok
private def d25 : DesubTree := (DG 0 0)
private theorem d25_ok : checkDesubTree certSigmaS1Tbl h7_st ((A0.setP 0 0).setS 1 0) d25 = true := rfl
private def d21_l0 : List DesubTree := d25 :: d21_l1
private theorem d21_l0_ok : checkDesubChildren certSigmaS1Tbl h7_st (A0.setP 0 0) 1 T 0 d21_l0 = true := checkDesubChildren_cons_of d25_ok d21_l1_ok
private def d21 : DesubTree := BS 1 d21_l0
private theorem d21_ok : checkDesubTree certSigmaS1Tbl h7_st (A0.setP 0 0) d21 = true := checkDesubTree_branchS_of rfl d21_l0_ok
private def d8_l0 : List DesubTree := d21 :: d8_l1
private theorem d8_l0_ok : checkDesubChildren certSigmaS1Tbl h7_st A0 0 F 0 d8_l0 = true := checkDesubChildren_cons_of d21_ok d8_l1_ok
private def d8 : DesubTree := BP 0 d8_l0
private theorem d8_ok : checkDesubTree certSigmaS1Tbl h7_st A0 d8 = true := checkDesubTree_branchP_of rfl d8_l0_ok
private def h7 : HereWit := HD d8
private theorem h7_ok : checkHereWit certSigmaS1Tbl st_2067 3 [T,F,F] h7 = true := checkHereWit_deadDesub_of (st' := h7_st) rfl d8_ok
private def h27_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,F,F,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,F,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,F,T]] [] [F])] 7)
private def d28_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d28_tl_ok : checkDesubChildren certSigmaS1Tbl h27_st A0 0 F 7 d28_tl = true := rfl
private def d29 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d29_ok : checkDesubTree certSigmaS1Tbl h27_st (A0.setP 0 6) d29 = true := rfl
private def d28_l6 : List DesubTree := d29 :: d28_tl
private theorem d28_l6_ok : checkDesubChildren certSigmaS1Tbl h27_st A0 0 F 6 d28_l6 = true := checkDesubChildren_cons_of d29_ok d28_tl_ok
private def d30 : DesubTree := (DR 0)
private theorem d30_ok : checkDesubTree certSigmaS1Tbl h27_st (A0.setP 0 5) d30 = true := rfl
private def d28_l5 : List DesubTree := d30 :: d28_l6
private theorem d28_l5_ok : checkDesubChildren certSigmaS1Tbl h27_st A0 0 F 5 d28_l5 = true := checkDesubChildren_cons_of d30_ok d28_l6_ok
private def d31 : DesubTree := (DR 0)
private theorem d31_ok : checkDesubTree certSigmaS1Tbl h27_st (A0.setP 0 4) d31 = true := rfl
private def d28_l4 : List DesubTree := d31 :: d28_l5
private theorem d28_l4_ok : checkDesubChildren certSigmaS1Tbl h27_st A0 0 F 4 d28_l4 = true := checkDesubChildren_cons_of d31_ok d28_l5_ok
private def d32 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d32_ok : checkDesubTree certSigmaS1Tbl h27_st (A0.setP 0 3) d32 = true := rfl
private def d28_l3 : List DesubTree := d32 :: d28_l4
private theorem d28_l3_ok : checkDesubChildren certSigmaS1Tbl h27_st A0 0 F 3 d28_l3 = true := checkDesubChildren_cons_of d32_ok d28_l4_ok
private def d33 : DesubTree := (DR 0)
private theorem d33_ok : checkDesubTree certSigmaS1Tbl h27_st (A0.setP 0 2) d33 = true := rfl
private def d28_l2 : List DesubTree := d33 :: d28_l3
private theorem d28_l2_ok : checkDesubChildren certSigmaS1Tbl h27_st A0 0 F 2 d28_l2 = true := checkDesubChildren_cons_of d33_ok d28_l3_ok
private def d34_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d34_tl_ok : checkDesubChildren certSigmaS1Tbl h27_st (A0.setP 0 1) 1 T 6 d34_tl = true := rfl
private def d35 : DesubTree := (DG 0 0)
private theorem d35_ok : checkDesubTree certSigmaS1Tbl h27_st ((A0.setP 0 1).setS 1 5) d35 = true := rfl
private def d34_l5 : List DesubTree := d35 :: d34_tl
private theorem d34_l5_ok : checkDesubChildren certSigmaS1Tbl h27_st (A0.setP 0 1) 1 T 5 d34_l5 = true := checkDesubChildren_cons_of d35_ok d34_tl_ok
private def d36 : DesubTree := (DG 0 0)
private theorem d36_ok : checkDesubTree certSigmaS1Tbl h27_st ((A0.setP 0 1).setS 1 4) d36 = true := rfl
private def d34_l4 : List DesubTree := d36 :: d34_l5
private theorem d34_l4_ok : checkDesubChildren certSigmaS1Tbl h27_st (A0.setP 0 1) 1 T 4 d34_l4 = true := checkDesubChildren_cons_of d36_ok d34_l5_ok
private def d37 : DesubTree := (DG 0 0)
private theorem d37_ok : checkDesubTree certSigmaS1Tbl h27_st ((A0.setP 0 1).setS 1 3) d37 = true := rfl
private def d34_l3 : List DesubTree := d37 :: d34_l4
private theorem d34_l3_ok : checkDesubChildren certSigmaS1Tbl h27_st (A0.setP 0 1) 1 T 3 d34_l3 = true := checkDesubChildren_cons_of d37_ok d34_l4_ok
private def d38 : DesubTree := (DG 0 0)
private theorem d38_ok : checkDesubTree certSigmaS1Tbl h27_st ((A0.setP 0 1).setS 1 2) d38 = true := rfl
private def d34_l2 : List DesubTree := d38 :: d34_l3
private theorem d34_l2_ok : checkDesubChildren certSigmaS1Tbl h27_st (A0.setP 0 1) 1 T 2 d34_l2 = true := checkDesubChildren_cons_of d38_ok d34_l3_ok
private def d39 : DesubTree := (DG 0 0)
private theorem d39_ok : checkDesubTree certSigmaS1Tbl h27_st ((A0.setP 0 1).setS 1 1) d39 = true := rfl
private def d34_l1 : List DesubTree := d39 :: d34_l2
private theorem d34_l1_ok : checkDesubChildren certSigmaS1Tbl h27_st (A0.setP 0 1) 1 T 1 d34_l1 = true := checkDesubChildren_cons_of d39_ok d34_l2_ok
private def d40 : DesubTree := (DG 0 0)
private theorem d40_ok : checkDesubTree certSigmaS1Tbl h27_st ((A0.setP 0 1).setS 1 0) d40 = true := rfl
private def d34_l0 : List DesubTree := d40 :: d34_l1
private theorem d34_l0_ok : checkDesubChildren certSigmaS1Tbl h27_st (A0.setP 0 1) 1 T 0 d34_l0 = true := checkDesubChildren_cons_of d40_ok d34_l1_ok
private def d34 : DesubTree := BS 1 d34_l0
private theorem d34_ok : checkDesubTree certSigmaS1Tbl h27_st (A0.setP 0 1) d34 = true := checkDesubTree_branchS_of rfl d34_l0_ok
private def d28_l1 : List DesubTree := d34 :: d28_l2
private theorem d28_l1_ok : checkDesubChildren certSigmaS1Tbl h27_st A0 0 F 1 d28_l1 = true := checkDesubChildren_cons_of d34_ok d28_l2_ok
private def d41_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d41_tl_ok : checkDesubChildren certSigmaS1Tbl h27_st (A0.setP 0 0) 1 T 4 d41_tl = true := rfl
private def d42 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d42_ok : checkDesubTree certSigmaS1Tbl h27_st ((A0.setP 0 0).setS 1 3) d42 = true := rfl
private def d41_l3 : List DesubTree := d42 :: d41_tl
private theorem d41_l3_ok : checkDesubChildren certSigmaS1Tbl h27_st (A0.setP 0 0) 1 T 3 d41_l3 = true := checkDesubChildren_cons_of d42_ok d41_tl_ok
private def d43 : DesubTree := (DG 0 0)
private theorem d43_ok : checkDesubTree certSigmaS1Tbl h27_st ((A0.setP 0 0).setS 1 2) d43 = true := rfl
private def d41_l2 : List DesubTree := d43 :: d41_l3
private theorem d41_l2_ok : checkDesubChildren certSigmaS1Tbl h27_st (A0.setP 0 0) 1 T 2 d41_l2 = true := checkDesubChildren_cons_of d43_ok d41_l3_ok
private def d44 : DesubTree := (DG 0 0)
private theorem d44_ok : checkDesubTree certSigmaS1Tbl h27_st ((A0.setP 0 0).setS 1 1) d44 = true := rfl
private def d41_l1 : List DesubTree := d44 :: d41_l2
private theorem d41_l1_ok : checkDesubChildren certSigmaS1Tbl h27_st (A0.setP 0 0) 1 T 1 d41_l1 = true := checkDesubChildren_cons_of d44_ok d41_l2_ok
private def d45 : DesubTree := (DG 0 0)
private theorem d45_ok : checkDesubTree certSigmaS1Tbl h27_st ((A0.setP 0 0).setS 1 0) d45 = true := rfl
private def d41_l0 : List DesubTree := d45 :: d41_l1
private theorem d41_l0_ok : checkDesubChildren certSigmaS1Tbl h27_st (A0.setP 0 0) 1 T 0 d41_l0 = true := checkDesubChildren_cons_of d45_ok d41_l1_ok
private def d41 : DesubTree := BS 1 d41_l0
private theorem d41_ok : checkDesubTree certSigmaS1Tbl h27_st (A0.setP 0 0) d41 = true := checkDesubTree_branchS_of rfl d41_l0_ok
private def d28_l0 : List DesubTree := d41 :: d28_l1
private theorem d28_l0_ok : checkDesubChildren certSigmaS1Tbl h27_st A0 0 F 0 d28_l0 = true := checkDesubChildren_cons_of d41_ok d28_l1_ok
private def d28 : DesubTree := BP 0 d28_l0
private theorem d28_ok : checkDesubTree certSigmaS1Tbl h27_st A0 d28 = true := checkDesubTree_branchP_of rfl d28_l0_ok
private def h27 : HereWit := HD d28
private theorem h27_ok : checkHereWit certSigmaS1Tbl st_2067 3 [F,T,F,F] h27 = true := checkHereWit_deadDesub_of (st' := h27_st) rfl d28_ok
private def h47 : HereWit := (DF 2)
private theorem h47_ok : checkHereWit certSigmaS1Tbl st_2067 3 [F,F,T,F,F] h47 = true := rfl
private def t48 : ShortTree := PF
private theorem t48_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,F,F,T,F,F] t48 = true := rfl
private def h50 : HereWit := (DF 2)
private theorem h50_ok : checkHereWit certSigmaS1Tbl st_2067 3 [T,F,F,T,F,F] h50 = true := rfl
private def t51 : ShortTree := PF
private theorem t51_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,T,F,F,T,F,F] t51 = true := rfl
private def h53_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,F,F,T]] [] [F])] 7)
private def d54_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d54_tl_ok : checkDesubChildren certSigmaS1Tbl h53_st A0 0 F 7 d54_tl = true := rfl
private def d55 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d55_ok : checkDesubTree certSigmaS1Tbl h53_st (A0.setP 0 6) d55 = true := rfl
private def d54_l6 : List DesubTree := d55 :: d54_tl
private theorem d54_l6_ok : checkDesubChildren certSigmaS1Tbl h53_st A0 0 F 6 d54_l6 = true := checkDesubChildren_cons_of d55_ok d54_tl_ok
private def d56 : DesubTree := (DR 0)
private theorem d56_ok : checkDesubTree certSigmaS1Tbl h53_st (A0.setP 0 5) d56 = true := rfl
private def d54_l5 : List DesubTree := d56 :: d54_l6
private theorem d54_l5_ok : checkDesubChildren certSigmaS1Tbl h53_st A0 0 F 5 d54_l5 = true := checkDesubChildren_cons_of d56_ok d54_l6_ok
private def d57 : DesubTree := (DR 0)
private theorem d57_ok : checkDesubTree certSigmaS1Tbl h53_st (A0.setP 0 4) d57 = true := rfl
private def d54_l4 : List DesubTree := d57 :: d54_l5
private theorem d54_l4_ok : checkDesubChildren certSigmaS1Tbl h53_st A0 0 F 4 d54_l4 = true := checkDesubChildren_cons_of d57_ok d54_l5_ok
private def d58 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d58_ok : checkDesubTree certSigmaS1Tbl h53_st (A0.setP 0 3) d58 = true := rfl
private def d54_l3 : List DesubTree := d58 :: d54_l4
private theorem d54_l3_ok : checkDesubChildren certSigmaS1Tbl h53_st A0 0 F 3 d54_l3 = true := checkDesubChildren_cons_of d58_ok d54_l4_ok
private def d59 : DesubTree := (DR 0)
private theorem d59_ok : checkDesubTree certSigmaS1Tbl h53_st (A0.setP 0 2) d59 = true := rfl
private def d54_l2 : List DesubTree := d59 :: d54_l3
private theorem d54_l2_ok : checkDesubChildren certSigmaS1Tbl h53_st A0 0 F 2 d54_l2 = true := checkDesubChildren_cons_of d59_ok d54_l3_ok
private def d60_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d60_tl_ok : checkDesubChildren certSigmaS1Tbl h53_st (A0.setP 0 1) 1 T 6 d60_tl = true := rfl
private def d61 : DesubTree := (DG 0 0)
private theorem d61_ok : checkDesubTree certSigmaS1Tbl h53_st ((A0.setP 0 1).setS 1 5) d61 = true := rfl
private def d60_l5 : List DesubTree := d61 :: d60_tl
private theorem d60_l5_ok : checkDesubChildren certSigmaS1Tbl h53_st (A0.setP 0 1) 1 T 5 d60_l5 = true := checkDesubChildren_cons_of d61_ok d60_tl_ok
private def d62 : DesubTree := (DG 0 0)
private theorem d62_ok : checkDesubTree certSigmaS1Tbl h53_st ((A0.setP 0 1).setS 1 4) d62 = true := rfl
private def d60_l4 : List DesubTree := d62 :: d60_l5
private theorem d60_l4_ok : checkDesubChildren certSigmaS1Tbl h53_st (A0.setP 0 1) 1 T 4 d60_l4 = true := checkDesubChildren_cons_of d62_ok d60_l5_ok
private def d63 : DesubTree := (DG 0 0)
private theorem d63_ok : checkDesubTree certSigmaS1Tbl h53_st ((A0.setP 0 1).setS 1 3) d63 = true := rfl
private def d60_l3 : List DesubTree := d63 :: d60_l4
private theorem d60_l3_ok : checkDesubChildren certSigmaS1Tbl h53_st (A0.setP 0 1) 1 T 3 d60_l3 = true := checkDesubChildren_cons_of d63_ok d60_l4_ok
private def d64 : DesubTree := (DG 0 0)
private theorem d64_ok : checkDesubTree certSigmaS1Tbl h53_st ((A0.setP 0 1).setS 1 2) d64 = true := rfl
private def d60_l2 : List DesubTree := d64 :: d60_l3
private theorem d60_l2_ok : checkDesubChildren certSigmaS1Tbl h53_st (A0.setP 0 1) 1 T 2 d60_l2 = true := checkDesubChildren_cons_of d64_ok d60_l3_ok
private def d65 : DesubTree := (DG 0 0)
private theorem d65_ok : checkDesubTree certSigmaS1Tbl h53_st ((A0.setP 0 1).setS 1 1) d65 = true := rfl
private def d60_l1 : List DesubTree := d65 :: d60_l2
private theorem d60_l1_ok : checkDesubChildren certSigmaS1Tbl h53_st (A0.setP 0 1) 1 T 1 d60_l1 = true := checkDesubChildren_cons_of d65_ok d60_l2_ok
private def d66 : DesubTree := (DG 0 0)
private theorem d66_ok : checkDesubTree certSigmaS1Tbl h53_st ((A0.setP 0 1).setS 1 0) d66 = true := rfl
private def d60_l0 : List DesubTree := d66 :: d60_l1
private theorem d60_l0_ok : checkDesubChildren certSigmaS1Tbl h53_st (A0.setP 0 1) 1 T 0 d60_l0 = true := checkDesubChildren_cons_of d66_ok d60_l1_ok
private def d60 : DesubTree := BS 1 d60_l0
private theorem d60_ok : checkDesubTree certSigmaS1Tbl h53_st (A0.setP 0 1) d60 = true := checkDesubTree_branchS_of rfl d60_l0_ok
private def d54_l1 : List DesubTree := d60 :: d54_l2
private theorem d54_l1_ok : checkDesubChildren certSigmaS1Tbl h53_st A0 0 F 1 d54_l1 = true := checkDesubChildren_cons_of d60_ok d54_l2_ok
private def d67_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d67_tl_ok : checkDesubChildren certSigmaS1Tbl h53_st (A0.setP 0 0) 1 T 4 d67_tl = true := rfl
private def d68 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d68_ok : checkDesubTree certSigmaS1Tbl h53_st ((A0.setP 0 0).setS 1 3) d68 = true := rfl
private def d67_l3 : List DesubTree := d68 :: d67_tl
private theorem d67_l3_ok : checkDesubChildren certSigmaS1Tbl h53_st (A0.setP 0 0) 1 T 3 d67_l3 = true := checkDesubChildren_cons_of d68_ok d67_tl_ok
private def d69 : DesubTree := (DG 0 0)
private theorem d69_ok : checkDesubTree certSigmaS1Tbl h53_st ((A0.setP 0 0).setS 1 2) d69 = true := rfl
private def d67_l2 : List DesubTree := d69 :: d67_l3
private theorem d67_l2_ok : checkDesubChildren certSigmaS1Tbl h53_st (A0.setP 0 0) 1 T 2 d67_l2 = true := checkDesubChildren_cons_of d69_ok d67_l3_ok
private def d70 : DesubTree := (DG 0 0)
private theorem d70_ok : checkDesubTree certSigmaS1Tbl h53_st ((A0.setP 0 0).setS 1 1) d70 = true := rfl
private def d67_l1 : List DesubTree := d70 :: d67_l2
private theorem d67_l1_ok : checkDesubChildren certSigmaS1Tbl h53_st (A0.setP 0 0) 1 T 1 d67_l1 = true := checkDesubChildren_cons_of d70_ok d67_l2_ok
private def d71 : DesubTree := (DG 0 0)
private theorem d71_ok : checkDesubTree certSigmaS1Tbl h53_st ((A0.setP 0 0).setS 1 0) d71 = true := rfl
private def d67_l0 : List DesubTree := d71 :: d67_l1
private theorem d67_l0_ok : checkDesubChildren certSigmaS1Tbl h53_st (A0.setP 0 0) 1 T 0 d67_l0 = true := checkDesubChildren_cons_of d71_ok d67_l1_ok
private def d67 : DesubTree := BS 1 d67_l0
private theorem d67_ok : checkDesubTree certSigmaS1Tbl h53_st (A0.setP 0 0) d67 = true := checkDesubTree_branchS_of rfl d67_l0_ok
private def d54_l0 : List DesubTree := d67 :: d54_l1
private theorem d54_l0_ok : checkDesubChildren certSigmaS1Tbl h53_st A0 0 F 0 d54_l0 = true := checkDesubChildren_cons_of d67_ok d54_l1_ok
private def d54 : DesubTree := BP 0 d54_l0
private theorem d54_ok : checkDesubTree certSigmaS1Tbl h53_st A0 d54 = true := checkDesubTree_branchP_of rfl d54_l0_ok
private def h53 : HereWit := HD d54
private theorem h53_ok : checkHereWit certSigmaS1Tbl st_2067 3 [T,T,F,F,T,F,F] h53 = true := checkHereWit_deadDesub_of (st' := h53_st) rfl d54_ok
private def h73_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,T,F,F,T,F,F,T]] [] [F])] 7)
private def d74_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d74_tl_ok : checkDesubChildren certSigmaS1Tbl h73_st A0 0 F 7 d74_tl = true := rfl
private def d75 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d75_ok : checkDesubTree certSigmaS1Tbl h73_st (A0.setP 0 6) d75 = true := rfl
private def d74_l6 : List DesubTree := d75 :: d74_tl
private theorem d74_l6_ok : checkDesubChildren certSigmaS1Tbl h73_st A0 0 F 6 d74_l6 = true := checkDesubChildren_cons_of d75_ok d74_tl_ok
private def d76 : DesubTree := (DR 0)
private theorem d76_ok : checkDesubTree certSigmaS1Tbl h73_st (A0.setP 0 5) d76 = true := rfl
private def d74_l5 : List DesubTree := d76 :: d74_l6
private theorem d74_l5_ok : checkDesubChildren certSigmaS1Tbl h73_st A0 0 F 5 d74_l5 = true := checkDesubChildren_cons_of d76_ok d74_l6_ok
private def d77 : DesubTree := (DR 0)
private theorem d77_ok : checkDesubTree certSigmaS1Tbl h73_st (A0.setP 0 4) d77 = true := rfl
private def d74_l4 : List DesubTree := d77 :: d74_l5
private theorem d74_l4_ok : checkDesubChildren certSigmaS1Tbl h73_st A0 0 F 4 d74_l4 = true := checkDesubChildren_cons_of d77_ok d74_l5_ok
private def d78 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d78_ok : checkDesubTree certSigmaS1Tbl h73_st (A0.setP 0 3) d78 = true := rfl
private def d74_l3 : List DesubTree := d78 :: d74_l4
private theorem d74_l3_ok : checkDesubChildren certSigmaS1Tbl h73_st A0 0 F 3 d74_l3 = true := checkDesubChildren_cons_of d78_ok d74_l4_ok
private def d79 : DesubTree := (DR 0)
private theorem d79_ok : checkDesubTree certSigmaS1Tbl h73_st (A0.setP 0 2) d79 = true := rfl
private def d74_l2 : List DesubTree := d79 :: d74_l3
private theorem d74_l2_ok : checkDesubChildren certSigmaS1Tbl h73_st A0 0 F 2 d74_l2 = true := checkDesubChildren_cons_of d79_ok d74_l3_ok
private def d80_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d80_tl_ok : checkDesubChildren certSigmaS1Tbl h73_st (A0.setP 0 1) 1 T 6 d80_tl = true := rfl
private def d81 : DesubTree := (DG 0 0)
private theorem d81_ok : checkDesubTree certSigmaS1Tbl h73_st ((A0.setP 0 1).setS 1 5) d81 = true := rfl
private def d80_l5 : List DesubTree := d81 :: d80_tl
private theorem d80_l5_ok : checkDesubChildren certSigmaS1Tbl h73_st (A0.setP 0 1) 1 T 5 d80_l5 = true := checkDesubChildren_cons_of d81_ok d80_tl_ok
private def d82 : DesubTree := (DG 0 0)
private theorem d82_ok : checkDesubTree certSigmaS1Tbl h73_st ((A0.setP 0 1).setS 1 4) d82 = true := rfl
private def d80_l4 : List DesubTree := d82 :: d80_l5
private theorem d80_l4_ok : checkDesubChildren certSigmaS1Tbl h73_st (A0.setP 0 1) 1 T 4 d80_l4 = true := checkDesubChildren_cons_of d82_ok d80_l5_ok
private def d83 : DesubTree := (DG 0 0)
private theorem d83_ok : checkDesubTree certSigmaS1Tbl h73_st ((A0.setP 0 1).setS 1 3) d83 = true := rfl
private def d80_l3 : List DesubTree := d83 :: d80_l4
private theorem d80_l3_ok : checkDesubChildren certSigmaS1Tbl h73_st (A0.setP 0 1) 1 T 3 d80_l3 = true := checkDesubChildren_cons_of d83_ok d80_l4_ok
private def d84 : DesubTree := (DG 0 0)
private theorem d84_ok : checkDesubTree certSigmaS1Tbl h73_st ((A0.setP 0 1).setS 1 2) d84 = true := rfl
private def d80_l2 : List DesubTree := d84 :: d80_l3
private theorem d80_l2_ok : checkDesubChildren certSigmaS1Tbl h73_st (A0.setP 0 1) 1 T 2 d80_l2 = true := checkDesubChildren_cons_of d84_ok d80_l3_ok
private def d85 : DesubTree := (DG 0 0)
private theorem d85_ok : checkDesubTree certSigmaS1Tbl h73_st ((A0.setP 0 1).setS 1 1) d85 = true := rfl
private def d80_l1 : List DesubTree := d85 :: d80_l2
private theorem d80_l1_ok : checkDesubChildren certSigmaS1Tbl h73_st (A0.setP 0 1) 1 T 1 d80_l1 = true := checkDesubChildren_cons_of d85_ok d80_l2_ok
private def d86 : DesubTree := (DG 0 0)
private theorem d86_ok : checkDesubTree certSigmaS1Tbl h73_st ((A0.setP 0 1).setS 1 0) d86 = true := rfl
private def d80_l0 : List DesubTree := d86 :: d80_l1
private theorem d80_l0_ok : checkDesubChildren certSigmaS1Tbl h73_st (A0.setP 0 1) 1 T 0 d80_l0 = true := checkDesubChildren_cons_of d86_ok d80_l1_ok
private def d80 : DesubTree := BS 1 d80_l0
private theorem d80_ok : checkDesubTree certSigmaS1Tbl h73_st (A0.setP 0 1) d80 = true := checkDesubTree_branchS_of rfl d80_l0_ok
private def d74_l1 : List DesubTree := d80 :: d74_l2
private theorem d74_l1_ok : checkDesubChildren certSigmaS1Tbl h73_st A0 0 F 1 d74_l1 = true := checkDesubChildren_cons_of d80_ok d74_l2_ok
private def d87_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d87_tl_ok : checkDesubChildren certSigmaS1Tbl h73_st (A0.setP 0 0) 1 T 4 d87_tl = true := rfl
private def d88 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d88_ok : checkDesubTree certSigmaS1Tbl h73_st ((A0.setP 0 0).setS 1 3) d88 = true := rfl
private def d87_l3 : List DesubTree := d88 :: d87_tl
private theorem d87_l3_ok : checkDesubChildren certSigmaS1Tbl h73_st (A0.setP 0 0) 1 T 3 d87_l3 = true := checkDesubChildren_cons_of d88_ok d87_tl_ok
private def d89 : DesubTree := (DG 0 0)
private theorem d89_ok : checkDesubTree certSigmaS1Tbl h73_st ((A0.setP 0 0).setS 1 2) d89 = true := rfl
private def d87_l2 : List DesubTree := d89 :: d87_l3
private theorem d87_l2_ok : checkDesubChildren certSigmaS1Tbl h73_st (A0.setP 0 0) 1 T 2 d87_l2 = true := checkDesubChildren_cons_of d89_ok d87_l3_ok
private def d90 : DesubTree := (DG 0 0)
private theorem d90_ok : checkDesubTree certSigmaS1Tbl h73_st ((A0.setP 0 0).setS 1 1) d90 = true := rfl
private def d87_l1 : List DesubTree := d90 :: d87_l2
private theorem d87_l1_ok : checkDesubChildren certSigmaS1Tbl h73_st (A0.setP 0 0) 1 T 1 d87_l1 = true := checkDesubChildren_cons_of d90_ok d87_l2_ok
private def d91 : DesubTree := (DG 0 0)
private theorem d91_ok : checkDesubTree certSigmaS1Tbl h73_st ((A0.setP 0 0).setS 1 0) d91 = true := rfl
private def d87_l0 : List DesubTree := d91 :: d87_l1
private theorem d87_l0_ok : checkDesubChildren certSigmaS1Tbl h73_st (A0.setP 0 0) 1 T 0 d87_l0 = true := checkDesubChildren_cons_of d91_ok d87_l1_ok
private def d87 : DesubTree := BS 1 d87_l0
private theorem d87_ok : checkDesubTree certSigmaS1Tbl h73_st (A0.setP 0 0) d87 = true := checkDesubTree_branchS_of rfl d87_l0_ok
private def d74_l0 : List DesubTree := d87 :: d74_l1
private theorem d74_l0_ok : checkDesubChildren certSigmaS1Tbl h73_st A0 0 F 0 d74_l0 = true := checkDesubChildren_cons_of d87_ok d74_l1_ok
private def d74 : DesubTree := BP 0 d74_l0
private theorem d74_ok : checkDesubTree certSigmaS1Tbl h73_st A0 d74 = true := checkDesubTree_branchP_of rfl d74_l0_ok
private def h73 : HereWit := HD d74
private theorem h73_ok : checkHereWit certSigmaS1Tbl st_2067 3 [F,T,T,F,F,T,F,F] h73 = true := checkHereWit_deadDesub_of (st' := h73_st) rfl d74_ok
private def h93 : HereWit := (DF 2)
private theorem h93_ok : checkHereWit certSigmaS1Tbl st_2067 3 [F,F,T,T,F,F,T,F,F] h93 = true := rfl
private def t94 : ShortTree := PF
private theorem t94_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,F,F,T,T,F,F,T,F,F] t94 = true := rfl
private def h96_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,T,F,F,T,F,F,T]] [] [F])] 7)
private def d97_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d97_tl_ok : checkDesubChildren certSigmaS1Tbl h96_st A0 0 F 7 d97_tl = true := rfl
private def d98 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d98_ok : checkDesubTree certSigmaS1Tbl h96_st (A0.setP 0 6) d98 = true := rfl
private def d97_l6 : List DesubTree := d98 :: d97_tl
private theorem d97_l6_ok : checkDesubChildren certSigmaS1Tbl h96_st A0 0 F 6 d97_l6 = true := checkDesubChildren_cons_of d98_ok d97_tl_ok
private def d99 : DesubTree := (DR 0)
private theorem d99_ok : checkDesubTree certSigmaS1Tbl h96_st (A0.setP 0 5) d99 = true := rfl
private def d97_l5 : List DesubTree := d99 :: d97_l6
private theorem d97_l5_ok : checkDesubChildren certSigmaS1Tbl h96_st A0 0 F 5 d97_l5 = true := checkDesubChildren_cons_of d99_ok d97_l6_ok
private def d100 : DesubTree := (DR 0)
private theorem d100_ok : checkDesubTree certSigmaS1Tbl h96_st (A0.setP 0 4) d100 = true := rfl
private def d97_l4 : List DesubTree := d100 :: d97_l5
private theorem d97_l4_ok : checkDesubChildren certSigmaS1Tbl h96_st A0 0 F 4 d97_l4 = true := checkDesubChildren_cons_of d100_ok d97_l5_ok
private def d101 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d101_ok : checkDesubTree certSigmaS1Tbl h96_st (A0.setP 0 3) d101 = true := rfl
private def d97_l3 : List DesubTree := d101 :: d97_l4
private theorem d97_l3_ok : checkDesubChildren certSigmaS1Tbl h96_st A0 0 F 3 d97_l3 = true := checkDesubChildren_cons_of d101_ok d97_l4_ok
private def d102 : DesubTree := (DR 0)
private theorem d102_ok : checkDesubTree certSigmaS1Tbl h96_st (A0.setP 0 2) d102 = true := rfl
private def d97_l2 : List DesubTree := d102 :: d97_l3
private theorem d97_l2_ok : checkDesubChildren certSigmaS1Tbl h96_st A0 0 F 2 d97_l2 = true := checkDesubChildren_cons_of d102_ok d97_l3_ok
private def d103_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d103_tl_ok : checkDesubChildren certSigmaS1Tbl h96_st (A0.setP 0 1) 1 T 6 d103_tl = true := rfl
private def d104 : DesubTree := (DG 0 0)
private theorem d104_ok : checkDesubTree certSigmaS1Tbl h96_st ((A0.setP 0 1).setS 1 5) d104 = true := rfl
private def d103_l5 : List DesubTree := d104 :: d103_tl
private theorem d103_l5_ok : checkDesubChildren certSigmaS1Tbl h96_st (A0.setP 0 1) 1 T 5 d103_l5 = true := checkDesubChildren_cons_of d104_ok d103_tl_ok
private def d105 : DesubTree := (DG 0 0)
private theorem d105_ok : checkDesubTree certSigmaS1Tbl h96_st ((A0.setP 0 1).setS 1 4) d105 = true := rfl
private def d103_l4 : List DesubTree := d105 :: d103_l5
private theorem d103_l4_ok : checkDesubChildren certSigmaS1Tbl h96_st (A0.setP 0 1) 1 T 4 d103_l4 = true := checkDesubChildren_cons_of d105_ok d103_l5_ok
private def d106 : DesubTree := (DG 0 0)
private theorem d106_ok : checkDesubTree certSigmaS1Tbl h96_st ((A0.setP 0 1).setS 1 3) d106 = true := rfl
private def d103_l3 : List DesubTree := d106 :: d103_l4
private theorem d103_l3_ok : checkDesubChildren certSigmaS1Tbl h96_st (A0.setP 0 1) 1 T 3 d103_l3 = true := checkDesubChildren_cons_of d106_ok d103_l4_ok
private def d107 : DesubTree := (DG 0 0)
private theorem d107_ok : checkDesubTree certSigmaS1Tbl h96_st ((A0.setP 0 1).setS 1 2) d107 = true := rfl
private def d103_l2 : List DesubTree := d107 :: d103_l3
private theorem d103_l2_ok : checkDesubChildren certSigmaS1Tbl h96_st (A0.setP 0 1) 1 T 2 d103_l2 = true := checkDesubChildren_cons_of d107_ok d103_l3_ok
private def d108 : DesubTree := (DG 0 0)
private theorem d108_ok : checkDesubTree certSigmaS1Tbl h96_st ((A0.setP 0 1).setS 1 1) d108 = true := rfl
private def d103_l1 : List DesubTree := d108 :: d103_l2
private theorem d103_l1_ok : checkDesubChildren certSigmaS1Tbl h96_st (A0.setP 0 1) 1 T 1 d103_l1 = true := checkDesubChildren_cons_of d108_ok d103_l2_ok
private def d109 : DesubTree := (DG 0 0)
private theorem d109_ok : checkDesubTree certSigmaS1Tbl h96_st ((A0.setP 0 1).setS 1 0) d109 = true := rfl
private def d103_l0 : List DesubTree := d109 :: d103_l1
private theorem d103_l0_ok : checkDesubChildren certSigmaS1Tbl h96_st (A0.setP 0 1) 1 T 0 d103_l0 = true := checkDesubChildren_cons_of d109_ok d103_l1_ok
private def d103 : DesubTree := BS 1 d103_l0
private theorem d103_ok : checkDesubTree certSigmaS1Tbl h96_st (A0.setP 0 1) d103 = true := checkDesubTree_branchS_of rfl d103_l0_ok
private def d97_l1 : List DesubTree := d103 :: d97_l2
private theorem d97_l1_ok : checkDesubChildren certSigmaS1Tbl h96_st A0 0 F 1 d97_l1 = true := checkDesubChildren_cons_of d103_ok d97_l2_ok
private def d110_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d110_tl_ok : checkDesubChildren certSigmaS1Tbl h96_st (A0.setP 0 0) 1 T 4 d110_tl = true := rfl
private def d111 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d111_ok : checkDesubTree certSigmaS1Tbl h96_st ((A0.setP 0 0).setS 1 3) d111 = true := rfl
private def d110_l3 : List DesubTree := d111 :: d110_tl
private theorem d110_l3_ok : checkDesubChildren certSigmaS1Tbl h96_st (A0.setP 0 0) 1 T 3 d110_l3 = true := checkDesubChildren_cons_of d111_ok d110_tl_ok
private def d112 : DesubTree := (DG 0 0)
private theorem d112_ok : checkDesubTree certSigmaS1Tbl h96_st ((A0.setP 0 0).setS 1 2) d112 = true := rfl
private def d110_l2 : List DesubTree := d112 :: d110_l3
private theorem d110_l2_ok : checkDesubChildren certSigmaS1Tbl h96_st (A0.setP 0 0) 1 T 2 d110_l2 = true := checkDesubChildren_cons_of d112_ok d110_l3_ok
private def d113 : DesubTree := (DG 0 0)
private theorem d113_ok : checkDesubTree certSigmaS1Tbl h96_st ((A0.setP 0 0).setS 1 1) d113 = true := rfl
private def d110_l1 : List DesubTree := d113 :: d110_l2
private theorem d110_l1_ok : checkDesubChildren certSigmaS1Tbl h96_st (A0.setP 0 0) 1 T 1 d110_l1 = true := checkDesubChildren_cons_of d113_ok d110_l2_ok
private def d114 : DesubTree := (DG 0 0)
private theorem d114_ok : checkDesubTree certSigmaS1Tbl h96_st ((A0.setP 0 0).setS 1 0) d114 = true := rfl
private def d110_l0 : List DesubTree := d114 :: d110_l1
private theorem d110_l0_ok : checkDesubChildren certSigmaS1Tbl h96_st (A0.setP 0 0) 1 T 0 d110_l0 = true := checkDesubChildren_cons_of d114_ok d110_l1_ok
private def d110 : DesubTree := BS 1 d110_l0
private theorem d110_ok : checkDesubTree certSigmaS1Tbl h96_st (A0.setP 0 0) d110 = true := checkDesubTree_branchS_of rfl d110_l0_ok
private def d97_l0 : List DesubTree := d110 :: d97_l1
private theorem d97_l0_ok : checkDesubChildren certSigmaS1Tbl h96_st A0 0 F 0 d97_l0 = true := checkDesubChildren_cons_of d110_ok d97_l1_ok
private def d97 : DesubTree := BP 0 d97_l0
private theorem d97_ok : checkDesubTree certSigmaS1Tbl h96_st A0 d97 = true := checkDesubTree_branchP_of rfl d97_l0_ok
private def h96 : HereWit := HD d97
private theorem h96_ok : checkHereWit certSigmaS1Tbl st_2067 3 [T,F,F,T,T,F,F,T,F,F] h96 = true := checkHereWit_deadDesub_of (st' := h96_st) rfl d97_ok
private def h116_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,F,F,T,T,F,F,T,F,F,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,F,T,T,F,F,T,F,F,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,F,T,T,F,F,T,F,F,T]] [] [F])] 7)
private def d117_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d117_tl_ok : checkDesubChildren certSigmaS1Tbl h116_st A0 0 F 7 d117_tl = true := rfl
private def d118 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d118_ok : checkDesubTree certSigmaS1Tbl h116_st (A0.setP 0 6) d118 = true := rfl
private def d117_l6 : List DesubTree := d118 :: d117_tl
private theorem d117_l6_ok : checkDesubChildren certSigmaS1Tbl h116_st A0 0 F 6 d117_l6 = true := checkDesubChildren_cons_of d118_ok d117_tl_ok
private def d119 : DesubTree := (DR 0)
private theorem d119_ok : checkDesubTree certSigmaS1Tbl h116_st (A0.setP 0 5) d119 = true := rfl
private def d117_l5 : List DesubTree := d119 :: d117_l6
private theorem d117_l5_ok : checkDesubChildren certSigmaS1Tbl h116_st A0 0 F 5 d117_l5 = true := checkDesubChildren_cons_of d119_ok d117_l6_ok
private def d120 : DesubTree := (DR 0)
private theorem d120_ok : checkDesubTree certSigmaS1Tbl h116_st (A0.setP 0 4) d120 = true := rfl
private def d117_l4 : List DesubTree := d120 :: d117_l5
private theorem d117_l4_ok : checkDesubChildren certSigmaS1Tbl h116_st A0 0 F 4 d117_l4 = true := checkDesubChildren_cons_of d120_ok d117_l5_ok
private def d121 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d121_ok : checkDesubTree certSigmaS1Tbl h116_st (A0.setP 0 3) d121 = true := rfl
private def d117_l3 : List DesubTree := d121 :: d117_l4
private theorem d117_l3_ok : checkDesubChildren certSigmaS1Tbl h116_st A0 0 F 3 d117_l3 = true := checkDesubChildren_cons_of d121_ok d117_l4_ok
private def d122 : DesubTree := (DR 0)
private theorem d122_ok : checkDesubTree certSigmaS1Tbl h116_st (A0.setP 0 2) d122 = true := rfl
private def d117_l2 : List DesubTree := d122 :: d117_l3
private theorem d117_l2_ok : checkDesubChildren certSigmaS1Tbl h116_st A0 0 F 2 d117_l2 = true := checkDesubChildren_cons_of d122_ok d117_l3_ok
private def d123_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d123_tl_ok : checkDesubChildren certSigmaS1Tbl h116_st (A0.setP 0 1) 1 T 6 d123_tl = true := rfl
private def d124 : DesubTree := (DG 0 0)
private theorem d124_ok : checkDesubTree certSigmaS1Tbl h116_st ((A0.setP 0 1).setS 1 5) d124 = true := rfl
private def d123_l5 : List DesubTree := d124 :: d123_tl
private theorem d123_l5_ok : checkDesubChildren certSigmaS1Tbl h116_st (A0.setP 0 1) 1 T 5 d123_l5 = true := checkDesubChildren_cons_of d124_ok d123_tl_ok
private def d125 : DesubTree := (DG 0 0)
private theorem d125_ok : checkDesubTree certSigmaS1Tbl h116_st ((A0.setP 0 1).setS 1 4) d125 = true := rfl
private def d123_l4 : List DesubTree := d125 :: d123_l5
private theorem d123_l4_ok : checkDesubChildren certSigmaS1Tbl h116_st (A0.setP 0 1) 1 T 4 d123_l4 = true := checkDesubChildren_cons_of d125_ok d123_l5_ok
private def d126 : DesubTree := (DG 0 0)
private theorem d126_ok : checkDesubTree certSigmaS1Tbl h116_st ((A0.setP 0 1).setS 1 3) d126 = true := rfl
private def d123_l3 : List DesubTree := d126 :: d123_l4
private theorem d123_l3_ok : checkDesubChildren certSigmaS1Tbl h116_st (A0.setP 0 1) 1 T 3 d123_l3 = true := checkDesubChildren_cons_of d126_ok d123_l4_ok
private def d127 : DesubTree := (DG 0 0)
private theorem d127_ok : checkDesubTree certSigmaS1Tbl h116_st ((A0.setP 0 1).setS 1 2) d127 = true := rfl
private def d123_l2 : List DesubTree := d127 :: d123_l3
private theorem d123_l2_ok : checkDesubChildren certSigmaS1Tbl h116_st (A0.setP 0 1) 1 T 2 d123_l2 = true := checkDesubChildren_cons_of d127_ok d123_l3_ok
private def d128 : DesubTree := (DG 0 0)
private theorem d128_ok : checkDesubTree certSigmaS1Tbl h116_st ((A0.setP 0 1).setS 1 1) d128 = true := rfl
private def d123_l1 : List DesubTree := d128 :: d123_l2
private theorem d123_l1_ok : checkDesubChildren certSigmaS1Tbl h116_st (A0.setP 0 1) 1 T 1 d123_l1 = true := checkDesubChildren_cons_of d128_ok d123_l2_ok
private def d129 : DesubTree := (DG 0 0)
private theorem d129_ok : checkDesubTree certSigmaS1Tbl h116_st ((A0.setP 0 1).setS 1 0) d129 = true := rfl
private def d123_l0 : List DesubTree := d129 :: d123_l1
private theorem d123_l0_ok : checkDesubChildren certSigmaS1Tbl h116_st (A0.setP 0 1) 1 T 0 d123_l0 = true := checkDesubChildren_cons_of d129_ok d123_l1_ok
private def d123 : DesubTree := BS 1 d123_l0
private theorem d123_ok : checkDesubTree certSigmaS1Tbl h116_st (A0.setP 0 1) d123 = true := checkDesubTree_branchS_of rfl d123_l0_ok
private def d117_l1 : List DesubTree := d123 :: d117_l2
private theorem d117_l1_ok : checkDesubChildren certSigmaS1Tbl h116_st A0 0 F 1 d117_l1 = true := checkDesubChildren_cons_of d123_ok d117_l2_ok
private def d130_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d130_tl_ok : checkDesubChildren certSigmaS1Tbl h116_st (A0.setP 0 0) 1 T 4 d130_tl = true := rfl
private def d131 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d131_ok : checkDesubTree certSigmaS1Tbl h116_st ((A0.setP 0 0).setS 1 3) d131 = true := rfl
private def d130_l3 : List DesubTree := d131 :: d130_tl
private theorem d130_l3_ok : checkDesubChildren certSigmaS1Tbl h116_st (A0.setP 0 0) 1 T 3 d130_l3 = true := checkDesubChildren_cons_of d131_ok d130_tl_ok
private def d132 : DesubTree := (DG 0 0)
private theorem d132_ok : checkDesubTree certSigmaS1Tbl h116_st ((A0.setP 0 0).setS 1 2) d132 = true := rfl
private def d130_l2 : List DesubTree := d132 :: d130_l3
private theorem d130_l2_ok : checkDesubChildren certSigmaS1Tbl h116_st (A0.setP 0 0) 1 T 2 d130_l2 = true := checkDesubChildren_cons_of d132_ok d130_l3_ok
private def d133 : DesubTree := (DG 0 0)
private theorem d133_ok : checkDesubTree certSigmaS1Tbl h116_st ((A0.setP 0 0).setS 1 1) d133 = true := rfl
private def d130_l1 : List DesubTree := d133 :: d130_l2
private theorem d130_l1_ok : checkDesubChildren certSigmaS1Tbl h116_st (A0.setP 0 0) 1 T 1 d130_l1 = true := checkDesubChildren_cons_of d133_ok d130_l2_ok
private def d134 : DesubTree := (DG 0 0)
private theorem d134_ok : checkDesubTree certSigmaS1Tbl h116_st ((A0.setP 0 0).setS 1 0) d134 = true := rfl
private def d130_l0 : List DesubTree := d134 :: d130_l1
private theorem d130_l0_ok : checkDesubChildren certSigmaS1Tbl h116_st (A0.setP 0 0) 1 T 0 d130_l0 = true := checkDesubChildren_cons_of d134_ok d130_l1_ok
private def d130 : DesubTree := BS 1 d130_l0
private theorem d130_ok : checkDesubTree certSigmaS1Tbl h116_st (A0.setP 0 0) d130 = true := checkDesubTree_branchS_of rfl d130_l0_ok
private def d117_l0 : List DesubTree := d130 :: d117_l1
private theorem d117_l0_ok : checkDesubChildren certSigmaS1Tbl h116_st A0 0 F 0 d117_l0 = true := checkDesubChildren_cons_of d130_ok d117_l1_ok
private def d117 : DesubTree := BP 0 d117_l0
private theorem d117_ok : checkDesubTree certSigmaS1Tbl h116_st A0 d117 = true := checkDesubTree_branchP_of rfl d117_l0_ok
private def h116 : HereWit := HD d117
private theorem h116_ok : checkHereWit certSigmaS1Tbl st_2067 3 [F,T,F,F,T,T,F,F,T,F,F] h116 = true := checkHereWit_deadDesub_of (st' := h116_st) rfl d117_ok
private def t135 : ShortTree := (SL (DF 2))
private theorem t135_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,F,T,F,F,T,T,F,F,T,F,F] t135 = true := rfl
private def t136 : ShortTree := PF
private theorem t136_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,F,T,F,F,T,T,F,F,T,F,F] t136 = true := rfl
private def t115 : ShortTree := SN (some h116) t135 t136
private theorem t115_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,T,F,F,T,T,F,F,T,F,F] t115 = true := checkShortTree_node_of h116_ok t135_ok t136_ok
private def h138_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [F])] 7)
private def d139_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d139_tl_ok : checkDesubChildren certSigmaS1Tbl h138_st A0 0 F 7 d139_tl = true := rfl
private def d140 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d140_ok : checkDesubTree certSigmaS1Tbl h138_st (A0.setP 0 6) d140 = true := rfl
private def d139_l6 : List DesubTree := d140 :: d139_tl
private theorem d139_l6_ok : checkDesubChildren certSigmaS1Tbl h138_st A0 0 F 6 d139_l6 = true := checkDesubChildren_cons_of d140_ok d139_tl_ok
private def d141 : DesubTree := (DR 0)
private theorem d141_ok : checkDesubTree certSigmaS1Tbl h138_st (A0.setP 0 5) d141 = true := rfl
private def d139_l5 : List DesubTree := d141 :: d139_l6
private theorem d139_l5_ok : checkDesubChildren certSigmaS1Tbl h138_st A0 0 F 5 d139_l5 = true := checkDesubChildren_cons_of d141_ok d139_l6_ok
private def d142 : DesubTree := (DR 0)
private theorem d142_ok : checkDesubTree certSigmaS1Tbl h138_st (A0.setP 0 4) d142 = true := rfl
private def d139_l4 : List DesubTree := d142 :: d139_l5
private theorem d139_l4_ok : checkDesubChildren certSigmaS1Tbl h138_st A0 0 F 4 d139_l4 = true := checkDesubChildren_cons_of d142_ok d139_l5_ok
private def d143 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d143_ok : checkDesubTree certSigmaS1Tbl h138_st (A0.setP 0 3) d143 = true := rfl
private def d139_l3 : List DesubTree := d143 :: d139_l4
private theorem d139_l3_ok : checkDesubChildren certSigmaS1Tbl h138_st A0 0 F 3 d139_l3 = true := checkDesubChildren_cons_of d143_ok d139_l4_ok
private def d144 : DesubTree := (DR 0)
private theorem d144_ok : checkDesubTree certSigmaS1Tbl h138_st (A0.setP 0 2) d144 = true := rfl
private def d139_l2 : List DesubTree := d144 :: d139_l3
private theorem d139_l2_ok : checkDesubChildren certSigmaS1Tbl h138_st A0 0 F 2 d139_l2 = true := checkDesubChildren_cons_of d144_ok d139_l3_ok
private def d145_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d145_tl_ok : checkDesubChildren certSigmaS1Tbl h138_st (A0.setP 0 1) 1 T 6 d145_tl = true := rfl
private def d146 : DesubTree := (DG 0 0)
private theorem d146_ok : checkDesubTree certSigmaS1Tbl h138_st ((A0.setP 0 1).setS 1 5) d146 = true := rfl
private def d145_l5 : List DesubTree := d146 :: d145_tl
private theorem d145_l5_ok : checkDesubChildren certSigmaS1Tbl h138_st (A0.setP 0 1) 1 T 5 d145_l5 = true := checkDesubChildren_cons_of d146_ok d145_tl_ok
private def d147 : DesubTree := (DG 0 0)
private theorem d147_ok : checkDesubTree certSigmaS1Tbl h138_st ((A0.setP 0 1).setS 1 4) d147 = true := rfl
private def d145_l4 : List DesubTree := d147 :: d145_l5
private theorem d145_l4_ok : checkDesubChildren certSigmaS1Tbl h138_st (A0.setP 0 1) 1 T 4 d145_l4 = true := checkDesubChildren_cons_of d147_ok d145_l5_ok
private def d148 : DesubTree := (DG 0 0)
private theorem d148_ok : checkDesubTree certSigmaS1Tbl h138_st ((A0.setP 0 1).setS 1 3) d148 = true := rfl
private def d145_l3 : List DesubTree := d148 :: d145_l4
private theorem d145_l3_ok : checkDesubChildren certSigmaS1Tbl h138_st (A0.setP 0 1) 1 T 3 d145_l3 = true := checkDesubChildren_cons_of d148_ok d145_l4_ok
private def d149 : DesubTree := (DG 0 0)
private theorem d149_ok : checkDesubTree certSigmaS1Tbl h138_st ((A0.setP 0 1).setS 1 2) d149 = true := rfl
private def d145_l2 : List DesubTree := d149 :: d145_l3
private theorem d145_l2_ok : checkDesubChildren certSigmaS1Tbl h138_st (A0.setP 0 1) 1 T 2 d145_l2 = true := checkDesubChildren_cons_of d149_ok d145_l3_ok
private def d150 : DesubTree := (DG 0 0)
private theorem d150_ok : checkDesubTree certSigmaS1Tbl h138_st ((A0.setP 0 1).setS 1 1) d150 = true := rfl
private def d145_l1 : List DesubTree := d150 :: d145_l2
private theorem d145_l1_ok : checkDesubChildren certSigmaS1Tbl h138_st (A0.setP 0 1) 1 T 1 d145_l1 = true := checkDesubChildren_cons_of d150_ok d145_l2_ok
private def d151 : DesubTree := (DG 0 0)
private theorem d151_ok : checkDesubTree certSigmaS1Tbl h138_st ((A0.setP 0 1).setS 1 0) d151 = true := rfl
private def d145_l0 : List DesubTree := d151 :: d145_l1
private theorem d145_l0_ok : checkDesubChildren certSigmaS1Tbl h138_st (A0.setP 0 1) 1 T 0 d145_l0 = true := checkDesubChildren_cons_of d151_ok d145_l1_ok
private def d145 : DesubTree := BS 1 d145_l0
private theorem d145_ok : checkDesubTree certSigmaS1Tbl h138_st (A0.setP 0 1) d145 = true := checkDesubTree_branchS_of rfl d145_l0_ok
private def d139_l1 : List DesubTree := d145 :: d139_l2
private theorem d139_l1_ok : checkDesubChildren certSigmaS1Tbl h138_st A0 0 F 1 d139_l1 = true := checkDesubChildren_cons_of d145_ok d139_l2_ok
private def d152_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d152_tl_ok : checkDesubChildren certSigmaS1Tbl h138_st (A0.setP 0 0) 1 T 4 d152_tl = true := rfl
private def d153 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d153_ok : checkDesubTree certSigmaS1Tbl h138_st ((A0.setP 0 0).setS 1 3) d153 = true := rfl
private def d152_l3 : List DesubTree := d153 :: d152_tl
private theorem d152_l3_ok : checkDesubChildren certSigmaS1Tbl h138_st (A0.setP 0 0) 1 T 3 d152_l3 = true := checkDesubChildren_cons_of d153_ok d152_tl_ok
private def d154 : DesubTree := (DG 0 0)
private theorem d154_ok : checkDesubTree certSigmaS1Tbl h138_st ((A0.setP 0 0).setS 1 2) d154 = true := rfl
private def d152_l2 : List DesubTree := d154 :: d152_l3
private theorem d152_l2_ok : checkDesubChildren certSigmaS1Tbl h138_st (A0.setP 0 0) 1 T 2 d152_l2 = true := checkDesubChildren_cons_of d154_ok d152_l3_ok
private def d155 : DesubTree := (DG 0 0)
private theorem d155_ok : checkDesubTree certSigmaS1Tbl h138_st ((A0.setP 0 0).setS 1 1) d155 = true := rfl
private def d152_l1 : List DesubTree := d155 :: d152_l2
private theorem d152_l1_ok : checkDesubChildren certSigmaS1Tbl h138_st (A0.setP 0 0) 1 T 1 d152_l1 = true := checkDesubChildren_cons_of d155_ok d152_l2_ok
private def d156 : DesubTree := (DG 0 0)
private theorem d156_ok : checkDesubTree certSigmaS1Tbl h138_st ((A0.setP 0 0).setS 1 0) d156 = true := rfl
private def d152_l0 : List DesubTree := d156 :: d152_l1
private theorem d152_l0_ok : checkDesubChildren certSigmaS1Tbl h138_st (A0.setP 0 0) 1 T 0 d152_l0 = true := checkDesubChildren_cons_of d156_ok d152_l1_ok
private def d152 : DesubTree := BS 1 d152_l0
private theorem d152_ok : checkDesubTree certSigmaS1Tbl h138_st (A0.setP 0 0) d152 = true := checkDesubTree_branchS_of rfl d152_l0_ok
private def d139_l0 : List DesubTree := d152 :: d139_l1
private theorem d139_l0_ok : checkDesubChildren certSigmaS1Tbl h138_st A0 0 F 0 d139_l0 = true := checkDesubChildren_cons_of d152_ok d139_l1_ok
private def d139 : DesubTree := BP 0 d139_l0
private theorem d139_ok : checkDesubTree certSigmaS1Tbl h138_st A0 d139 = true := checkDesubTree_branchP_of rfl d139_l0_ok
private def h138 : HereWit := HD d139
private theorem h138_ok : checkHereWit certSigmaS1Tbl st_2067 3 [T,T,F,F,T,T,F,F,T,F,F] h138 = true := checkHereWit_deadDesub_of (st' := h138_st) rfl d139_ok
private def t157 : ShortTree := (SL (DF 2))
private theorem t157_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,T,T,F,F,T,T,F,F,T,F,F] t157 = true := rfl
private def t158 : ShortTree := PF
private theorem t158_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,T,T,F,F,T,T,F,F,T,F,F] t158 = true := rfl
private def t137 : ShortTree := SN (some h138) t157 t158
private theorem t137_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,T,F,F,T,T,F,F,T,F,F] t137 = true := checkShortTree_node_of h138_ok t157_ok t158_ok
private def t95 : ShortTree := SN (some h96) t115 t137
private theorem t95_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,F,F,T,T,F,F,T,F,F] t95 = true := checkShortTree_node_of h96_ok t115_ok t137_ok
private def t92 : ShortTree := SN (some h93) t94 t95
private theorem t92_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,F,T,T,F,F,T,F,F] t92 = true := checkShortTree_node_of h93_ok t94_ok t95_ok
private def t159 : ShortTree := PF
private theorem t159_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,F,T,T,F,F,T,F,F] t159 = true := rfl
private def t72 : ShortTree := SN (some h73) t92 t159
private theorem t72_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,T,T,F,F,T,F,F] t72 = true := checkShortTree_node_of h73_ok t92_ok t159_ok
private def t160 : ShortTree := PF
private theorem t160_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,T,T,F,F,T,F,F] t160 = true := rfl
private def t52 : ShortTree := SN (some h53) t72 t160
private theorem t52_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,T,F,F,T,F,F] t52 = true := checkShortTree_node_of h53_ok t72_ok t160_ok
private def t49 : ShortTree := SN (some h50) t51 t52
private theorem t49_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,F,F,T,F,F] t49 = true := checkShortTree_node_of h50_ok t51_ok t52_ok
private def t46 : ShortTree := SN (some h47) t48 t49
private theorem t46_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,F,T,F,F] t46 = true := checkShortTree_node_of h47_ok t48_ok t49_ok
private def t161 : ShortTree := PF
private theorem t161_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,F,T,F,F] t161 = true := rfl
private def t26 : ShortTree := SN (some h27) t46 t161
private theorem t26_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,T,F,F] t26 = true := checkShortTree_node_of h27_ok t46_ok t161_ok
private def h163_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T]] [] [F])] 7)
private def d164_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d164_tl_ok : checkDesubChildren certSigmaS1Tbl h163_st A0 0 F 7 d164_tl = true := rfl
private def d165 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d165_ok : checkDesubTree certSigmaS1Tbl h163_st (A0.setP 0 6) d165 = true := rfl
private def d164_l6 : List DesubTree := d165 :: d164_tl
private theorem d164_l6_ok : checkDesubChildren certSigmaS1Tbl h163_st A0 0 F 6 d164_l6 = true := checkDesubChildren_cons_of d165_ok d164_tl_ok
private def d166 : DesubTree := (DR 0)
private theorem d166_ok : checkDesubTree certSigmaS1Tbl h163_st (A0.setP 0 5) d166 = true := rfl
private def d164_l5 : List DesubTree := d166 :: d164_l6
private theorem d164_l5_ok : checkDesubChildren certSigmaS1Tbl h163_st A0 0 F 5 d164_l5 = true := checkDesubChildren_cons_of d166_ok d164_l6_ok
private def d167 : DesubTree := (DR 0)
private theorem d167_ok : checkDesubTree certSigmaS1Tbl h163_st (A0.setP 0 4) d167 = true := rfl
private def d164_l4 : List DesubTree := d167 :: d164_l5
private theorem d164_l4_ok : checkDesubChildren certSigmaS1Tbl h163_st A0 0 F 4 d164_l4 = true := checkDesubChildren_cons_of d167_ok d164_l5_ok
private def d168 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d168_ok : checkDesubTree certSigmaS1Tbl h163_st (A0.setP 0 3) d168 = true := rfl
private def d164_l3 : List DesubTree := d168 :: d164_l4
private theorem d164_l3_ok : checkDesubChildren certSigmaS1Tbl h163_st A0 0 F 3 d164_l3 = true := checkDesubChildren_cons_of d168_ok d164_l4_ok
private def d169 : DesubTree := (DR 0)
private theorem d169_ok : checkDesubTree certSigmaS1Tbl h163_st (A0.setP 0 2) d169 = true := rfl
private def d164_l2 : List DesubTree := d169 :: d164_l3
private theorem d164_l2_ok : checkDesubChildren certSigmaS1Tbl h163_st A0 0 F 2 d164_l2 = true := checkDesubChildren_cons_of d169_ok d164_l3_ok
private def d170_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d170_tl_ok : checkDesubChildren certSigmaS1Tbl h163_st (A0.setP 0 1) 1 T 6 d170_tl = true := rfl
private def d171 : DesubTree := (DG 0 0)
private theorem d171_ok : checkDesubTree certSigmaS1Tbl h163_st ((A0.setP 0 1).setS 1 5) d171 = true := rfl
private def d170_l5 : List DesubTree := d171 :: d170_tl
private theorem d170_l5_ok : checkDesubChildren certSigmaS1Tbl h163_st (A0.setP 0 1) 1 T 5 d170_l5 = true := checkDesubChildren_cons_of d171_ok d170_tl_ok
private def d172 : DesubTree := (DG 0 0)
private theorem d172_ok : checkDesubTree certSigmaS1Tbl h163_st ((A0.setP 0 1).setS 1 4) d172 = true := rfl
private def d170_l4 : List DesubTree := d172 :: d170_l5
private theorem d170_l4_ok : checkDesubChildren certSigmaS1Tbl h163_st (A0.setP 0 1) 1 T 4 d170_l4 = true := checkDesubChildren_cons_of d172_ok d170_l5_ok
private def d173 : DesubTree := (DG 0 0)
private theorem d173_ok : checkDesubTree certSigmaS1Tbl h163_st ((A0.setP 0 1).setS 1 3) d173 = true := rfl
private def d170_l3 : List DesubTree := d173 :: d170_l4
private theorem d170_l3_ok : checkDesubChildren certSigmaS1Tbl h163_st (A0.setP 0 1) 1 T 3 d170_l3 = true := checkDesubChildren_cons_of d173_ok d170_l4_ok
private def d174 : DesubTree := (DG 0 0)
private theorem d174_ok : checkDesubTree certSigmaS1Tbl h163_st ((A0.setP 0 1).setS 1 2) d174 = true := rfl
private def d170_l2 : List DesubTree := d174 :: d170_l3
private theorem d170_l2_ok : checkDesubChildren certSigmaS1Tbl h163_st (A0.setP 0 1) 1 T 2 d170_l2 = true := checkDesubChildren_cons_of d174_ok d170_l3_ok
private def d175 : DesubTree := (DG 0 0)
private theorem d175_ok : checkDesubTree certSigmaS1Tbl h163_st ((A0.setP 0 1).setS 1 1) d175 = true := rfl
private def d170_l1 : List DesubTree := d175 :: d170_l2
private theorem d170_l1_ok : checkDesubChildren certSigmaS1Tbl h163_st (A0.setP 0 1) 1 T 1 d170_l1 = true := checkDesubChildren_cons_of d175_ok d170_l2_ok
private def d176 : DesubTree := (DG 0 0)
private theorem d176_ok : checkDesubTree certSigmaS1Tbl h163_st ((A0.setP 0 1).setS 1 0) d176 = true := rfl
private def d170_l0 : List DesubTree := d176 :: d170_l1
private theorem d170_l0_ok : checkDesubChildren certSigmaS1Tbl h163_st (A0.setP 0 1) 1 T 0 d170_l0 = true := checkDesubChildren_cons_of d176_ok d170_l1_ok
private def d170 : DesubTree := BS 1 d170_l0
private theorem d170_ok : checkDesubTree certSigmaS1Tbl h163_st (A0.setP 0 1) d170 = true := checkDesubTree_branchS_of rfl d170_l0_ok
private def d164_l1 : List DesubTree := d170 :: d164_l2
private theorem d164_l1_ok : checkDesubChildren certSigmaS1Tbl h163_st A0 0 F 1 d164_l1 = true := checkDesubChildren_cons_of d170_ok d164_l2_ok
private def d177_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d177_tl_ok : checkDesubChildren certSigmaS1Tbl h163_st (A0.setP 0 0) 1 T 4 d177_tl = true := rfl
private def d178 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d178_ok : checkDesubTree certSigmaS1Tbl h163_st ((A0.setP 0 0).setS 1 3) d178 = true := rfl
private def d177_l3 : List DesubTree := d178 :: d177_tl
private theorem d177_l3_ok : checkDesubChildren certSigmaS1Tbl h163_st (A0.setP 0 0) 1 T 3 d177_l3 = true := checkDesubChildren_cons_of d178_ok d177_tl_ok
private def d179 : DesubTree := (DG 0 0)
private theorem d179_ok : checkDesubTree certSigmaS1Tbl h163_st ((A0.setP 0 0).setS 1 2) d179 = true := rfl
private def d177_l2 : List DesubTree := d179 :: d177_l3
private theorem d177_l2_ok : checkDesubChildren certSigmaS1Tbl h163_st (A0.setP 0 0) 1 T 2 d177_l2 = true := checkDesubChildren_cons_of d179_ok d177_l3_ok
private def d180 : DesubTree := (DG 0 0)
private theorem d180_ok : checkDesubTree certSigmaS1Tbl h163_st ((A0.setP 0 0).setS 1 1) d180 = true := rfl
private def d177_l1 : List DesubTree := d180 :: d177_l2
private theorem d177_l1_ok : checkDesubChildren certSigmaS1Tbl h163_st (A0.setP 0 0) 1 T 1 d177_l1 = true := checkDesubChildren_cons_of d180_ok d177_l2_ok
private def d181 : DesubTree := (DG 0 0)
private theorem d181_ok : checkDesubTree certSigmaS1Tbl h163_st ((A0.setP 0 0).setS 1 0) d181 = true := rfl
private def d177_l0 : List DesubTree := d181 :: d177_l1
private theorem d177_l0_ok : checkDesubChildren certSigmaS1Tbl h163_st (A0.setP 0 0) 1 T 0 d177_l0 = true := checkDesubChildren_cons_of d181_ok d177_l1_ok
private def d177 : DesubTree := BS 1 d177_l0
private theorem d177_ok : checkDesubTree certSigmaS1Tbl h163_st (A0.setP 0 0) d177 = true := checkDesubTree_branchS_of rfl d177_l0_ok
private def d164_l0 : List DesubTree := d177 :: d164_l1
private theorem d164_l0_ok : checkDesubChildren certSigmaS1Tbl h163_st A0 0 F 0 d164_l0 = true := checkDesubChildren_cons_of d177_ok d164_l1_ok
private def d164 : DesubTree := BP 0 d164_l0
private theorem d164_ok : checkDesubTree certSigmaS1Tbl h163_st A0 d164 = true := checkDesubTree_branchP_of rfl d164_l0_ok
private def h163 : HereWit := HD d164
private theorem h163_ok : checkHereWit certSigmaS1Tbl st_2067 3 [T,T,F,F] h163 = true := checkHereWit_deadDesub_of (st' := h163_st) rfl d164_ok
private def h183_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,T,F,F,T]] [] [F])] 7)
private def d184_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d184_tl_ok : checkDesubChildren certSigmaS1Tbl h183_st A0 0 F 7 d184_tl = true := rfl
private def d185 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d185_ok : checkDesubTree certSigmaS1Tbl h183_st (A0.setP 0 6) d185 = true := rfl
private def d184_l6 : List DesubTree := d185 :: d184_tl
private theorem d184_l6_ok : checkDesubChildren certSigmaS1Tbl h183_st A0 0 F 6 d184_l6 = true := checkDesubChildren_cons_of d185_ok d184_tl_ok
private def d186 : DesubTree := (DR 0)
private theorem d186_ok : checkDesubTree certSigmaS1Tbl h183_st (A0.setP 0 5) d186 = true := rfl
private def d184_l5 : List DesubTree := d186 :: d184_l6
private theorem d184_l5_ok : checkDesubChildren certSigmaS1Tbl h183_st A0 0 F 5 d184_l5 = true := checkDesubChildren_cons_of d186_ok d184_l6_ok
private def d187 : DesubTree := (DR 0)
private theorem d187_ok : checkDesubTree certSigmaS1Tbl h183_st (A0.setP 0 4) d187 = true := rfl
private def d184_l4 : List DesubTree := d187 :: d184_l5
private theorem d184_l4_ok : checkDesubChildren certSigmaS1Tbl h183_st A0 0 F 4 d184_l4 = true := checkDesubChildren_cons_of d187_ok d184_l5_ok
private def d188 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d188_ok : checkDesubTree certSigmaS1Tbl h183_st (A0.setP 0 3) d188 = true := rfl
private def d184_l3 : List DesubTree := d188 :: d184_l4
private theorem d184_l3_ok : checkDesubChildren certSigmaS1Tbl h183_st A0 0 F 3 d184_l3 = true := checkDesubChildren_cons_of d188_ok d184_l4_ok
private def d189 : DesubTree := (DR 0)
private theorem d189_ok : checkDesubTree certSigmaS1Tbl h183_st (A0.setP 0 2) d189 = true := rfl
private def d184_l2 : List DesubTree := d189 :: d184_l3
private theorem d184_l2_ok : checkDesubChildren certSigmaS1Tbl h183_st A0 0 F 2 d184_l2 = true := checkDesubChildren_cons_of d189_ok d184_l3_ok
private def d190_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d190_tl_ok : checkDesubChildren certSigmaS1Tbl h183_st (A0.setP 0 1) 1 T 6 d190_tl = true := rfl
private def d191 : DesubTree := (DG 0 0)
private theorem d191_ok : checkDesubTree certSigmaS1Tbl h183_st ((A0.setP 0 1).setS 1 5) d191 = true := rfl
private def d190_l5 : List DesubTree := d191 :: d190_tl
private theorem d190_l5_ok : checkDesubChildren certSigmaS1Tbl h183_st (A0.setP 0 1) 1 T 5 d190_l5 = true := checkDesubChildren_cons_of d191_ok d190_tl_ok
private def d192 : DesubTree := (DG 0 0)
private theorem d192_ok : checkDesubTree certSigmaS1Tbl h183_st ((A0.setP 0 1).setS 1 4) d192 = true := rfl
private def d190_l4 : List DesubTree := d192 :: d190_l5
private theorem d190_l4_ok : checkDesubChildren certSigmaS1Tbl h183_st (A0.setP 0 1) 1 T 4 d190_l4 = true := checkDesubChildren_cons_of d192_ok d190_l5_ok
private def d193 : DesubTree := (DG 0 0)
private theorem d193_ok : checkDesubTree certSigmaS1Tbl h183_st ((A0.setP 0 1).setS 1 3) d193 = true := rfl
private def d190_l3 : List DesubTree := d193 :: d190_l4
private theorem d190_l3_ok : checkDesubChildren certSigmaS1Tbl h183_st (A0.setP 0 1) 1 T 3 d190_l3 = true := checkDesubChildren_cons_of d193_ok d190_l4_ok
private def d194 : DesubTree := (DG 0 0)
private theorem d194_ok : checkDesubTree certSigmaS1Tbl h183_st ((A0.setP 0 1).setS 1 2) d194 = true := rfl
private def d190_l2 : List DesubTree := d194 :: d190_l3
private theorem d190_l2_ok : checkDesubChildren certSigmaS1Tbl h183_st (A0.setP 0 1) 1 T 2 d190_l2 = true := checkDesubChildren_cons_of d194_ok d190_l3_ok
private def d195 : DesubTree := (DG 0 0)
private theorem d195_ok : checkDesubTree certSigmaS1Tbl h183_st ((A0.setP 0 1).setS 1 1) d195 = true := rfl
private def d190_l1 : List DesubTree := d195 :: d190_l2
private theorem d190_l1_ok : checkDesubChildren certSigmaS1Tbl h183_st (A0.setP 0 1) 1 T 1 d190_l1 = true := checkDesubChildren_cons_of d195_ok d190_l2_ok
private def d196 : DesubTree := (DG 0 0)
private theorem d196_ok : checkDesubTree certSigmaS1Tbl h183_st ((A0.setP 0 1).setS 1 0) d196 = true := rfl
private def d190_l0 : List DesubTree := d196 :: d190_l1
private theorem d190_l0_ok : checkDesubChildren certSigmaS1Tbl h183_st (A0.setP 0 1) 1 T 0 d190_l0 = true := checkDesubChildren_cons_of d196_ok d190_l1_ok
private def d190 : DesubTree := BS 1 d190_l0
private theorem d190_ok : checkDesubTree certSigmaS1Tbl h183_st (A0.setP 0 1) d190 = true := checkDesubTree_branchS_of rfl d190_l0_ok
private def d184_l1 : List DesubTree := d190 :: d184_l2
private theorem d184_l1_ok : checkDesubChildren certSigmaS1Tbl h183_st A0 0 F 1 d184_l1 = true := checkDesubChildren_cons_of d190_ok d184_l2_ok
private def d197_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d197_tl_ok : checkDesubChildren certSigmaS1Tbl h183_st (A0.setP 0 0) 1 T 4 d197_tl = true := rfl
private def d198 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d198_ok : checkDesubTree certSigmaS1Tbl h183_st ((A0.setP 0 0).setS 1 3) d198 = true := rfl
private def d197_l3 : List DesubTree := d198 :: d197_tl
private theorem d197_l3_ok : checkDesubChildren certSigmaS1Tbl h183_st (A0.setP 0 0) 1 T 3 d197_l3 = true := checkDesubChildren_cons_of d198_ok d197_tl_ok
private def d199 : DesubTree := (DG 0 0)
private theorem d199_ok : checkDesubTree certSigmaS1Tbl h183_st ((A0.setP 0 0).setS 1 2) d199 = true := rfl
private def d197_l2 : List DesubTree := d199 :: d197_l3
private theorem d197_l2_ok : checkDesubChildren certSigmaS1Tbl h183_st (A0.setP 0 0) 1 T 2 d197_l2 = true := checkDesubChildren_cons_of d199_ok d197_l3_ok
private def d200 : DesubTree := (DG 0 0)
private theorem d200_ok : checkDesubTree certSigmaS1Tbl h183_st ((A0.setP 0 0).setS 1 1) d200 = true := rfl
private def d197_l1 : List DesubTree := d200 :: d197_l2
private theorem d197_l1_ok : checkDesubChildren certSigmaS1Tbl h183_st (A0.setP 0 0) 1 T 1 d197_l1 = true := checkDesubChildren_cons_of d200_ok d197_l2_ok
private def d201 : DesubTree := (DG 0 0)
private theorem d201_ok : checkDesubTree certSigmaS1Tbl h183_st ((A0.setP 0 0).setS 1 0) d201 = true := rfl
private def d197_l0 : List DesubTree := d201 :: d197_l1
private theorem d197_l0_ok : checkDesubChildren certSigmaS1Tbl h183_st (A0.setP 0 0) 1 T 0 d197_l0 = true := checkDesubChildren_cons_of d201_ok d197_l1_ok
private def d197 : DesubTree := BS 1 d197_l0
private theorem d197_ok : checkDesubTree certSigmaS1Tbl h183_st (A0.setP 0 0) d197 = true := checkDesubTree_branchS_of rfl d197_l0_ok
private def d184_l0 : List DesubTree := d197 :: d184_l1
private theorem d184_l0_ok : checkDesubChildren certSigmaS1Tbl h183_st A0 0 F 0 d184_l0 = true := checkDesubChildren_cons_of d197_ok d184_l1_ok
private def d184 : DesubTree := BP 0 d184_l0
private theorem d184_ok : checkDesubTree certSigmaS1Tbl h183_st A0 d184 = true := checkDesubTree_branchP_of rfl d184_l0_ok
private def h183 : HereWit := HD d184
private theorem h183_ok : checkHereWit certSigmaS1Tbl st_2067 3 [F,T,T,F,F] h183 = true := checkHereWit_deadDesub_of (st' := h183_st) rfl d184_ok
private def h203 : HereWit := (DF 2)
private theorem h203_ok : checkHereWit certSigmaS1Tbl st_2067 3 [F,F,T,T,F,F] h203 = true := rfl
private def t204 : ShortTree := PF
private theorem t204_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,F,F,T,T,F,F] t204 = true := rfl
private def h206_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,T,F,F,T]] [] [F])] 7)
private def d207_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d207_tl_ok : checkDesubChildren certSigmaS1Tbl h206_st A0 0 F 7 d207_tl = true := rfl
private def d208 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d208_ok : checkDesubTree certSigmaS1Tbl h206_st (A0.setP 0 6) d208 = true := rfl
private def d207_l6 : List DesubTree := d208 :: d207_tl
private theorem d207_l6_ok : checkDesubChildren certSigmaS1Tbl h206_st A0 0 F 6 d207_l6 = true := checkDesubChildren_cons_of d208_ok d207_tl_ok
private def d209 : DesubTree := (DR 0)
private theorem d209_ok : checkDesubTree certSigmaS1Tbl h206_st (A0.setP 0 5) d209 = true := rfl
private def d207_l5 : List DesubTree := d209 :: d207_l6
private theorem d207_l5_ok : checkDesubChildren certSigmaS1Tbl h206_st A0 0 F 5 d207_l5 = true := checkDesubChildren_cons_of d209_ok d207_l6_ok
private def d210 : DesubTree := (DR 0)
private theorem d210_ok : checkDesubTree certSigmaS1Tbl h206_st (A0.setP 0 4) d210 = true := rfl
private def d207_l4 : List DesubTree := d210 :: d207_l5
private theorem d207_l4_ok : checkDesubChildren certSigmaS1Tbl h206_st A0 0 F 4 d207_l4 = true := checkDesubChildren_cons_of d210_ok d207_l5_ok
private def d211 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d211_ok : checkDesubTree certSigmaS1Tbl h206_st (A0.setP 0 3) d211 = true := rfl
private def d207_l3 : List DesubTree := d211 :: d207_l4
private theorem d207_l3_ok : checkDesubChildren certSigmaS1Tbl h206_st A0 0 F 3 d207_l3 = true := checkDesubChildren_cons_of d211_ok d207_l4_ok
private def d212 : DesubTree := (DR 0)
private theorem d212_ok : checkDesubTree certSigmaS1Tbl h206_st (A0.setP 0 2) d212 = true := rfl
private def d207_l2 : List DesubTree := d212 :: d207_l3
private theorem d207_l2_ok : checkDesubChildren certSigmaS1Tbl h206_st A0 0 F 2 d207_l2 = true := checkDesubChildren_cons_of d212_ok d207_l3_ok
private def d213_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d213_tl_ok : checkDesubChildren certSigmaS1Tbl h206_st (A0.setP 0 1) 1 T 6 d213_tl = true := rfl
private def d214 : DesubTree := (DG 0 0)
private theorem d214_ok : checkDesubTree certSigmaS1Tbl h206_st ((A0.setP 0 1).setS 1 5) d214 = true := rfl
private def d213_l5 : List DesubTree := d214 :: d213_tl
private theorem d213_l5_ok : checkDesubChildren certSigmaS1Tbl h206_st (A0.setP 0 1) 1 T 5 d213_l5 = true := checkDesubChildren_cons_of d214_ok d213_tl_ok
private def d215 : DesubTree := (DG 0 0)
private theorem d215_ok : checkDesubTree certSigmaS1Tbl h206_st ((A0.setP 0 1).setS 1 4) d215 = true := rfl
private def d213_l4 : List DesubTree := d215 :: d213_l5
private theorem d213_l4_ok : checkDesubChildren certSigmaS1Tbl h206_st (A0.setP 0 1) 1 T 4 d213_l4 = true := checkDesubChildren_cons_of d215_ok d213_l5_ok
private def d216 : DesubTree := (DG 0 0)
private theorem d216_ok : checkDesubTree certSigmaS1Tbl h206_st ((A0.setP 0 1).setS 1 3) d216 = true := rfl
private def d213_l3 : List DesubTree := d216 :: d213_l4
private theorem d213_l3_ok : checkDesubChildren certSigmaS1Tbl h206_st (A0.setP 0 1) 1 T 3 d213_l3 = true := checkDesubChildren_cons_of d216_ok d213_l4_ok
private def d217 : DesubTree := (DG 0 0)
private theorem d217_ok : checkDesubTree certSigmaS1Tbl h206_st ((A0.setP 0 1).setS 1 2) d217 = true := rfl
private def d213_l2 : List DesubTree := d217 :: d213_l3
private theorem d213_l2_ok : checkDesubChildren certSigmaS1Tbl h206_st (A0.setP 0 1) 1 T 2 d213_l2 = true := checkDesubChildren_cons_of d217_ok d213_l3_ok
private def d218 : DesubTree := (DG 0 0)
private theorem d218_ok : checkDesubTree certSigmaS1Tbl h206_st ((A0.setP 0 1).setS 1 1) d218 = true := rfl
private def d213_l1 : List DesubTree := d218 :: d213_l2
private theorem d213_l1_ok : checkDesubChildren certSigmaS1Tbl h206_st (A0.setP 0 1) 1 T 1 d213_l1 = true := checkDesubChildren_cons_of d218_ok d213_l2_ok
private def d219 : DesubTree := (DG 0 0)
private theorem d219_ok : checkDesubTree certSigmaS1Tbl h206_st ((A0.setP 0 1).setS 1 0) d219 = true := rfl
private def d213_l0 : List DesubTree := d219 :: d213_l1
private theorem d213_l0_ok : checkDesubChildren certSigmaS1Tbl h206_st (A0.setP 0 1) 1 T 0 d213_l0 = true := checkDesubChildren_cons_of d219_ok d213_l1_ok
private def d213 : DesubTree := BS 1 d213_l0
private theorem d213_ok : checkDesubTree certSigmaS1Tbl h206_st (A0.setP 0 1) d213 = true := checkDesubTree_branchS_of rfl d213_l0_ok
private def d207_l1 : List DesubTree := d213 :: d207_l2
private theorem d207_l1_ok : checkDesubChildren certSigmaS1Tbl h206_st A0 0 F 1 d207_l1 = true := checkDesubChildren_cons_of d213_ok d207_l2_ok
private def d220_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d220_tl_ok : checkDesubChildren certSigmaS1Tbl h206_st (A0.setP 0 0) 1 T 4 d220_tl = true := rfl
private def d221 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d221_ok : checkDesubTree certSigmaS1Tbl h206_st ((A0.setP 0 0).setS 1 3) d221 = true := rfl
private def d220_l3 : List DesubTree := d221 :: d220_tl
private theorem d220_l3_ok : checkDesubChildren certSigmaS1Tbl h206_st (A0.setP 0 0) 1 T 3 d220_l3 = true := checkDesubChildren_cons_of d221_ok d220_tl_ok
private def d222 : DesubTree := (DG 0 0)
private theorem d222_ok : checkDesubTree certSigmaS1Tbl h206_st ((A0.setP 0 0).setS 1 2) d222 = true := rfl
private def d220_l2 : List DesubTree := d222 :: d220_l3
private theorem d220_l2_ok : checkDesubChildren certSigmaS1Tbl h206_st (A0.setP 0 0) 1 T 2 d220_l2 = true := checkDesubChildren_cons_of d222_ok d220_l3_ok
private def d223 : DesubTree := (DG 0 0)
private theorem d223_ok : checkDesubTree certSigmaS1Tbl h206_st ((A0.setP 0 0).setS 1 1) d223 = true := rfl
private def d220_l1 : List DesubTree := d223 :: d220_l2
private theorem d220_l1_ok : checkDesubChildren certSigmaS1Tbl h206_st (A0.setP 0 0) 1 T 1 d220_l1 = true := checkDesubChildren_cons_of d223_ok d220_l2_ok
private def d224 : DesubTree := (DG 0 0)
private theorem d224_ok : checkDesubTree certSigmaS1Tbl h206_st ((A0.setP 0 0).setS 1 0) d224 = true := rfl
private def d220_l0 : List DesubTree := d224 :: d220_l1
private theorem d220_l0_ok : checkDesubChildren certSigmaS1Tbl h206_st (A0.setP 0 0) 1 T 0 d220_l0 = true := checkDesubChildren_cons_of d224_ok d220_l1_ok
private def d220 : DesubTree := BS 1 d220_l0
private theorem d220_ok : checkDesubTree certSigmaS1Tbl h206_st (A0.setP 0 0) d220 = true := checkDesubTree_branchS_of rfl d220_l0_ok
private def d207_l0 : List DesubTree := d220 :: d207_l1
private theorem d207_l0_ok : checkDesubChildren certSigmaS1Tbl h206_st A0 0 F 0 d207_l0 = true := checkDesubChildren_cons_of d220_ok d207_l1_ok
private def d207 : DesubTree := BP 0 d207_l0
private theorem d207_ok : checkDesubTree certSigmaS1Tbl h206_st A0 d207 = true := checkDesubTree_branchP_of rfl d207_l0_ok
private def h206 : HereWit := HD d207
private theorem h206_ok : checkHereWit certSigmaS1Tbl st_2067 3 [T,F,F,T,T,F,F] h206 = true := checkHereWit_deadDesub_of (st' := h206_st) rfl d207_ok
private def h226_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,F,F,T,T,F,F,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,F,T,T,F,F,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,F,T,T,F,F,T]] [] [F])] 7)
private def d227_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d227_tl_ok : checkDesubChildren certSigmaS1Tbl h226_st A0 0 F 7 d227_tl = true := rfl
private def d228 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d228_ok : checkDesubTree certSigmaS1Tbl h226_st (A0.setP 0 6) d228 = true := rfl
private def d227_l6 : List DesubTree := d228 :: d227_tl
private theorem d227_l6_ok : checkDesubChildren certSigmaS1Tbl h226_st A0 0 F 6 d227_l6 = true := checkDesubChildren_cons_of d228_ok d227_tl_ok
private def d229 : DesubTree := (DR 0)
private theorem d229_ok : checkDesubTree certSigmaS1Tbl h226_st (A0.setP 0 5) d229 = true := rfl
private def d227_l5 : List DesubTree := d229 :: d227_l6
private theorem d227_l5_ok : checkDesubChildren certSigmaS1Tbl h226_st A0 0 F 5 d227_l5 = true := checkDesubChildren_cons_of d229_ok d227_l6_ok
private def d230 : DesubTree := (DR 0)
private theorem d230_ok : checkDesubTree certSigmaS1Tbl h226_st (A0.setP 0 4) d230 = true := rfl
private def d227_l4 : List DesubTree := d230 :: d227_l5
private theorem d227_l4_ok : checkDesubChildren certSigmaS1Tbl h226_st A0 0 F 4 d227_l4 = true := checkDesubChildren_cons_of d230_ok d227_l5_ok
private def d231 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d231_ok : checkDesubTree certSigmaS1Tbl h226_st (A0.setP 0 3) d231 = true := rfl
private def d227_l3 : List DesubTree := d231 :: d227_l4
private theorem d227_l3_ok : checkDesubChildren certSigmaS1Tbl h226_st A0 0 F 3 d227_l3 = true := checkDesubChildren_cons_of d231_ok d227_l4_ok
private def d232 : DesubTree := (DR 0)
private theorem d232_ok : checkDesubTree certSigmaS1Tbl h226_st (A0.setP 0 2) d232 = true := rfl
private def d227_l2 : List DesubTree := d232 :: d227_l3
private theorem d227_l2_ok : checkDesubChildren certSigmaS1Tbl h226_st A0 0 F 2 d227_l2 = true := checkDesubChildren_cons_of d232_ok d227_l3_ok
private def d233_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d233_tl_ok : checkDesubChildren certSigmaS1Tbl h226_st (A0.setP 0 1) 1 T 6 d233_tl = true := rfl
private def d234 : DesubTree := (DG 0 0)
private theorem d234_ok : checkDesubTree certSigmaS1Tbl h226_st ((A0.setP 0 1).setS 1 5) d234 = true := rfl
private def d233_l5 : List DesubTree := d234 :: d233_tl
private theorem d233_l5_ok : checkDesubChildren certSigmaS1Tbl h226_st (A0.setP 0 1) 1 T 5 d233_l5 = true := checkDesubChildren_cons_of d234_ok d233_tl_ok
private def d235 : DesubTree := (DG 0 0)
private theorem d235_ok : checkDesubTree certSigmaS1Tbl h226_st ((A0.setP 0 1).setS 1 4) d235 = true := rfl
private def d233_l4 : List DesubTree := d235 :: d233_l5
private theorem d233_l4_ok : checkDesubChildren certSigmaS1Tbl h226_st (A0.setP 0 1) 1 T 4 d233_l4 = true := checkDesubChildren_cons_of d235_ok d233_l5_ok
private def d236 : DesubTree := (DG 0 0)
private theorem d236_ok : checkDesubTree certSigmaS1Tbl h226_st ((A0.setP 0 1).setS 1 3) d236 = true := rfl
private def d233_l3 : List DesubTree := d236 :: d233_l4
private theorem d233_l3_ok : checkDesubChildren certSigmaS1Tbl h226_st (A0.setP 0 1) 1 T 3 d233_l3 = true := checkDesubChildren_cons_of d236_ok d233_l4_ok
private def d237 : DesubTree := (DG 0 0)
private theorem d237_ok : checkDesubTree certSigmaS1Tbl h226_st ((A0.setP 0 1).setS 1 2) d237 = true := rfl
private def d233_l2 : List DesubTree := d237 :: d233_l3
private theorem d233_l2_ok : checkDesubChildren certSigmaS1Tbl h226_st (A0.setP 0 1) 1 T 2 d233_l2 = true := checkDesubChildren_cons_of d237_ok d233_l3_ok
private def d238 : DesubTree := (DG 0 0)
private theorem d238_ok : checkDesubTree certSigmaS1Tbl h226_st ((A0.setP 0 1).setS 1 1) d238 = true := rfl
private def d233_l1 : List DesubTree := d238 :: d233_l2
private theorem d233_l1_ok : checkDesubChildren certSigmaS1Tbl h226_st (A0.setP 0 1) 1 T 1 d233_l1 = true := checkDesubChildren_cons_of d238_ok d233_l2_ok
private def d239 : DesubTree := (DG 0 0)
private theorem d239_ok : checkDesubTree certSigmaS1Tbl h226_st ((A0.setP 0 1).setS 1 0) d239 = true := rfl
private def d233_l0 : List DesubTree := d239 :: d233_l1
private theorem d233_l0_ok : checkDesubChildren certSigmaS1Tbl h226_st (A0.setP 0 1) 1 T 0 d233_l0 = true := checkDesubChildren_cons_of d239_ok d233_l1_ok
private def d233 : DesubTree := BS 1 d233_l0
private theorem d233_ok : checkDesubTree certSigmaS1Tbl h226_st (A0.setP 0 1) d233 = true := checkDesubTree_branchS_of rfl d233_l0_ok
private def d227_l1 : List DesubTree := d233 :: d227_l2
private theorem d227_l1_ok : checkDesubChildren certSigmaS1Tbl h226_st A0 0 F 1 d227_l1 = true := checkDesubChildren_cons_of d233_ok d227_l2_ok
private def d240_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d240_tl_ok : checkDesubChildren certSigmaS1Tbl h226_st (A0.setP 0 0) 1 T 4 d240_tl = true := rfl
private def d241 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d241_ok : checkDesubTree certSigmaS1Tbl h226_st ((A0.setP 0 0).setS 1 3) d241 = true := rfl
private def d240_l3 : List DesubTree := d241 :: d240_tl
private theorem d240_l3_ok : checkDesubChildren certSigmaS1Tbl h226_st (A0.setP 0 0) 1 T 3 d240_l3 = true := checkDesubChildren_cons_of d241_ok d240_tl_ok
private def d242 : DesubTree := (DG 0 0)
private theorem d242_ok : checkDesubTree certSigmaS1Tbl h226_st ((A0.setP 0 0).setS 1 2) d242 = true := rfl
private def d240_l2 : List DesubTree := d242 :: d240_l3
private theorem d240_l2_ok : checkDesubChildren certSigmaS1Tbl h226_st (A0.setP 0 0) 1 T 2 d240_l2 = true := checkDesubChildren_cons_of d242_ok d240_l3_ok
private def d243 : DesubTree := (DG 0 0)
private theorem d243_ok : checkDesubTree certSigmaS1Tbl h226_st ((A0.setP 0 0).setS 1 1) d243 = true := rfl
private def d240_l1 : List DesubTree := d243 :: d240_l2
private theorem d240_l1_ok : checkDesubChildren certSigmaS1Tbl h226_st (A0.setP 0 0) 1 T 1 d240_l1 = true := checkDesubChildren_cons_of d243_ok d240_l2_ok
private def d244 : DesubTree := (DG 0 0)
private theorem d244_ok : checkDesubTree certSigmaS1Tbl h226_st ((A0.setP 0 0).setS 1 0) d244 = true := rfl
private def d240_l0 : List DesubTree := d244 :: d240_l1
private theorem d240_l0_ok : checkDesubChildren certSigmaS1Tbl h226_st (A0.setP 0 0) 1 T 0 d240_l0 = true := checkDesubChildren_cons_of d244_ok d240_l1_ok
private def d240 : DesubTree := BS 1 d240_l0
private theorem d240_ok : checkDesubTree certSigmaS1Tbl h226_st (A0.setP 0 0) d240 = true := checkDesubTree_branchS_of rfl d240_l0_ok
private def d227_l0 : List DesubTree := d240 :: d227_l1
private theorem d227_l0_ok : checkDesubChildren certSigmaS1Tbl h226_st A0 0 F 0 d227_l0 = true := checkDesubChildren_cons_of d240_ok d227_l1_ok
private def d227 : DesubTree := BP 0 d227_l0
private theorem d227_ok : checkDesubTree certSigmaS1Tbl h226_st A0 d227 = true := checkDesubTree_branchP_of rfl d227_l0_ok
private def h226 : HereWit := HD d227
private theorem h226_ok : checkHereWit certSigmaS1Tbl st_2067 3 [F,T,F,F,T,T,F,F] h226 = true := checkHereWit_deadDesub_of (st' := h226_st) rfl d227_ok
private def h246 : HereWit := (DF 2)
private theorem h246_ok : checkHereWit certSigmaS1Tbl st_2067 3 [F,F,T,F,F,T,T,F,F] h246 = true := rfl
private def t247 : ShortTree := PF
private theorem t247_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,F,F,T,F,F,T,T,F,F] t247 = true := rfl
private def h249 : HereWit := (DF 2)
private theorem h249_ok : checkHereWit certSigmaS1Tbl st_2067 3 [T,F,F,T,F,F,T,T,F,F] h249 = true := rfl
private def t250 : ShortTree := PF
private theorem t250_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,T,F,F,T,F,F,T,T,F,F] t250 = true := rfl
private def h252_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,T,F,F,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,T,F,F,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,F,F,T,T,F,F,T]] [] [F])] 7)
private def d253_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d253_tl_ok : checkDesubChildren certSigmaS1Tbl h252_st A0 0 F 7 d253_tl = true := rfl
private def d254 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d254_ok : checkDesubTree certSigmaS1Tbl h252_st (A0.setP 0 6) d254 = true := rfl
private def d253_l6 : List DesubTree := d254 :: d253_tl
private theorem d253_l6_ok : checkDesubChildren certSigmaS1Tbl h252_st A0 0 F 6 d253_l6 = true := checkDesubChildren_cons_of d254_ok d253_tl_ok
private def d255 : DesubTree := (DR 0)
private theorem d255_ok : checkDesubTree certSigmaS1Tbl h252_st (A0.setP 0 5) d255 = true := rfl
private def d253_l5 : List DesubTree := d255 :: d253_l6
private theorem d253_l5_ok : checkDesubChildren certSigmaS1Tbl h252_st A0 0 F 5 d253_l5 = true := checkDesubChildren_cons_of d255_ok d253_l6_ok
private def d256 : DesubTree := (DR 0)
private theorem d256_ok : checkDesubTree certSigmaS1Tbl h252_st (A0.setP 0 4) d256 = true := rfl
private def d253_l4 : List DesubTree := d256 :: d253_l5
private theorem d253_l4_ok : checkDesubChildren certSigmaS1Tbl h252_st A0 0 F 4 d253_l4 = true := checkDesubChildren_cons_of d256_ok d253_l5_ok
private def d257 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d257_ok : checkDesubTree certSigmaS1Tbl h252_st (A0.setP 0 3) d257 = true := rfl
private def d253_l3 : List DesubTree := d257 :: d253_l4
private theorem d253_l3_ok : checkDesubChildren certSigmaS1Tbl h252_st A0 0 F 3 d253_l3 = true := checkDesubChildren_cons_of d257_ok d253_l4_ok
private def d258 : DesubTree := (DR 0)
private theorem d258_ok : checkDesubTree certSigmaS1Tbl h252_st (A0.setP 0 2) d258 = true := rfl
private def d253_l2 : List DesubTree := d258 :: d253_l3
private theorem d253_l2_ok : checkDesubChildren certSigmaS1Tbl h252_st A0 0 F 2 d253_l2 = true := checkDesubChildren_cons_of d258_ok d253_l3_ok
private def d259_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d259_tl_ok : checkDesubChildren certSigmaS1Tbl h252_st (A0.setP 0 1) 1 T 6 d259_tl = true := rfl
private def d260 : DesubTree := (DG 0 0)
private theorem d260_ok : checkDesubTree certSigmaS1Tbl h252_st ((A0.setP 0 1).setS 1 5) d260 = true := rfl
private def d259_l5 : List DesubTree := d260 :: d259_tl
private theorem d259_l5_ok : checkDesubChildren certSigmaS1Tbl h252_st (A0.setP 0 1) 1 T 5 d259_l5 = true := checkDesubChildren_cons_of d260_ok d259_tl_ok
private def d261 : DesubTree := (DG 0 0)
private theorem d261_ok : checkDesubTree certSigmaS1Tbl h252_st ((A0.setP 0 1).setS 1 4) d261 = true := rfl
private def d259_l4 : List DesubTree := d261 :: d259_l5
private theorem d259_l4_ok : checkDesubChildren certSigmaS1Tbl h252_st (A0.setP 0 1) 1 T 4 d259_l4 = true := checkDesubChildren_cons_of d261_ok d259_l5_ok
private def d262 : DesubTree := (DG 0 0)
private theorem d262_ok : checkDesubTree certSigmaS1Tbl h252_st ((A0.setP 0 1).setS 1 3) d262 = true := rfl
private def d259_l3 : List DesubTree := d262 :: d259_l4
private theorem d259_l3_ok : checkDesubChildren certSigmaS1Tbl h252_st (A0.setP 0 1) 1 T 3 d259_l3 = true := checkDesubChildren_cons_of d262_ok d259_l4_ok
private def d263 : DesubTree := (DG 0 0)
private theorem d263_ok : checkDesubTree certSigmaS1Tbl h252_st ((A0.setP 0 1).setS 1 2) d263 = true := rfl
private def d259_l2 : List DesubTree := d263 :: d259_l3
private theorem d259_l2_ok : checkDesubChildren certSigmaS1Tbl h252_st (A0.setP 0 1) 1 T 2 d259_l2 = true := checkDesubChildren_cons_of d263_ok d259_l3_ok
private def d264 : DesubTree := (DG 0 0)
private theorem d264_ok : checkDesubTree certSigmaS1Tbl h252_st ((A0.setP 0 1).setS 1 1) d264 = true := rfl
private def d259_l1 : List DesubTree := d264 :: d259_l2
private theorem d259_l1_ok : checkDesubChildren certSigmaS1Tbl h252_st (A0.setP 0 1) 1 T 1 d259_l1 = true := checkDesubChildren_cons_of d264_ok d259_l2_ok
private def d265 : DesubTree := (DG 0 0)
private theorem d265_ok : checkDesubTree certSigmaS1Tbl h252_st ((A0.setP 0 1).setS 1 0) d265 = true := rfl
private def d259_l0 : List DesubTree := d265 :: d259_l1
private theorem d259_l0_ok : checkDesubChildren certSigmaS1Tbl h252_st (A0.setP 0 1) 1 T 0 d259_l0 = true := checkDesubChildren_cons_of d265_ok d259_l1_ok
private def d259 : DesubTree := BS 1 d259_l0
private theorem d259_ok : checkDesubTree certSigmaS1Tbl h252_st (A0.setP 0 1) d259 = true := checkDesubTree_branchS_of rfl d259_l0_ok
private def d253_l1 : List DesubTree := d259 :: d253_l2
private theorem d253_l1_ok : checkDesubChildren certSigmaS1Tbl h252_st A0 0 F 1 d253_l1 = true := checkDesubChildren_cons_of d259_ok d253_l2_ok
private def d266_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d266_tl_ok : checkDesubChildren certSigmaS1Tbl h252_st (A0.setP 0 0) 1 T 4 d266_tl = true := rfl
private def d267 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d267_ok : checkDesubTree certSigmaS1Tbl h252_st ((A0.setP 0 0).setS 1 3) d267 = true := rfl
private def d266_l3 : List DesubTree := d267 :: d266_tl
private theorem d266_l3_ok : checkDesubChildren certSigmaS1Tbl h252_st (A0.setP 0 0) 1 T 3 d266_l3 = true := checkDesubChildren_cons_of d267_ok d266_tl_ok
private def d268 : DesubTree := (DG 0 0)
private theorem d268_ok : checkDesubTree certSigmaS1Tbl h252_st ((A0.setP 0 0).setS 1 2) d268 = true := rfl
private def d266_l2 : List DesubTree := d268 :: d266_l3
private theorem d266_l2_ok : checkDesubChildren certSigmaS1Tbl h252_st (A0.setP 0 0) 1 T 2 d266_l2 = true := checkDesubChildren_cons_of d268_ok d266_l3_ok
private def d269 : DesubTree := (DG 0 0)
private theorem d269_ok : checkDesubTree certSigmaS1Tbl h252_st ((A0.setP 0 0).setS 1 1) d269 = true := rfl
private def d266_l1 : List DesubTree := d269 :: d266_l2
private theorem d266_l1_ok : checkDesubChildren certSigmaS1Tbl h252_st (A0.setP 0 0) 1 T 1 d266_l1 = true := checkDesubChildren_cons_of d269_ok d266_l2_ok
private def d270 : DesubTree := (DG 0 0)
private theorem d270_ok : checkDesubTree certSigmaS1Tbl h252_st ((A0.setP 0 0).setS 1 0) d270 = true := rfl
private def d266_l0 : List DesubTree := d270 :: d266_l1
private theorem d266_l0_ok : checkDesubChildren certSigmaS1Tbl h252_st (A0.setP 0 0) 1 T 0 d266_l0 = true := checkDesubChildren_cons_of d270_ok d266_l1_ok
private def d266 : DesubTree := BS 1 d266_l0
private theorem d266_ok : checkDesubTree certSigmaS1Tbl h252_st (A0.setP 0 0) d266 = true := checkDesubTree_branchS_of rfl d266_l0_ok
private def d253_l0 : List DesubTree := d266 :: d253_l1
private theorem d253_l0_ok : checkDesubChildren certSigmaS1Tbl h252_st A0 0 F 0 d253_l0 = true := checkDesubChildren_cons_of d266_ok d253_l1_ok
private def d253 : DesubTree := BP 0 d253_l0
private theorem d253_ok : checkDesubTree certSigmaS1Tbl h252_st A0 d253 = true := checkDesubTree_branchP_of rfl d253_l0_ok
private def h252 : HereWit := HD d253
private theorem h252_ok : checkHereWit certSigmaS1Tbl st_2067 3 [T,T,F,F,T,F,F,T,T,F,F] h252 = true := checkHereWit_deadDesub_of (st' := h252_st) rfl d253_ok
private def h272_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,T,F,F,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,T,F,F,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,T,F,F,T,F,F,T,T,F,F,T]] [] [F])] 7)
private def d273_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d273_tl_ok : checkDesubChildren certSigmaS1Tbl h272_st A0 0 F 7 d273_tl = true := rfl
private def d274 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d274_ok : checkDesubTree certSigmaS1Tbl h272_st (A0.setP 0 6) d274 = true := rfl
private def d273_l6 : List DesubTree := d274 :: d273_tl
private theorem d273_l6_ok : checkDesubChildren certSigmaS1Tbl h272_st A0 0 F 6 d273_l6 = true := checkDesubChildren_cons_of d274_ok d273_tl_ok
private def d275 : DesubTree := (DR 0)
private theorem d275_ok : checkDesubTree certSigmaS1Tbl h272_st (A0.setP 0 5) d275 = true := rfl
private def d273_l5 : List DesubTree := d275 :: d273_l6
private theorem d273_l5_ok : checkDesubChildren certSigmaS1Tbl h272_st A0 0 F 5 d273_l5 = true := checkDesubChildren_cons_of d275_ok d273_l6_ok
private def d276 : DesubTree := (DR 0)
private theorem d276_ok : checkDesubTree certSigmaS1Tbl h272_st (A0.setP 0 4) d276 = true := rfl
private def d273_l4 : List DesubTree := d276 :: d273_l5
private theorem d273_l4_ok : checkDesubChildren certSigmaS1Tbl h272_st A0 0 F 4 d273_l4 = true := checkDesubChildren_cons_of d276_ok d273_l5_ok
private def d277 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d277_ok : checkDesubTree certSigmaS1Tbl h272_st (A0.setP 0 3) d277 = true := rfl
private def d273_l3 : List DesubTree := d277 :: d273_l4
private theorem d273_l3_ok : checkDesubChildren certSigmaS1Tbl h272_st A0 0 F 3 d273_l3 = true := checkDesubChildren_cons_of d277_ok d273_l4_ok
private def d278 : DesubTree := (DR 0)
private theorem d278_ok : checkDesubTree certSigmaS1Tbl h272_st (A0.setP 0 2) d278 = true := rfl
private def d273_l2 : List DesubTree := d278 :: d273_l3
private theorem d273_l2_ok : checkDesubChildren certSigmaS1Tbl h272_st A0 0 F 2 d273_l2 = true := checkDesubChildren_cons_of d278_ok d273_l3_ok
private def d279_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d279_tl_ok : checkDesubChildren certSigmaS1Tbl h272_st (A0.setP 0 1) 1 T 6 d279_tl = true := rfl
private def d280 : DesubTree := (DG 0 0)
private theorem d280_ok : checkDesubTree certSigmaS1Tbl h272_st ((A0.setP 0 1).setS 1 5) d280 = true := rfl
private def d279_l5 : List DesubTree := d280 :: d279_tl
private theorem d279_l5_ok : checkDesubChildren certSigmaS1Tbl h272_st (A0.setP 0 1) 1 T 5 d279_l5 = true := checkDesubChildren_cons_of d280_ok d279_tl_ok
private def d281 : DesubTree := (DG 0 0)
private theorem d281_ok : checkDesubTree certSigmaS1Tbl h272_st ((A0.setP 0 1).setS 1 4) d281 = true := rfl
private def d279_l4 : List DesubTree := d281 :: d279_l5
private theorem d279_l4_ok : checkDesubChildren certSigmaS1Tbl h272_st (A0.setP 0 1) 1 T 4 d279_l4 = true := checkDesubChildren_cons_of d281_ok d279_l5_ok
private def d282 : DesubTree := (DG 0 0)
private theorem d282_ok : checkDesubTree certSigmaS1Tbl h272_st ((A0.setP 0 1).setS 1 3) d282 = true := rfl
private def d279_l3 : List DesubTree := d282 :: d279_l4
private theorem d279_l3_ok : checkDesubChildren certSigmaS1Tbl h272_st (A0.setP 0 1) 1 T 3 d279_l3 = true := checkDesubChildren_cons_of d282_ok d279_l4_ok
private def d283 : DesubTree := (DG 0 0)
private theorem d283_ok : checkDesubTree certSigmaS1Tbl h272_st ((A0.setP 0 1).setS 1 2) d283 = true := rfl
private def d279_l2 : List DesubTree := d283 :: d279_l3
private theorem d279_l2_ok : checkDesubChildren certSigmaS1Tbl h272_st (A0.setP 0 1) 1 T 2 d279_l2 = true := checkDesubChildren_cons_of d283_ok d279_l3_ok
private def d284 : DesubTree := (DG 0 0)
private theorem d284_ok : checkDesubTree certSigmaS1Tbl h272_st ((A0.setP 0 1).setS 1 1) d284 = true := rfl
private def d279_l1 : List DesubTree := d284 :: d279_l2
private theorem d279_l1_ok : checkDesubChildren certSigmaS1Tbl h272_st (A0.setP 0 1) 1 T 1 d279_l1 = true := checkDesubChildren_cons_of d284_ok d279_l2_ok
private def d285 : DesubTree := (DG 0 0)
private theorem d285_ok : checkDesubTree certSigmaS1Tbl h272_st ((A0.setP 0 1).setS 1 0) d285 = true := rfl
private def d279_l0 : List DesubTree := d285 :: d279_l1
private theorem d279_l0_ok : checkDesubChildren certSigmaS1Tbl h272_st (A0.setP 0 1) 1 T 0 d279_l0 = true := checkDesubChildren_cons_of d285_ok d279_l1_ok
private def d279 : DesubTree := BS 1 d279_l0
private theorem d279_ok : checkDesubTree certSigmaS1Tbl h272_st (A0.setP 0 1) d279 = true := checkDesubTree_branchS_of rfl d279_l0_ok
private def d273_l1 : List DesubTree := d279 :: d273_l2
private theorem d273_l1_ok : checkDesubChildren certSigmaS1Tbl h272_st A0 0 F 1 d273_l1 = true := checkDesubChildren_cons_of d279_ok d273_l2_ok
private def d286_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d286_tl_ok : checkDesubChildren certSigmaS1Tbl h272_st (A0.setP 0 0) 1 T 4 d286_tl = true := rfl
private def d287 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d287_ok : checkDesubTree certSigmaS1Tbl h272_st ((A0.setP 0 0).setS 1 3) d287 = true := rfl
private def d286_l3 : List DesubTree := d287 :: d286_tl
private theorem d286_l3_ok : checkDesubChildren certSigmaS1Tbl h272_st (A0.setP 0 0) 1 T 3 d286_l3 = true := checkDesubChildren_cons_of d287_ok d286_tl_ok
private def d288 : DesubTree := (DG 0 0)
private theorem d288_ok : checkDesubTree certSigmaS1Tbl h272_st ((A0.setP 0 0).setS 1 2) d288 = true := rfl
private def d286_l2 : List DesubTree := d288 :: d286_l3
private theorem d286_l2_ok : checkDesubChildren certSigmaS1Tbl h272_st (A0.setP 0 0) 1 T 2 d286_l2 = true := checkDesubChildren_cons_of d288_ok d286_l3_ok
private def d289 : DesubTree := (DG 0 0)
private theorem d289_ok : checkDesubTree certSigmaS1Tbl h272_st ((A0.setP 0 0).setS 1 1) d289 = true := rfl
private def d286_l1 : List DesubTree := d289 :: d286_l2
private theorem d286_l1_ok : checkDesubChildren certSigmaS1Tbl h272_st (A0.setP 0 0) 1 T 1 d286_l1 = true := checkDesubChildren_cons_of d289_ok d286_l2_ok
private def d290 : DesubTree := (DG 0 0)
private theorem d290_ok : checkDesubTree certSigmaS1Tbl h272_st ((A0.setP 0 0).setS 1 0) d290 = true := rfl
private def d286_l0 : List DesubTree := d290 :: d286_l1
private theorem d286_l0_ok : checkDesubChildren certSigmaS1Tbl h272_st (A0.setP 0 0) 1 T 0 d286_l0 = true := checkDesubChildren_cons_of d290_ok d286_l1_ok
private def d286 : DesubTree := BS 1 d286_l0
private theorem d286_ok : checkDesubTree certSigmaS1Tbl h272_st (A0.setP 0 0) d286 = true := checkDesubTree_branchS_of rfl d286_l0_ok
private def d273_l0 : List DesubTree := d286 :: d273_l1
private theorem d273_l0_ok : checkDesubChildren certSigmaS1Tbl h272_st A0 0 F 0 d273_l0 = true := checkDesubChildren_cons_of d286_ok d273_l1_ok
private def d273 : DesubTree := BP 0 d273_l0
private theorem d273_ok : checkDesubTree certSigmaS1Tbl h272_st A0 d273 = true := checkDesubTree_branchP_of rfl d273_l0_ok
private def h272 : HereWit := HD d273
private theorem h272_ok : checkHereWit certSigmaS1Tbl st_2067 3 [F,T,T,F,F,T,F,F,T,T,F,F] h272 = true := checkHereWit_deadDesub_of (st' := h272_st) rfl d273_ok
private def t271 : ShortTree := SL h272
private theorem t271_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,T,T,F,F,T,F,F,T,T,F,F] t271 = true := checkShortTree_leaf_of rfl h272_ok
private def t291 : ShortTree := PF
private theorem t291_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,T,T,F,F,T,F,F,T,T,F,F] t291 = true := rfl
private def t251 : ShortTree := SN (some h252) t271 t291
private theorem t251_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,T,F,F,T,F,F,T,T,F,F] t251 = true := checkShortTree_node_of h252_ok t271_ok t291_ok
private def t248 : ShortTree := SN (some h249) t250 t251
private theorem t248_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,F,F,T,F,F,T,T,F,F] t248 = true := checkShortTree_node_of h249_ok t250_ok t251_ok
private def t245 : ShortTree := SN (some h246) t247 t248
private theorem t245_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,F,T,F,F,T,T,F,F] t245 = true := checkShortTree_node_of h246_ok t247_ok t248_ok
private def t292 : ShortTree := PF
private theorem t292_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,F,T,F,F,T,T,F,F] t292 = true := rfl
private def t225 : ShortTree := SN (some h226) t245 t292
private theorem t225_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,T,F,F,T,T,F,F] t225 = true := checkShortTree_node_of h226_ok t245_ok t292_ok
private def h294_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T]] [] [F])] 7)
private def d295_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d295_tl_ok : checkDesubChildren certSigmaS1Tbl h294_st A0 0 F 7 d295_tl = true := rfl
private def d296 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d296_ok : checkDesubTree certSigmaS1Tbl h294_st (A0.setP 0 6) d296 = true := rfl
private def d295_l6 : List DesubTree := d296 :: d295_tl
private theorem d295_l6_ok : checkDesubChildren certSigmaS1Tbl h294_st A0 0 F 6 d295_l6 = true := checkDesubChildren_cons_of d296_ok d295_tl_ok
private def d297 : DesubTree := (DR 0)
private theorem d297_ok : checkDesubTree certSigmaS1Tbl h294_st (A0.setP 0 5) d297 = true := rfl
private def d295_l5 : List DesubTree := d297 :: d295_l6
private theorem d295_l5_ok : checkDesubChildren certSigmaS1Tbl h294_st A0 0 F 5 d295_l5 = true := checkDesubChildren_cons_of d297_ok d295_l6_ok
private def d298 : DesubTree := (DR 0)
private theorem d298_ok : checkDesubTree certSigmaS1Tbl h294_st (A0.setP 0 4) d298 = true := rfl
private def d295_l4 : List DesubTree := d298 :: d295_l5
private theorem d295_l4_ok : checkDesubChildren certSigmaS1Tbl h294_st A0 0 F 4 d295_l4 = true := checkDesubChildren_cons_of d298_ok d295_l5_ok
private def d299 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d299_ok : checkDesubTree certSigmaS1Tbl h294_st (A0.setP 0 3) d299 = true := rfl
private def d295_l3 : List DesubTree := d299 :: d295_l4
private theorem d295_l3_ok : checkDesubChildren certSigmaS1Tbl h294_st A0 0 F 3 d295_l3 = true := checkDesubChildren_cons_of d299_ok d295_l4_ok
private def d300 : DesubTree := (DR 0)
private theorem d300_ok : checkDesubTree certSigmaS1Tbl h294_st (A0.setP 0 2) d300 = true := rfl
private def d295_l2 : List DesubTree := d300 :: d295_l3
private theorem d295_l2_ok : checkDesubChildren certSigmaS1Tbl h294_st A0 0 F 2 d295_l2 = true := checkDesubChildren_cons_of d300_ok d295_l3_ok
private def d301_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d301_tl_ok : checkDesubChildren certSigmaS1Tbl h294_st (A0.setP 0 1) 1 T 6 d301_tl = true := rfl
private def d302 : DesubTree := (DG 0 0)
private theorem d302_ok : checkDesubTree certSigmaS1Tbl h294_st ((A0.setP 0 1).setS 1 5) d302 = true := rfl
private def d301_l5 : List DesubTree := d302 :: d301_tl
private theorem d301_l5_ok : checkDesubChildren certSigmaS1Tbl h294_st (A0.setP 0 1) 1 T 5 d301_l5 = true := checkDesubChildren_cons_of d302_ok d301_tl_ok
private def d303 : DesubTree := (DG 0 0)
private theorem d303_ok : checkDesubTree certSigmaS1Tbl h294_st ((A0.setP 0 1).setS 1 4) d303 = true := rfl
private def d301_l4 : List DesubTree := d303 :: d301_l5
private theorem d301_l4_ok : checkDesubChildren certSigmaS1Tbl h294_st (A0.setP 0 1) 1 T 4 d301_l4 = true := checkDesubChildren_cons_of d303_ok d301_l5_ok
private def d304 : DesubTree := (DG 0 0)
private theorem d304_ok : checkDesubTree certSigmaS1Tbl h294_st ((A0.setP 0 1).setS 1 3) d304 = true := rfl
private def d301_l3 : List DesubTree := d304 :: d301_l4
private theorem d301_l3_ok : checkDesubChildren certSigmaS1Tbl h294_st (A0.setP 0 1) 1 T 3 d301_l3 = true := checkDesubChildren_cons_of d304_ok d301_l4_ok
private def d305 : DesubTree := (DG 0 0)
private theorem d305_ok : checkDesubTree certSigmaS1Tbl h294_st ((A0.setP 0 1).setS 1 2) d305 = true := rfl
private def d301_l2 : List DesubTree := d305 :: d301_l3
private theorem d301_l2_ok : checkDesubChildren certSigmaS1Tbl h294_st (A0.setP 0 1) 1 T 2 d301_l2 = true := checkDesubChildren_cons_of d305_ok d301_l3_ok
private def d306 : DesubTree := (DG 0 0)
private theorem d306_ok : checkDesubTree certSigmaS1Tbl h294_st ((A0.setP 0 1).setS 1 1) d306 = true := rfl
private def d301_l1 : List DesubTree := d306 :: d301_l2
private theorem d301_l1_ok : checkDesubChildren certSigmaS1Tbl h294_st (A0.setP 0 1) 1 T 1 d301_l1 = true := checkDesubChildren_cons_of d306_ok d301_l2_ok
private def d307 : DesubTree := (DG 0 0)
private theorem d307_ok : checkDesubTree certSigmaS1Tbl h294_st ((A0.setP 0 1).setS 1 0) d307 = true := rfl
private def d301_l0 : List DesubTree := d307 :: d301_l1
private theorem d301_l0_ok : checkDesubChildren certSigmaS1Tbl h294_st (A0.setP 0 1) 1 T 0 d301_l0 = true := checkDesubChildren_cons_of d307_ok d301_l1_ok
private def d301 : DesubTree := BS 1 d301_l0
private theorem d301_ok : checkDesubTree certSigmaS1Tbl h294_st (A0.setP 0 1) d301 = true := checkDesubTree_branchS_of rfl d301_l0_ok
private def d295_l1 : List DesubTree := d301 :: d295_l2
private theorem d295_l1_ok : checkDesubChildren certSigmaS1Tbl h294_st A0 0 F 1 d295_l1 = true := checkDesubChildren_cons_of d301_ok d295_l2_ok
private def d308_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d308_tl_ok : checkDesubChildren certSigmaS1Tbl h294_st (A0.setP 0 0) 1 T 4 d308_tl = true := rfl
private def d309 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d309_ok : checkDesubTree certSigmaS1Tbl h294_st ((A0.setP 0 0).setS 1 3) d309 = true := rfl
private def d308_l3 : List DesubTree := d309 :: d308_tl
private theorem d308_l3_ok : checkDesubChildren certSigmaS1Tbl h294_st (A0.setP 0 0) 1 T 3 d308_l3 = true := checkDesubChildren_cons_of d309_ok d308_tl_ok
private def d310 : DesubTree := (DG 0 0)
private theorem d310_ok : checkDesubTree certSigmaS1Tbl h294_st ((A0.setP 0 0).setS 1 2) d310 = true := rfl
private def d308_l2 : List DesubTree := d310 :: d308_l3
private theorem d308_l2_ok : checkDesubChildren certSigmaS1Tbl h294_st (A0.setP 0 0) 1 T 2 d308_l2 = true := checkDesubChildren_cons_of d310_ok d308_l3_ok
private def d311 : DesubTree := (DG 0 0)
private theorem d311_ok : checkDesubTree certSigmaS1Tbl h294_st ((A0.setP 0 0).setS 1 1) d311 = true := rfl
private def d308_l1 : List DesubTree := d311 :: d308_l2
private theorem d308_l1_ok : checkDesubChildren certSigmaS1Tbl h294_st (A0.setP 0 0) 1 T 1 d308_l1 = true := checkDesubChildren_cons_of d311_ok d308_l2_ok
private def d312 : DesubTree := (DG 0 0)
private theorem d312_ok : checkDesubTree certSigmaS1Tbl h294_st ((A0.setP 0 0).setS 1 0) d312 = true := rfl
private def d308_l0 : List DesubTree := d312 :: d308_l1
private theorem d308_l0_ok : checkDesubChildren certSigmaS1Tbl h294_st (A0.setP 0 0) 1 T 0 d308_l0 = true := checkDesubChildren_cons_of d312_ok d308_l1_ok
private def d308 : DesubTree := BS 1 d308_l0
private theorem d308_ok : checkDesubTree certSigmaS1Tbl h294_st (A0.setP 0 0) d308 = true := checkDesubTree_branchS_of rfl d308_l0_ok
private def d295_l0 : List DesubTree := d308 :: d295_l1
private theorem d295_l0_ok : checkDesubChildren certSigmaS1Tbl h294_st A0 0 F 0 d295_l0 = true := checkDesubChildren_cons_of d308_ok d295_l1_ok
private def d295 : DesubTree := BP 0 d295_l0
private theorem d295_ok : checkDesubTree certSigmaS1Tbl h294_st A0 d295 = true := checkDesubTree_branchP_of rfl d295_l0_ok
private def h294 : HereWit := HD d295
private theorem h294_ok : checkHereWit certSigmaS1Tbl st_2067 3 [T,T,F,F,T,T,F,F] h294 = true := checkHereWit_deadDesub_of (st' := h294_st) rfl d295_ok
private def h314 : HereWit := (DF 2)
private theorem h314_ok : checkHereWit certSigmaS1Tbl st_2067 3 [F,T,T,F,F,T,T,F,F] h314 = true := rfl
private def t315 : ShortTree := PF
private theorem t315_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,F,T,T,F,F,T,T,F,F] t315 = true := rfl
private def h317_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,T,T,F,F,T,T,F,F,T]] [] [F])] 7)
private def d318_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d318_tl_ok : checkDesubChildren certSigmaS1Tbl h317_st A0 0 F 7 d318_tl = true := rfl
private def d319 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d319_ok : checkDesubTree certSigmaS1Tbl h317_st (A0.setP 0 6) d319 = true := rfl
private def d318_l6 : List DesubTree := d319 :: d318_tl
private theorem d318_l6_ok : checkDesubChildren certSigmaS1Tbl h317_st A0 0 F 6 d318_l6 = true := checkDesubChildren_cons_of d319_ok d318_tl_ok
private def d320 : DesubTree := (DR 0)
private theorem d320_ok : checkDesubTree certSigmaS1Tbl h317_st (A0.setP 0 5) d320 = true := rfl
private def d318_l5 : List DesubTree := d320 :: d318_l6
private theorem d318_l5_ok : checkDesubChildren certSigmaS1Tbl h317_st A0 0 F 5 d318_l5 = true := checkDesubChildren_cons_of d320_ok d318_l6_ok
private def d321 : DesubTree := (DR 0)
private theorem d321_ok : checkDesubTree certSigmaS1Tbl h317_st (A0.setP 0 4) d321 = true := rfl
private def d318_l4 : List DesubTree := d321 :: d318_l5
private theorem d318_l4_ok : checkDesubChildren certSigmaS1Tbl h317_st A0 0 F 4 d318_l4 = true := checkDesubChildren_cons_of d321_ok d318_l5_ok
private def d322 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d322_ok : checkDesubTree certSigmaS1Tbl h317_st (A0.setP 0 3) d322 = true := rfl
private def d318_l3 : List DesubTree := d322 :: d318_l4
private theorem d318_l3_ok : checkDesubChildren certSigmaS1Tbl h317_st A0 0 F 3 d318_l3 = true := checkDesubChildren_cons_of d322_ok d318_l4_ok
private def d323 : DesubTree := (DR 0)
private theorem d323_ok : checkDesubTree certSigmaS1Tbl h317_st (A0.setP 0 2) d323 = true := rfl
private def d318_l2 : List DesubTree := d323 :: d318_l3
private theorem d318_l2_ok : checkDesubChildren certSigmaS1Tbl h317_st A0 0 F 2 d318_l2 = true := checkDesubChildren_cons_of d323_ok d318_l3_ok
private def d324_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d324_tl_ok : checkDesubChildren certSigmaS1Tbl h317_st (A0.setP 0 1) 1 T 6 d324_tl = true := rfl
private def d325 : DesubTree := (DG 0 0)
private theorem d325_ok : checkDesubTree certSigmaS1Tbl h317_st ((A0.setP 0 1).setS 1 5) d325 = true := rfl
private def d324_l5 : List DesubTree := d325 :: d324_tl
private theorem d324_l5_ok : checkDesubChildren certSigmaS1Tbl h317_st (A0.setP 0 1) 1 T 5 d324_l5 = true := checkDesubChildren_cons_of d325_ok d324_tl_ok
private def d326 : DesubTree := (DG 0 0)
private theorem d326_ok : checkDesubTree certSigmaS1Tbl h317_st ((A0.setP 0 1).setS 1 4) d326 = true := rfl
private def d324_l4 : List DesubTree := d326 :: d324_l5
private theorem d324_l4_ok : checkDesubChildren certSigmaS1Tbl h317_st (A0.setP 0 1) 1 T 4 d324_l4 = true := checkDesubChildren_cons_of d326_ok d324_l5_ok
private def d327 : DesubTree := (DG 0 0)
private theorem d327_ok : checkDesubTree certSigmaS1Tbl h317_st ((A0.setP 0 1).setS 1 3) d327 = true := rfl
private def d324_l3 : List DesubTree := d327 :: d324_l4
private theorem d324_l3_ok : checkDesubChildren certSigmaS1Tbl h317_st (A0.setP 0 1) 1 T 3 d324_l3 = true := checkDesubChildren_cons_of d327_ok d324_l4_ok
private def d328 : DesubTree := (DG 0 0)
private theorem d328_ok : checkDesubTree certSigmaS1Tbl h317_st ((A0.setP 0 1).setS 1 2) d328 = true := rfl
private def d324_l2 : List DesubTree := d328 :: d324_l3
private theorem d324_l2_ok : checkDesubChildren certSigmaS1Tbl h317_st (A0.setP 0 1) 1 T 2 d324_l2 = true := checkDesubChildren_cons_of d328_ok d324_l3_ok
private def d329 : DesubTree := (DG 0 0)
private theorem d329_ok : checkDesubTree certSigmaS1Tbl h317_st ((A0.setP 0 1).setS 1 1) d329 = true := rfl
private def d324_l1 : List DesubTree := d329 :: d324_l2
private theorem d324_l1_ok : checkDesubChildren certSigmaS1Tbl h317_st (A0.setP 0 1) 1 T 1 d324_l1 = true := checkDesubChildren_cons_of d329_ok d324_l2_ok
private def d330 : DesubTree := (DG 0 0)
private theorem d330_ok : checkDesubTree certSigmaS1Tbl h317_st ((A0.setP 0 1).setS 1 0) d330 = true := rfl
private def d324_l0 : List DesubTree := d330 :: d324_l1
private theorem d324_l0_ok : checkDesubChildren certSigmaS1Tbl h317_st (A0.setP 0 1) 1 T 0 d324_l0 = true := checkDesubChildren_cons_of d330_ok d324_l1_ok
private def d324 : DesubTree := BS 1 d324_l0
private theorem d324_ok : checkDesubTree certSigmaS1Tbl h317_st (A0.setP 0 1) d324 = true := checkDesubTree_branchS_of rfl d324_l0_ok
private def d318_l1 : List DesubTree := d324 :: d318_l2
private theorem d318_l1_ok : checkDesubChildren certSigmaS1Tbl h317_st A0 0 F 1 d318_l1 = true := checkDesubChildren_cons_of d324_ok d318_l2_ok
private def d331_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d331_tl_ok : checkDesubChildren certSigmaS1Tbl h317_st (A0.setP 0 0) 1 T 4 d331_tl = true := rfl
private def d332 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d332_ok : checkDesubTree certSigmaS1Tbl h317_st ((A0.setP 0 0).setS 1 3) d332 = true := rfl
private def d331_l3 : List DesubTree := d332 :: d331_tl
private theorem d331_l3_ok : checkDesubChildren certSigmaS1Tbl h317_st (A0.setP 0 0) 1 T 3 d331_l3 = true := checkDesubChildren_cons_of d332_ok d331_tl_ok
private def d333 : DesubTree := (DG 0 0)
private theorem d333_ok : checkDesubTree certSigmaS1Tbl h317_st ((A0.setP 0 0).setS 1 2) d333 = true := rfl
private def d331_l2 : List DesubTree := d333 :: d331_l3
private theorem d331_l2_ok : checkDesubChildren certSigmaS1Tbl h317_st (A0.setP 0 0) 1 T 2 d331_l2 = true := checkDesubChildren_cons_of d333_ok d331_l3_ok
private def d334 : DesubTree := (DG 0 0)
private theorem d334_ok : checkDesubTree certSigmaS1Tbl h317_st ((A0.setP 0 0).setS 1 1) d334 = true := rfl
private def d331_l1 : List DesubTree := d334 :: d331_l2
private theorem d331_l1_ok : checkDesubChildren certSigmaS1Tbl h317_st (A0.setP 0 0) 1 T 1 d331_l1 = true := checkDesubChildren_cons_of d334_ok d331_l2_ok
private def d335 : DesubTree := (DG 0 0)
private theorem d335_ok : checkDesubTree certSigmaS1Tbl h317_st ((A0.setP 0 0).setS 1 0) d335 = true := rfl
private def d331_l0 : List DesubTree := d335 :: d331_l1
private theorem d331_l0_ok : checkDesubChildren certSigmaS1Tbl h317_st (A0.setP 0 0) 1 T 0 d331_l0 = true := checkDesubChildren_cons_of d335_ok d331_l1_ok
private def d331 : DesubTree := BS 1 d331_l0
private theorem d331_ok : checkDesubTree certSigmaS1Tbl h317_st (A0.setP 0 0) d331 = true := checkDesubTree_branchS_of rfl d331_l0_ok
private def d318_l0 : List DesubTree := d331 :: d318_l1
private theorem d318_l0_ok : checkDesubChildren certSigmaS1Tbl h317_st A0 0 F 0 d318_l0 = true := checkDesubChildren_cons_of d331_ok d318_l1_ok
private def d318 : DesubTree := BP 0 d318_l0
private theorem d318_ok : checkDesubTree certSigmaS1Tbl h317_st A0 d318 = true := checkDesubTree_branchP_of rfl d318_l0_ok
private def h317 : HereWit := HD d318
private theorem h317_ok : checkHereWit certSigmaS1Tbl st_2067 3 [T,F,T,T,F,F,T,T,F,F] h317 = true := checkHereWit_deadDesub_of (st' := h317_st) rfl d318_ok
private def h337_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [F])] 7)
private def d338_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d338_tl_ok : checkDesubChildren certSigmaS1Tbl h337_st A0 0 F 7 d338_tl = true := rfl
private def d339 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d339_ok : checkDesubTree certSigmaS1Tbl h337_st (A0.setP 0 6) d339 = true := rfl
private def d338_l6 : List DesubTree := d339 :: d338_tl
private theorem d338_l6_ok : checkDesubChildren certSigmaS1Tbl h337_st A0 0 F 6 d338_l6 = true := checkDesubChildren_cons_of d339_ok d338_tl_ok
private def d340 : DesubTree := (DR 0)
private theorem d340_ok : checkDesubTree certSigmaS1Tbl h337_st (A0.setP 0 5) d340 = true := rfl
private def d338_l5 : List DesubTree := d340 :: d338_l6
private theorem d338_l5_ok : checkDesubChildren certSigmaS1Tbl h337_st A0 0 F 5 d338_l5 = true := checkDesubChildren_cons_of d340_ok d338_l6_ok
private def d341 : DesubTree := (DR 0)
private theorem d341_ok : checkDesubTree certSigmaS1Tbl h337_st (A0.setP 0 4) d341 = true := rfl
private def d338_l4 : List DesubTree := d341 :: d338_l5
private theorem d338_l4_ok : checkDesubChildren certSigmaS1Tbl h337_st A0 0 F 4 d338_l4 = true := checkDesubChildren_cons_of d341_ok d338_l5_ok
private def d342 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d342_ok : checkDesubTree certSigmaS1Tbl h337_st (A0.setP 0 3) d342 = true := rfl
private def d338_l3 : List DesubTree := d342 :: d338_l4
private theorem d338_l3_ok : checkDesubChildren certSigmaS1Tbl h337_st A0 0 F 3 d338_l3 = true := checkDesubChildren_cons_of d342_ok d338_l4_ok
private def d343 : DesubTree := (DR 0)
private theorem d343_ok : checkDesubTree certSigmaS1Tbl h337_st (A0.setP 0 2) d343 = true := rfl
private def d338_l2 : List DesubTree := d343 :: d338_l3
private theorem d338_l2_ok : checkDesubChildren certSigmaS1Tbl h337_st A0 0 F 2 d338_l2 = true := checkDesubChildren_cons_of d343_ok d338_l3_ok
private def d344_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d344_tl_ok : checkDesubChildren certSigmaS1Tbl h337_st (A0.setP 0 1) 1 T 6 d344_tl = true := rfl
private def d345 : DesubTree := (DG 0 0)
private theorem d345_ok : checkDesubTree certSigmaS1Tbl h337_st ((A0.setP 0 1).setS 1 5) d345 = true := rfl
private def d344_l5 : List DesubTree := d345 :: d344_tl
private theorem d344_l5_ok : checkDesubChildren certSigmaS1Tbl h337_st (A0.setP 0 1) 1 T 5 d344_l5 = true := checkDesubChildren_cons_of d345_ok d344_tl_ok
private def d346 : DesubTree := (DG 0 0)
private theorem d346_ok : checkDesubTree certSigmaS1Tbl h337_st ((A0.setP 0 1).setS 1 4) d346 = true := rfl
private def d344_l4 : List DesubTree := d346 :: d344_l5
private theorem d344_l4_ok : checkDesubChildren certSigmaS1Tbl h337_st (A0.setP 0 1) 1 T 4 d344_l4 = true := checkDesubChildren_cons_of d346_ok d344_l5_ok
private def d347 : DesubTree := (DG 0 0)
private theorem d347_ok : checkDesubTree certSigmaS1Tbl h337_st ((A0.setP 0 1).setS 1 3) d347 = true := rfl
private def d344_l3 : List DesubTree := d347 :: d344_l4
private theorem d344_l3_ok : checkDesubChildren certSigmaS1Tbl h337_st (A0.setP 0 1) 1 T 3 d344_l3 = true := checkDesubChildren_cons_of d347_ok d344_l4_ok
private def d348 : DesubTree := (DG 0 0)
private theorem d348_ok : checkDesubTree certSigmaS1Tbl h337_st ((A0.setP 0 1).setS 1 2) d348 = true := rfl
private def d344_l2 : List DesubTree := d348 :: d344_l3
private theorem d344_l2_ok : checkDesubChildren certSigmaS1Tbl h337_st (A0.setP 0 1) 1 T 2 d344_l2 = true := checkDesubChildren_cons_of d348_ok d344_l3_ok
private def d349 : DesubTree := (DG 0 0)
private theorem d349_ok : checkDesubTree certSigmaS1Tbl h337_st ((A0.setP 0 1).setS 1 1) d349 = true := rfl
private def d344_l1 : List DesubTree := d349 :: d344_l2
private theorem d344_l1_ok : checkDesubChildren certSigmaS1Tbl h337_st (A0.setP 0 1) 1 T 1 d344_l1 = true := checkDesubChildren_cons_of d349_ok d344_l2_ok
private def d350 : DesubTree := (DG 0 0)
private theorem d350_ok : checkDesubTree certSigmaS1Tbl h337_st ((A0.setP 0 1).setS 1 0) d350 = true := rfl
private def d344_l0 : List DesubTree := d350 :: d344_l1
private theorem d344_l0_ok : checkDesubChildren certSigmaS1Tbl h337_st (A0.setP 0 1) 1 T 0 d344_l0 = true := checkDesubChildren_cons_of d350_ok d344_l1_ok
private def d344 : DesubTree := BS 1 d344_l0
private theorem d344_ok : checkDesubTree certSigmaS1Tbl h337_st (A0.setP 0 1) d344 = true := checkDesubTree_branchS_of rfl d344_l0_ok
private def d338_l1 : List DesubTree := d344 :: d338_l2
private theorem d338_l1_ok : checkDesubChildren certSigmaS1Tbl h337_st A0 0 F 1 d338_l1 = true := checkDesubChildren_cons_of d344_ok d338_l2_ok
private def d351_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d351_tl_ok : checkDesubChildren certSigmaS1Tbl h337_st (A0.setP 0 0) 1 T 4 d351_tl = true := rfl
private def d352 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d352_ok : checkDesubTree certSigmaS1Tbl h337_st ((A0.setP 0 0).setS 1 3) d352 = true := rfl
private def d351_l3 : List DesubTree := d352 :: d351_tl
private theorem d351_l3_ok : checkDesubChildren certSigmaS1Tbl h337_st (A0.setP 0 0) 1 T 3 d351_l3 = true := checkDesubChildren_cons_of d352_ok d351_tl_ok
private def d353 : DesubTree := (DG 0 0)
private theorem d353_ok : checkDesubTree certSigmaS1Tbl h337_st ((A0.setP 0 0).setS 1 2) d353 = true := rfl
private def d351_l2 : List DesubTree := d353 :: d351_l3
private theorem d351_l2_ok : checkDesubChildren certSigmaS1Tbl h337_st (A0.setP 0 0) 1 T 2 d351_l2 = true := checkDesubChildren_cons_of d353_ok d351_l3_ok
private def d354 : DesubTree := (DG 0 0)
private theorem d354_ok : checkDesubTree certSigmaS1Tbl h337_st ((A0.setP 0 0).setS 1 1) d354 = true := rfl
private def d351_l1 : List DesubTree := d354 :: d351_l2
private theorem d351_l1_ok : checkDesubChildren certSigmaS1Tbl h337_st (A0.setP 0 0) 1 T 1 d351_l1 = true := checkDesubChildren_cons_of d354_ok d351_l2_ok
private def d355 : DesubTree := (DG 0 0)
private theorem d355_ok : checkDesubTree certSigmaS1Tbl h337_st ((A0.setP 0 0).setS 1 0) d355 = true := rfl
private def d351_l0 : List DesubTree := d355 :: d351_l1
private theorem d351_l0_ok : checkDesubChildren certSigmaS1Tbl h337_st (A0.setP 0 0) 1 T 0 d351_l0 = true := checkDesubChildren_cons_of d355_ok d351_l1_ok
private def d351 : DesubTree := BS 1 d351_l0
private theorem d351_ok : checkDesubTree certSigmaS1Tbl h337_st (A0.setP 0 0) d351 = true := checkDesubTree_branchS_of rfl d351_l0_ok
private def d338_l0 : List DesubTree := d351 :: d338_l1
private theorem d338_l0_ok : checkDesubChildren certSigmaS1Tbl h337_st A0 0 F 0 d338_l0 = true := checkDesubChildren_cons_of d351_ok d338_l1_ok
private def d338 : DesubTree := BP 0 d338_l0
private theorem d338_ok : checkDesubTree certSigmaS1Tbl h337_st A0 d338 = true := checkDesubTree_branchP_of rfl d338_l0_ok
private def h337 : HereWit := HD d338
private theorem h337_ok : checkHereWit certSigmaS1Tbl st_2067 3 [F,T,F,T,T,F,F,T,T,F,F] h337 = true := checkHereWit_deadDesub_of (st' := h337_st) rfl d338_ok
private def t356 : ShortTree := (SL (DF 2))
private theorem t356_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,F,T,F,T,T,F,F,T,T,F,F] t356 = true := rfl
private def t357 : ShortTree := PF
private theorem t357_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,F,T,F,T,T,F,F,T,T,F,F] t357 = true := rfl
private def t336 : ShortTree := SN (some h337) t356 t357
private theorem t336_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,T,F,T,T,F,F,T,T,F,F] t336 = true := checkShortTree_node_of h337_ok t356_ok t357_ok
private def t358 : ShortTree := PF
private theorem t358_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,T,F,T,T,F,F,T,T,F,F] t358 = true := rfl
private def t316 : ShortTree := SN (some h317) t336 t358
private theorem t316_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,F,T,T,F,F,T,T,F,F] t316 = true := checkShortTree_node_of h317_ok t336_ok t358_ok
private def t313 : ShortTree := SN (some h314) t315 t316
private theorem t313_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,T,T,F,F,T,T,F,F] t313 = true := checkShortTree_node_of h314_ok t315_ok t316_ok
private def t359 : ShortTree := PF
private theorem t359_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,T,T,F,F,T,T,F,F] t359 = true := rfl
private def t293 : ShortTree := SN (some h294) t313 t359
private theorem t293_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,T,F,F,T,T,F,F] t293 = true := checkShortTree_node_of h294_ok t313_ok t359_ok
private def t205 : ShortTree := SN (some h206) t225 t293
private theorem t205_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,F,F,T,T,F,F] t205 = true := checkShortTree_node_of h206_ok t225_ok t293_ok
private def t202 : ShortTree := SN (some h203) t204 t205
private theorem t202_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,F,T,T,F,F] t202 = true := checkShortTree_node_of h203_ok t204_ok t205_ok
private def h361_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,T,T,F,F,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,T,T,F,F,T]] [] [F])] 7)
private def d362_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d362_tl_ok : checkDesubChildren certSigmaS1Tbl h361_st A0 0 F 7 d362_tl = true := rfl
private def d363 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d363_ok : checkDesubTree certSigmaS1Tbl h361_st (A0.setP 0 6) d363 = true := rfl
private def d362_l6 : List DesubTree := d363 :: d362_tl
private theorem d362_l6_ok : checkDesubChildren certSigmaS1Tbl h361_st A0 0 F 6 d362_l6 = true := checkDesubChildren_cons_of d363_ok d362_tl_ok
private def d364 : DesubTree := (DR 0)
private theorem d364_ok : checkDesubTree certSigmaS1Tbl h361_st (A0.setP 0 5) d364 = true := rfl
private def d362_l5 : List DesubTree := d364 :: d362_l6
private theorem d362_l5_ok : checkDesubChildren certSigmaS1Tbl h361_st A0 0 F 5 d362_l5 = true := checkDesubChildren_cons_of d364_ok d362_l6_ok
private def d365 : DesubTree := (DR 0)
private theorem d365_ok : checkDesubTree certSigmaS1Tbl h361_st (A0.setP 0 4) d365 = true := rfl
private def d362_l4 : List DesubTree := d365 :: d362_l5
private theorem d362_l4_ok : checkDesubChildren certSigmaS1Tbl h361_st A0 0 F 4 d362_l4 = true := checkDesubChildren_cons_of d365_ok d362_l5_ok
private def d366 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d366_ok : checkDesubTree certSigmaS1Tbl h361_st (A0.setP 0 3) d366 = true := rfl
private def d362_l3 : List DesubTree := d366 :: d362_l4
private theorem d362_l3_ok : checkDesubChildren certSigmaS1Tbl h361_st A0 0 F 3 d362_l3 = true := checkDesubChildren_cons_of d366_ok d362_l4_ok
private def d367 : DesubTree := (DR 0)
private theorem d367_ok : checkDesubTree certSigmaS1Tbl h361_st (A0.setP 0 2) d367 = true := rfl
private def d362_l2 : List DesubTree := d367 :: d362_l3
private theorem d362_l2_ok : checkDesubChildren certSigmaS1Tbl h361_st A0 0 F 2 d362_l2 = true := checkDesubChildren_cons_of d367_ok d362_l3_ok
private def d368_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d368_tl_ok : checkDesubChildren certSigmaS1Tbl h361_st (A0.setP 0 1) 1 T 6 d368_tl = true := rfl
private def d369 : DesubTree := (DG 0 0)
private theorem d369_ok : checkDesubTree certSigmaS1Tbl h361_st ((A0.setP 0 1).setS 1 5) d369 = true := rfl
private def d368_l5 : List DesubTree := d369 :: d368_tl
private theorem d368_l5_ok : checkDesubChildren certSigmaS1Tbl h361_st (A0.setP 0 1) 1 T 5 d368_l5 = true := checkDesubChildren_cons_of d369_ok d368_tl_ok
private def d370 : DesubTree := (DG 0 0)
private theorem d370_ok : checkDesubTree certSigmaS1Tbl h361_st ((A0.setP 0 1).setS 1 4) d370 = true := rfl
private def d368_l4 : List DesubTree := d370 :: d368_l5
private theorem d368_l4_ok : checkDesubChildren certSigmaS1Tbl h361_st (A0.setP 0 1) 1 T 4 d368_l4 = true := checkDesubChildren_cons_of d370_ok d368_l5_ok
private def d371 : DesubTree := (DG 0 0)
private theorem d371_ok : checkDesubTree certSigmaS1Tbl h361_st ((A0.setP 0 1).setS 1 3) d371 = true := rfl
private def d368_l3 : List DesubTree := d371 :: d368_l4
private theorem d368_l3_ok : checkDesubChildren certSigmaS1Tbl h361_st (A0.setP 0 1) 1 T 3 d368_l3 = true := checkDesubChildren_cons_of d371_ok d368_l4_ok
private def d372 : DesubTree := (DG 0 0)
private theorem d372_ok : checkDesubTree certSigmaS1Tbl h361_st ((A0.setP 0 1).setS 1 2) d372 = true := rfl
private def d368_l2 : List DesubTree := d372 :: d368_l3
private theorem d368_l2_ok : checkDesubChildren certSigmaS1Tbl h361_st (A0.setP 0 1) 1 T 2 d368_l2 = true := checkDesubChildren_cons_of d372_ok d368_l3_ok
private def d373 : DesubTree := (DG 0 0)
private theorem d373_ok : checkDesubTree certSigmaS1Tbl h361_st ((A0.setP 0 1).setS 1 1) d373 = true := rfl
private def d368_l1 : List DesubTree := d373 :: d368_l2
private theorem d368_l1_ok : checkDesubChildren certSigmaS1Tbl h361_st (A0.setP 0 1) 1 T 1 d368_l1 = true := checkDesubChildren_cons_of d373_ok d368_l2_ok
private def d374 : DesubTree := (DG 0 0)
private theorem d374_ok : checkDesubTree certSigmaS1Tbl h361_st ((A0.setP 0 1).setS 1 0) d374 = true := rfl
private def d368_l0 : List DesubTree := d374 :: d368_l1
private theorem d368_l0_ok : checkDesubChildren certSigmaS1Tbl h361_st (A0.setP 0 1) 1 T 0 d368_l0 = true := checkDesubChildren_cons_of d374_ok d368_l1_ok
private def d368 : DesubTree := BS 1 d368_l0
private theorem d368_ok : checkDesubTree certSigmaS1Tbl h361_st (A0.setP 0 1) d368 = true := checkDesubTree_branchS_of rfl d368_l0_ok
private def d362_l1 : List DesubTree := d368 :: d362_l2
private theorem d362_l1_ok : checkDesubChildren certSigmaS1Tbl h361_st A0 0 F 1 d362_l1 = true := checkDesubChildren_cons_of d368_ok d362_l2_ok
private def d375_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d375_tl_ok : checkDesubChildren certSigmaS1Tbl h361_st (A0.setP 0 0) 1 T 4 d375_tl = true := rfl
private def d376 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d376_ok : checkDesubTree certSigmaS1Tbl h361_st ((A0.setP 0 0).setS 1 3) d376 = true := rfl
private def d375_l3 : List DesubTree := d376 :: d375_tl
private theorem d375_l3_ok : checkDesubChildren certSigmaS1Tbl h361_st (A0.setP 0 0) 1 T 3 d375_l3 = true := checkDesubChildren_cons_of d376_ok d375_tl_ok
private def d377 : DesubTree := (DG 0 0)
private theorem d377_ok : checkDesubTree certSigmaS1Tbl h361_st ((A0.setP 0 0).setS 1 2) d377 = true := rfl
private def d375_l2 : List DesubTree := d377 :: d375_l3
private theorem d375_l2_ok : checkDesubChildren certSigmaS1Tbl h361_st (A0.setP 0 0) 1 T 2 d375_l2 = true := checkDesubChildren_cons_of d377_ok d375_l3_ok
private def d378 : DesubTree := (DG 0 0)
private theorem d378_ok : checkDesubTree certSigmaS1Tbl h361_st ((A0.setP 0 0).setS 1 1) d378 = true := rfl
private def d375_l1 : List DesubTree := d378 :: d375_l2
private theorem d375_l1_ok : checkDesubChildren certSigmaS1Tbl h361_st (A0.setP 0 0) 1 T 1 d375_l1 = true := checkDesubChildren_cons_of d378_ok d375_l2_ok
private def d379 : DesubTree := (DG 0 0)
private theorem d379_ok : checkDesubTree certSigmaS1Tbl h361_st ((A0.setP 0 0).setS 1 0) d379 = true := rfl
private def d375_l0 : List DesubTree := d379 :: d375_l1
private theorem d375_l0_ok : checkDesubChildren certSigmaS1Tbl h361_st (A0.setP 0 0) 1 T 0 d375_l0 = true := checkDesubChildren_cons_of d379_ok d375_l1_ok
private def d375 : DesubTree := BS 1 d375_l0
private theorem d375_ok : checkDesubTree certSigmaS1Tbl h361_st (A0.setP 0 0) d375 = true := checkDesubTree_branchS_of rfl d375_l0_ok
private def d362_l0 : List DesubTree := d375 :: d362_l1
private theorem d362_l0_ok : checkDesubChildren certSigmaS1Tbl h361_st A0 0 F 0 d362_l0 = true := checkDesubChildren_cons_of d375_ok d362_l1_ok
private def d362 : DesubTree := BP 0 d362_l0
private theorem d362_ok : checkDesubTree certSigmaS1Tbl h361_st A0 d362 = true := checkDesubTree_branchP_of rfl d362_l0_ok
private def h361 : HereWit := HD d362
private theorem h361_ok : checkHereWit certSigmaS1Tbl st_2067 3 [T,F,T,T,F,F] h361 = true := checkHereWit_deadDesub_of (st' := h361_st) rfl d362_ok
private def h381_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,T,T,F,F,T]] [] [F])] 7)
private def d382_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d382_tl_ok : checkDesubChildren certSigmaS1Tbl h381_st A0 0 F 7 d382_tl = true := rfl
private def d383 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d383_ok : checkDesubTree certSigmaS1Tbl h381_st (A0.setP 0 6) d383 = true := rfl
private def d382_l6 : List DesubTree := d383 :: d382_tl
private theorem d382_l6_ok : checkDesubChildren certSigmaS1Tbl h381_st A0 0 F 6 d382_l6 = true := checkDesubChildren_cons_of d383_ok d382_tl_ok
private def d384 : DesubTree := (DR 0)
private theorem d384_ok : checkDesubTree certSigmaS1Tbl h381_st (A0.setP 0 5) d384 = true := rfl
private def d382_l5 : List DesubTree := d384 :: d382_l6
private theorem d382_l5_ok : checkDesubChildren certSigmaS1Tbl h381_st A0 0 F 5 d382_l5 = true := checkDesubChildren_cons_of d384_ok d382_l6_ok
private def d385 : DesubTree := (DR 0)
private theorem d385_ok : checkDesubTree certSigmaS1Tbl h381_st (A0.setP 0 4) d385 = true := rfl
private def d382_l4 : List DesubTree := d385 :: d382_l5
private theorem d382_l4_ok : checkDesubChildren certSigmaS1Tbl h381_st A0 0 F 4 d382_l4 = true := checkDesubChildren_cons_of d385_ok d382_l5_ok
private def d386 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d386_ok : checkDesubTree certSigmaS1Tbl h381_st (A0.setP 0 3) d386 = true := rfl
private def d382_l3 : List DesubTree := d386 :: d382_l4
private theorem d382_l3_ok : checkDesubChildren certSigmaS1Tbl h381_st A0 0 F 3 d382_l3 = true := checkDesubChildren_cons_of d386_ok d382_l4_ok
private def d387 : DesubTree := (DR 0)
private theorem d387_ok : checkDesubTree certSigmaS1Tbl h381_st (A0.setP 0 2) d387 = true := rfl
private def d382_l2 : List DesubTree := d387 :: d382_l3
private theorem d382_l2_ok : checkDesubChildren certSigmaS1Tbl h381_st A0 0 F 2 d382_l2 = true := checkDesubChildren_cons_of d387_ok d382_l3_ok
private def d388_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d388_tl_ok : checkDesubChildren certSigmaS1Tbl h381_st (A0.setP 0 1) 1 T 6 d388_tl = true := rfl
private def d389 : DesubTree := (DG 0 0)
private theorem d389_ok : checkDesubTree certSigmaS1Tbl h381_st ((A0.setP 0 1).setS 1 5) d389 = true := rfl
private def d388_l5 : List DesubTree := d389 :: d388_tl
private theorem d388_l5_ok : checkDesubChildren certSigmaS1Tbl h381_st (A0.setP 0 1) 1 T 5 d388_l5 = true := checkDesubChildren_cons_of d389_ok d388_tl_ok
private def d390 : DesubTree := (DG 0 0)
private theorem d390_ok : checkDesubTree certSigmaS1Tbl h381_st ((A0.setP 0 1).setS 1 4) d390 = true := rfl
private def d388_l4 : List DesubTree := d390 :: d388_l5
private theorem d388_l4_ok : checkDesubChildren certSigmaS1Tbl h381_st (A0.setP 0 1) 1 T 4 d388_l4 = true := checkDesubChildren_cons_of d390_ok d388_l5_ok
private def d391 : DesubTree := (DG 0 0)
private theorem d391_ok : checkDesubTree certSigmaS1Tbl h381_st ((A0.setP 0 1).setS 1 3) d391 = true := rfl
private def d388_l3 : List DesubTree := d391 :: d388_l4
private theorem d388_l3_ok : checkDesubChildren certSigmaS1Tbl h381_st (A0.setP 0 1) 1 T 3 d388_l3 = true := checkDesubChildren_cons_of d391_ok d388_l4_ok
private def d392 : DesubTree := (DG 0 0)
private theorem d392_ok : checkDesubTree certSigmaS1Tbl h381_st ((A0.setP 0 1).setS 1 2) d392 = true := rfl
private def d388_l2 : List DesubTree := d392 :: d388_l3
private theorem d388_l2_ok : checkDesubChildren certSigmaS1Tbl h381_st (A0.setP 0 1) 1 T 2 d388_l2 = true := checkDesubChildren_cons_of d392_ok d388_l3_ok
private def d393 : DesubTree := (DG 0 0)
private theorem d393_ok : checkDesubTree certSigmaS1Tbl h381_st ((A0.setP 0 1).setS 1 1) d393 = true := rfl
private def d388_l1 : List DesubTree := d393 :: d388_l2
private theorem d388_l1_ok : checkDesubChildren certSigmaS1Tbl h381_st (A0.setP 0 1) 1 T 1 d388_l1 = true := checkDesubChildren_cons_of d393_ok d388_l2_ok
private def d394 : DesubTree := (DG 0 0)
private theorem d394_ok : checkDesubTree certSigmaS1Tbl h381_st ((A0.setP 0 1).setS 1 0) d394 = true := rfl
private def d388_l0 : List DesubTree := d394 :: d388_l1
private theorem d388_l0_ok : checkDesubChildren certSigmaS1Tbl h381_st (A0.setP 0 1) 1 T 0 d388_l0 = true := checkDesubChildren_cons_of d394_ok d388_l1_ok
private def d388 : DesubTree := BS 1 d388_l0
private theorem d388_ok : checkDesubTree certSigmaS1Tbl h381_st (A0.setP 0 1) d388 = true := checkDesubTree_branchS_of rfl d388_l0_ok
private def d382_l1 : List DesubTree := d388 :: d382_l2
private theorem d382_l1_ok : checkDesubChildren certSigmaS1Tbl h381_st A0 0 F 1 d382_l1 = true := checkDesubChildren_cons_of d388_ok d382_l2_ok
private def d395_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d395_tl_ok : checkDesubChildren certSigmaS1Tbl h381_st (A0.setP 0 0) 1 T 4 d395_tl = true := rfl
private def d396 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d396_ok : checkDesubTree certSigmaS1Tbl h381_st ((A0.setP 0 0).setS 1 3) d396 = true := rfl
private def d395_l3 : List DesubTree := d396 :: d395_tl
private theorem d395_l3_ok : checkDesubChildren certSigmaS1Tbl h381_st (A0.setP 0 0) 1 T 3 d395_l3 = true := checkDesubChildren_cons_of d396_ok d395_tl_ok
private def d397 : DesubTree := (DG 0 0)
private theorem d397_ok : checkDesubTree certSigmaS1Tbl h381_st ((A0.setP 0 0).setS 1 2) d397 = true := rfl
private def d395_l2 : List DesubTree := d397 :: d395_l3
private theorem d395_l2_ok : checkDesubChildren certSigmaS1Tbl h381_st (A0.setP 0 0) 1 T 2 d395_l2 = true := checkDesubChildren_cons_of d397_ok d395_l3_ok
private def d398 : DesubTree := (DG 0 0)
private theorem d398_ok : checkDesubTree certSigmaS1Tbl h381_st ((A0.setP 0 0).setS 1 1) d398 = true := rfl
private def d395_l1 : List DesubTree := d398 :: d395_l2
private theorem d395_l1_ok : checkDesubChildren certSigmaS1Tbl h381_st (A0.setP 0 0) 1 T 1 d395_l1 = true := checkDesubChildren_cons_of d398_ok d395_l2_ok
private def d399 : DesubTree := (DG 0 0)
private theorem d399_ok : checkDesubTree certSigmaS1Tbl h381_st ((A0.setP 0 0).setS 1 0) d399 = true := rfl
private def d395_l0 : List DesubTree := d399 :: d395_l1
private theorem d395_l0_ok : checkDesubChildren certSigmaS1Tbl h381_st (A0.setP 0 0) 1 T 0 d395_l0 = true := checkDesubChildren_cons_of d399_ok d395_l1_ok
private def d395 : DesubTree := BS 1 d395_l0
private theorem d395_ok : checkDesubTree certSigmaS1Tbl h381_st (A0.setP 0 0) d395 = true := checkDesubTree_branchS_of rfl d395_l0_ok
private def d382_l0 : List DesubTree := d395 :: d382_l1
private theorem d382_l0_ok : checkDesubChildren certSigmaS1Tbl h381_st A0 0 F 0 d382_l0 = true := checkDesubChildren_cons_of d395_ok d382_l1_ok
private def d382 : DesubTree := BP 0 d382_l0
private theorem d382_ok : checkDesubTree certSigmaS1Tbl h381_st A0 d382 = true := checkDesubTree_branchP_of rfl d382_l0_ok
private def h381 : HereWit := HD d382
private theorem h381_ok : checkHereWit certSigmaS1Tbl st_2067 3 [F,T,F,T,T,F,F] h381 = true := checkHereWit_deadDesub_of (st' := h381_st) rfl d382_ok
private def h401 : HereWit := (DF 2)
private theorem h401_ok : checkHereWit certSigmaS1Tbl st_2067 3 [F,F,T,F,T,T,F,F] h401 = true := rfl
private def t402 : ShortTree := PF
private theorem t402_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,F,F,T,F,T,T,F,F] t402 = true := rfl
private def h404_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T,T,F,F,T]] [] [F])] 7)
private def d405_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d405_tl_ok : checkDesubChildren certSigmaS1Tbl h404_st A0 0 F 7 d405_tl = true := rfl
private def d406 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d406_ok : checkDesubTree certSigmaS1Tbl h404_st (A0.setP 0 6) d406 = true := rfl
private def d405_l6 : List DesubTree := d406 :: d405_tl
private theorem d405_l6_ok : checkDesubChildren certSigmaS1Tbl h404_st A0 0 F 6 d405_l6 = true := checkDesubChildren_cons_of d406_ok d405_tl_ok
private def d407 : DesubTree := (DR 0)
private theorem d407_ok : checkDesubTree certSigmaS1Tbl h404_st (A0.setP 0 5) d407 = true := rfl
private def d405_l5 : List DesubTree := d407 :: d405_l6
private theorem d405_l5_ok : checkDesubChildren certSigmaS1Tbl h404_st A0 0 F 5 d405_l5 = true := checkDesubChildren_cons_of d407_ok d405_l6_ok
private def d408 : DesubTree := (DR 0)
private theorem d408_ok : checkDesubTree certSigmaS1Tbl h404_st (A0.setP 0 4) d408 = true := rfl
private def d405_l4 : List DesubTree := d408 :: d405_l5
private theorem d405_l4_ok : checkDesubChildren certSigmaS1Tbl h404_st A0 0 F 4 d405_l4 = true := checkDesubChildren_cons_of d408_ok d405_l5_ok
private def d409 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d409_ok : checkDesubTree certSigmaS1Tbl h404_st (A0.setP 0 3) d409 = true := rfl
private def d405_l3 : List DesubTree := d409 :: d405_l4
private theorem d405_l3_ok : checkDesubChildren certSigmaS1Tbl h404_st A0 0 F 3 d405_l3 = true := checkDesubChildren_cons_of d409_ok d405_l4_ok
private def d410 : DesubTree := (DR 0)
private theorem d410_ok : checkDesubTree certSigmaS1Tbl h404_st (A0.setP 0 2) d410 = true := rfl
private def d405_l2 : List DesubTree := d410 :: d405_l3
private theorem d405_l2_ok : checkDesubChildren certSigmaS1Tbl h404_st A0 0 F 2 d405_l2 = true := checkDesubChildren_cons_of d410_ok d405_l3_ok
private def d411_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d411_tl_ok : checkDesubChildren certSigmaS1Tbl h404_st (A0.setP 0 1) 1 T 6 d411_tl = true := rfl
private def d412 : DesubTree := (DG 0 0)
private theorem d412_ok : checkDesubTree certSigmaS1Tbl h404_st ((A0.setP 0 1).setS 1 5) d412 = true := rfl
private def d411_l5 : List DesubTree := d412 :: d411_tl
private theorem d411_l5_ok : checkDesubChildren certSigmaS1Tbl h404_st (A0.setP 0 1) 1 T 5 d411_l5 = true := checkDesubChildren_cons_of d412_ok d411_tl_ok
private def d413 : DesubTree := (DG 0 0)
private theorem d413_ok : checkDesubTree certSigmaS1Tbl h404_st ((A0.setP 0 1).setS 1 4) d413 = true := rfl
private def d411_l4 : List DesubTree := d413 :: d411_l5
private theorem d411_l4_ok : checkDesubChildren certSigmaS1Tbl h404_st (A0.setP 0 1) 1 T 4 d411_l4 = true := checkDesubChildren_cons_of d413_ok d411_l5_ok
private def d414 : DesubTree := (DG 0 0)
private theorem d414_ok : checkDesubTree certSigmaS1Tbl h404_st ((A0.setP 0 1).setS 1 3) d414 = true := rfl
private def d411_l3 : List DesubTree := d414 :: d411_l4
private theorem d411_l3_ok : checkDesubChildren certSigmaS1Tbl h404_st (A0.setP 0 1) 1 T 3 d411_l3 = true := checkDesubChildren_cons_of d414_ok d411_l4_ok
private def d415 : DesubTree := (DG 0 0)
private theorem d415_ok : checkDesubTree certSigmaS1Tbl h404_st ((A0.setP 0 1).setS 1 2) d415 = true := rfl
private def d411_l2 : List DesubTree := d415 :: d411_l3
private theorem d411_l2_ok : checkDesubChildren certSigmaS1Tbl h404_st (A0.setP 0 1) 1 T 2 d411_l2 = true := checkDesubChildren_cons_of d415_ok d411_l3_ok
private def d416 : DesubTree := (DG 0 0)
private theorem d416_ok : checkDesubTree certSigmaS1Tbl h404_st ((A0.setP 0 1).setS 1 1) d416 = true := rfl
private def d411_l1 : List DesubTree := d416 :: d411_l2
private theorem d411_l1_ok : checkDesubChildren certSigmaS1Tbl h404_st (A0.setP 0 1) 1 T 1 d411_l1 = true := checkDesubChildren_cons_of d416_ok d411_l2_ok
private def d417 : DesubTree := (DG 0 0)
private theorem d417_ok : checkDesubTree certSigmaS1Tbl h404_st ((A0.setP 0 1).setS 1 0) d417 = true := rfl
private def d411_l0 : List DesubTree := d417 :: d411_l1
private theorem d411_l0_ok : checkDesubChildren certSigmaS1Tbl h404_st (A0.setP 0 1) 1 T 0 d411_l0 = true := checkDesubChildren_cons_of d417_ok d411_l1_ok
private def d411 : DesubTree := BS 1 d411_l0
private theorem d411_ok : checkDesubTree certSigmaS1Tbl h404_st (A0.setP 0 1) d411 = true := checkDesubTree_branchS_of rfl d411_l0_ok
private def d405_l1 : List DesubTree := d411 :: d405_l2
private theorem d405_l1_ok : checkDesubChildren certSigmaS1Tbl h404_st A0 0 F 1 d405_l1 = true := checkDesubChildren_cons_of d411_ok d405_l2_ok
private def d418_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d418_tl_ok : checkDesubChildren certSigmaS1Tbl h404_st (A0.setP 0 0) 1 T 4 d418_tl = true := rfl
private def d419 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d419_ok : checkDesubTree certSigmaS1Tbl h404_st ((A0.setP 0 0).setS 1 3) d419 = true := rfl
private def d418_l3 : List DesubTree := d419 :: d418_tl
private theorem d418_l3_ok : checkDesubChildren certSigmaS1Tbl h404_st (A0.setP 0 0) 1 T 3 d418_l3 = true := checkDesubChildren_cons_of d419_ok d418_tl_ok
private def d420 : DesubTree := (DG 0 0)
private theorem d420_ok : checkDesubTree certSigmaS1Tbl h404_st ((A0.setP 0 0).setS 1 2) d420 = true := rfl
private def d418_l2 : List DesubTree := d420 :: d418_l3
private theorem d418_l2_ok : checkDesubChildren certSigmaS1Tbl h404_st (A0.setP 0 0) 1 T 2 d418_l2 = true := checkDesubChildren_cons_of d420_ok d418_l3_ok
private def d421 : DesubTree := (DG 0 0)
private theorem d421_ok : checkDesubTree certSigmaS1Tbl h404_st ((A0.setP 0 0).setS 1 1) d421 = true := rfl
private def d418_l1 : List DesubTree := d421 :: d418_l2
private theorem d418_l1_ok : checkDesubChildren certSigmaS1Tbl h404_st (A0.setP 0 0) 1 T 1 d418_l1 = true := checkDesubChildren_cons_of d421_ok d418_l2_ok
private def d422 : DesubTree := (DG 0 0)
private theorem d422_ok : checkDesubTree certSigmaS1Tbl h404_st ((A0.setP 0 0).setS 1 0) d422 = true := rfl
private def d418_l0 : List DesubTree := d422 :: d418_l1
private theorem d418_l0_ok : checkDesubChildren certSigmaS1Tbl h404_st (A0.setP 0 0) 1 T 0 d418_l0 = true := checkDesubChildren_cons_of d422_ok d418_l1_ok
private def d418 : DesubTree := BS 1 d418_l0
private theorem d418_ok : checkDesubTree certSigmaS1Tbl h404_st (A0.setP 0 0) d418 = true := checkDesubTree_branchS_of rfl d418_l0_ok
private def d405_l0 : List DesubTree := d418 :: d405_l1
private theorem d405_l0_ok : checkDesubChildren certSigmaS1Tbl h404_st A0 0 F 0 d405_l0 = true := checkDesubChildren_cons_of d418_ok d405_l1_ok
private def d405 : DesubTree := BP 0 d405_l0
private theorem d405_ok : checkDesubTree certSigmaS1Tbl h404_st A0 d405 = true := checkDesubTree_branchP_of rfl d405_l0_ok
private def h404 : HereWit := HD d405
private theorem h404_ok : checkHereWit certSigmaS1Tbl st_2067 3 [T,F,F,T,F,T,T,F,F] h404 = true := checkHereWit_deadDesub_of (st' := h404_st) rfl d405_ok
private def h424_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F,F,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,F,T,F,T,T,F,F,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,F,T,F,T,T,F,F,T]] [] [F])] 7)
private def d425_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d425_tl_ok : checkDesubChildren certSigmaS1Tbl h424_st A0 0 F 7 d425_tl = true := rfl
private def d426 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d426_ok : checkDesubTree certSigmaS1Tbl h424_st (A0.setP 0 6) d426 = true := rfl
private def d425_l6 : List DesubTree := d426 :: d425_tl
private theorem d425_l6_ok : checkDesubChildren certSigmaS1Tbl h424_st A0 0 F 6 d425_l6 = true := checkDesubChildren_cons_of d426_ok d425_tl_ok
private def d427 : DesubTree := (DR 0)
private theorem d427_ok : checkDesubTree certSigmaS1Tbl h424_st (A0.setP 0 5) d427 = true := rfl
private def d425_l5 : List DesubTree := d427 :: d425_l6
private theorem d425_l5_ok : checkDesubChildren certSigmaS1Tbl h424_st A0 0 F 5 d425_l5 = true := checkDesubChildren_cons_of d427_ok d425_l6_ok
private def d428 : DesubTree := (DR 0)
private theorem d428_ok : checkDesubTree certSigmaS1Tbl h424_st (A0.setP 0 4) d428 = true := rfl
private def d425_l4 : List DesubTree := d428 :: d425_l5
private theorem d425_l4_ok : checkDesubChildren certSigmaS1Tbl h424_st A0 0 F 4 d425_l4 = true := checkDesubChildren_cons_of d428_ok d425_l5_ok
private def d429 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d429_ok : checkDesubTree certSigmaS1Tbl h424_st (A0.setP 0 3) d429 = true := rfl
private def d425_l3 : List DesubTree := d429 :: d425_l4
private theorem d425_l3_ok : checkDesubChildren certSigmaS1Tbl h424_st A0 0 F 3 d425_l3 = true := checkDesubChildren_cons_of d429_ok d425_l4_ok
private def d430 : DesubTree := (DR 0)
private theorem d430_ok : checkDesubTree certSigmaS1Tbl h424_st (A0.setP 0 2) d430 = true := rfl
private def d425_l2 : List DesubTree := d430 :: d425_l3
private theorem d425_l2_ok : checkDesubChildren certSigmaS1Tbl h424_st A0 0 F 2 d425_l2 = true := checkDesubChildren_cons_of d430_ok d425_l3_ok
private def d431_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d431_tl_ok : checkDesubChildren certSigmaS1Tbl h424_st (A0.setP 0 1) 1 T 6 d431_tl = true := rfl
private def d432 : DesubTree := (DG 0 0)
private theorem d432_ok : checkDesubTree certSigmaS1Tbl h424_st ((A0.setP 0 1).setS 1 5) d432 = true := rfl
private def d431_l5 : List DesubTree := d432 :: d431_tl
private theorem d431_l5_ok : checkDesubChildren certSigmaS1Tbl h424_st (A0.setP 0 1) 1 T 5 d431_l5 = true := checkDesubChildren_cons_of d432_ok d431_tl_ok
private def d433 : DesubTree := (DG 0 0)
private theorem d433_ok : checkDesubTree certSigmaS1Tbl h424_st ((A0.setP 0 1).setS 1 4) d433 = true := rfl
private def d431_l4 : List DesubTree := d433 :: d431_l5
private theorem d431_l4_ok : checkDesubChildren certSigmaS1Tbl h424_st (A0.setP 0 1) 1 T 4 d431_l4 = true := checkDesubChildren_cons_of d433_ok d431_l5_ok
private def d434 : DesubTree := (DG 0 0)
private theorem d434_ok : checkDesubTree certSigmaS1Tbl h424_st ((A0.setP 0 1).setS 1 3) d434 = true := rfl
private def d431_l3 : List DesubTree := d434 :: d431_l4
private theorem d431_l3_ok : checkDesubChildren certSigmaS1Tbl h424_st (A0.setP 0 1) 1 T 3 d431_l3 = true := checkDesubChildren_cons_of d434_ok d431_l4_ok
private def d435 : DesubTree := (DG 0 0)
private theorem d435_ok : checkDesubTree certSigmaS1Tbl h424_st ((A0.setP 0 1).setS 1 2) d435 = true := rfl
private def d431_l2 : List DesubTree := d435 :: d431_l3
private theorem d431_l2_ok : checkDesubChildren certSigmaS1Tbl h424_st (A0.setP 0 1) 1 T 2 d431_l2 = true := checkDesubChildren_cons_of d435_ok d431_l3_ok
private def d436 : DesubTree := (DG 0 0)
private theorem d436_ok : checkDesubTree certSigmaS1Tbl h424_st ((A0.setP 0 1).setS 1 1) d436 = true := rfl
private def d431_l1 : List DesubTree := d436 :: d431_l2
private theorem d431_l1_ok : checkDesubChildren certSigmaS1Tbl h424_st (A0.setP 0 1) 1 T 1 d431_l1 = true := checkDesubChildren_cons_of d436_ok d431_l2_ok
private def d437 : DesubTree := (DG 0 0)
private theorem d437_ok : checkDesubTree certSigmaS1Tbl h424_st ((A0.setP 0 1).setS 1 0) d437 = true := rfl
private def d431_l0 : List DesubTree := d437 :: d431_l1
private theorem d431_l0_ok : checkDesubChildren certSigmaS1Tbl h424_st (A0.setP 0 1) 1 T 0 d431_l0 = true := checkDesubChildren_cons_of d437_ok d431_l1_ok
private def d431 : DesubTree := BS 1 d431_l0
private theorem d431_ok : checkDesubTree certSigmaS1Tbl h424_st (A0.setP 0 1) d431 = true := checkDesubTree_branchS_of rfl d431_l0_ok
private def d425_l1 : List DesubTree := d431 :: d425_l2
private theorem d425_l1_ok : checkDesubChildren certSigmaS1Tbl h424_st A0 0 F 1 d425_l1 = true := checkDesubChildren_cons_of d431_ok d425_l2_ok
private def d438_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d438_tl_ok : checkDesubChildren certSigmaS1Tbl h424_st (A0.setP 0 0) 1 T 4 d438_tl = true := rfl
private def d439 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d439_ok : checkDesubTree certSigmaS1Tbl h424_st ((A0.setP 0 0).setS 1 3) d439 = true := rfl
private def d438_l3 : List DesubTree := d439 :: d438_tl
private theorem d438_l3_ok : checkDesubChildren certSigmaS1Tbl h424_st (A0.setP 0 0) 1 T 3 d438_l3 = true := checkDesubChildren_cons_of d439_ok d438_tl_ok
private def d440 : DesubTree := (DG 0 0)
private theorem d440_ok : checkDesubTree certSigmaS1Tbl h424_st ((A0.setP 0 0).setS 1 2) d440 = true := rfl
private def d438_l2 : List DesubTree := d440 :: d438_l3
private theorem d438_l2_ok : checkDesubChildren certSigmaS1Tbl h424_st (A0.setP 0 0) 1 T 2 d438_l2 = true := checkDesubChildren_cons_of d440_ok d438_l3_ok
private def d441 : DesubTree := (DG 0 0)
private theorem d441_ok : checkDesubTree certSigmaS1Tbl h424_st ((A0.setP 0 0).setS 1 1) d441 = true := rfl
private def d438_l1 : List DesubTree := d441 :: d438_l2
private theorem d438_l1_ok : checkDesubChildren certSigmaS1Tbl h424_st (A0.setP 0 0) 1 T 1 d438_l1 = true := checkDesubChildren_cons_of d441_ok d438_l2_ok
private def d442 : DesubTree := (DG 0 0)
private theorem d442_ok : checkDesubTree certSigmaS1Tbl h424_st ((A0.setP 0 0).setS 1 0) d442 = true := rfl
private def d438_l0 : List DesubTree := d442 :: d438_l1
private theorem d438_l0_ok : checkDesubChildren certSigmaS1Tbl h424_st (A0.setP 0 0) 1 T 0 d438_l0 = true := checkDesubChildren_cons_of d442_ok d438_l1_ok
private def d438 : DesubTree := BS 1 d438_l0
private theorem d438_ok : checkDesubTree certSigmaS1Tbl h424_st (A0.setP 0 0) d438 = true := checkDesubTree_branchS_of rfl d438_l0_ok
private def d425_l0 : List DesubTree := d438 :: d425_l1
private theorem d425_l0_ok : checkDesubChildren certSigmaS1Tbl h424_st A0 0 F 0 d425_l0 = true := checkDesubChildren_cons_of d438_ok d425_l1_ok
private def d425 : DesubTree := BP 0 d425_l0
private theorem d425_ok : checkDesubTree certSigmaS1Tbl h424_st A0 d425 = true := checkDesubTree_branchP_of rfl d425_l0_ok
private def h424 : HereWit := HD d425
private theorem h424_ok : checkHereWit certSigmaS1Tbl st_2067 3 [F,T,F,F,T,F,T,T,F,F] h424 = true := checkHereWit_deadDesub_of (st' := h424_st) rfl d425_ok
private def t443 : ShortTree := (SN (some (DF 2)) PF (SL (DF 2)))
private theorem t443_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,F,T,F,F,T,F,T,T,F,F] t443 = true := rfl
private def t444 : ShortTree := PF
private theorem t444_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,F,T,F,F,T,F,T,T,F,F] t444 = true := rfl
private def t423 : ShortTree := SN (some h424) t443 t444
private theorem t423_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,T,F,F,T,F,T,T,F,F] t423 = true := checkShortTree_node_of h424_ok t443_ok t444_ok
private def h446_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,T,T,F,F,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,F,T,T,F,F,T]] [] [F])] 7)
private def d447_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d447_tl_ok : checkDesubChildren certSigmaS1Tbl h446_st A0 0 F 7 d447_tl = true := rfl
private def d448 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d448_ok : checkDesubTree certSigmaS1Tbl h446_st (A0.setP 0 6) d448 = true := rfl
private def d447_l6 : List DesubTree := d448 :: d447_tl
private theorem d447_l6_ok : checkDesubChildren certSigmaS1Tbl h446_st A0 0 F 6 d447_l6 = true := checkDesubChildren_cons_of d448_ok d447_tl_ok
private def d449 : DesubTree := (DR 0)
private theorem d449_ok : checkDesubTree certSigmaS1Tbl h446_st (A0.setP 0 5) d449 = true := rfl
private def d447_l5 : List DesubTree := d449 :: d447_l6
private theorem d447_l5_ok : checkDesubChildren certSigmaS1Tbl h446_st A0 0 F 5 d447_l5 = true := checkDesubChildren_cons_of d449_ok d447_l6_ok
private def d450 : DesubTree := (DR 0)
private theorem d450_ok : checkDesubTree certSigmaS1Tbl h446_st (A0.setP 0 4) d450 = true := rfl
private def d447_l4 : List DesubTree := d450 :: d447_l5
private theorem d447_l4_ok : checkDesubChildren certSigmaS1Tbl h446_st A0 0 F 4 d447_l4 = true := checkDesubChildren_cons_of d450_ok d447_l5_ok
private def d451 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d451_ok : checkDesubTree certSigmaS1Tbl h446_st (A0.setP 0 3) d451 = true := rfl
private def d447_l3 : List DesubTree := d451 :: d447_l4
private theorem d447_l3_ok : checkDesubChildren certSigmaS1Tbl h446_st A0 0 F 3 d447_l3 = true := checkDesubChildren_cons_of d451_ok d447_l4_ok
private def d452 : DesubTree := (DR 0)
private theorem d452_ok : checkDesubTree certSigmaS1Tbl h446_st (A0.setP 0 2) d452 = true := rfl
private def d447_l2 : List DesubTree := d452 :: d447_l3
private theorem d447_l2_ok : checkDesubChildren certSigmaS1Tbl h446_st A0 0 F 2 d447_l2 = true := checkDesubChildren_cons_of d452_ok d447_l3_ok
private def d453_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d453_tl_ok : checkDesubChildren certSigmaS1Tbl h446_st (A0.setP 0 1) 1 T 6 d453_tl = true := rfl
private def d454 : DesubTree := (DG 0 0)
private theorem d454_ok : checkDesubTree certSigmaS1Tbl h446_st ((A0.setP 0 1).setS 1 5) d454 = true := rfl
private def d453_l5 : List DesubTree := d454 :: d453_tl
private theorem d453_l5_ok : checkDesubChildren certSigmaS1Tbl h446_st (A0.setP 0 1) 1 T 5 d453_l5 = true := checkDesubChildren_cons_of d454_ok d453_tl_ok
private def d455 : DesubTree := (DG 0 0)
private theorem d455_ok : checkDesubTree certSigmaS1Tbl h446_st ((A0.setP 0 1).setS 1 4) d455 = true := rfl
private def d453_l4 : List DesubTree := d455 :: d453_l5
private theorem d453_l4_ok : checkDesubChildren certSigmaS1Tbl h446_st (A0.setP 0 1) 1 T 4 d453_l4 = true := checkDesubChildren_cons_of d455_ok d453_l5_ok
private def d456 : DesubTree := (DG 0 0)
private theorem d456_ok : checkDesubTree certSigmaS1Tbl h446_st ((A0.setP 0 1).setS 1 3) d456 = true := rfl
private def d453_l3 : List DesubTree := d456 :: d453_l4
private theorem d453_l3_ok : checkDesubChildren certSigmaS1Tbl h446_st (A0.setP 0 1) 1 T 3 d453_l3 = true := checkDesubChildren_cons_of d456_ok d453_l4_ok
private def d457 : DesubTree := (DG 0 0)
private theorem d457_ok : checkDesubTree certSigmaS1Tbl h446_st ((A0.setP 0 1).setS 1 2) d457 = true := rfl
private def d453_l2 : List DesubTree := d457 :: d453_l3
private theorem d453_l2_ok : checkDesubChildren certSigmaS1Tbl h446_st (A0.setP 0 1) 1 T 2 d453_l2 = true := checkDesubChildren_cons_of d457_ok d453_l3_ok
private def d458 : DesubTree := (DG 0 0)
private theorem d458_ok : checkDesubTree certSigmaS1Tbl h446_st ((A0.setP 0 1).setS 1 1) d458 = true := rfl
private def d453_l1 : List DesubTree := d458 :: d453_l2
private theorem d453_l1_ok : checkDesubChildren certSigmaS1Tbl h446_st (A0.setP 0 1) 1 T 1 d453_l1 = true := checkDesubChildren_cons_of d458_ok d453_l2_ok
private def d459 : DesubTree := (DG 0 0)
private theorem d459_ok : checkDesubTree certSigmaS1Tbl h446_st ((A0.setP 0 1).setS 1 0) d459 = true := rfl
private def d453_l0 : List DesubTree := d459 :: d453_l1
private theorem d453_l0_ok : checkDesubChildren certSigmaS1Tbl h446_st (A0.setP 0 1) 1 T 0 d453_l0 = true := checkDesubChildren_cons_of d459_ok d453_l1_ok
private def d453 : DesubTree := BS 1 d453_l0
private theorem d453_ok : checkDesubTree certSigmaS1Tbl h446_st (A0.setP 0 1) d453 = true := checkDesubTree_branchS_of rfl d453_l0_ok
private def d447_l1 : List DesubTree := d453 :: d447_l2
private theorem d447_l1_ok : checkDesubChildren certSigmaS1Tbl h446_st A0 0 F 1 d447_l1 = true := checkDesubChildren_cons_of d453_ok d447_l2_ok
private def d460_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d460_tl_ok : checkDesubChildren certSigmaS1Tbl h446_st (A0.setP 0 0) 1 T 4 d460_tl = true := rfl
private def d461 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d461_ok : checkDesubTree certSigmaS1Tbl h446_st ((A0.setP 0 0).setS 1 3) d461 = true := rfl
private def d460_l3 : List DesubTree := d461 :: d460_tl
private theorem d460_l3_ok : checkDesubChildren certSigmaS1Tbl h446_st (A0.setP 0 0) 1 T 3 d460_l3 = true := checkDesubChildren_cons_of d461_ok d460_tl_ok
private def d462 : DesubTree := (DG 0 0)
private theorem d462_ok : checkDesubTree certSigmaS1Tbl h446_st ((A0.setP 0 0).setS 1 2) d462 = true := rfl
private def d460_l2 : List DesubTree := d462 :: d460_l3
private theorem d460_l2_ok : checkDesubChildren certSigmaS1Tbl h446_st (A0.setP 0 0) 1 T 2 d460_l2 = true := checkDesubChildren_cons_of d462_ok d460_l3_ok
private def d463 : DesubTree := (DG 0 0)
private theorem d463_ok : checkDesubTree certSigmaS1Tbl h446_st ((A0.setP 0 0).setS 1 1) d463 = true := rfl
private def d460_l1 : List DesubTree := d463 :: d460_l2
private theorem d460_l1_ok : checkDesubChildren certSigmaS1Tbl h446_st (A0.setP 0 0) 1 T 1 d460_l1 = true := checkDesubChildren_cons_of d463_ok d460_l2_ok
private def d464 : DesubTree := (DG 0 0)
private theorem d464_ok : checkDesubTree certSigmaS1Tbl h446_st ((A0.setP 0 0).setS 1 0) d464 = true := rfl
private def d460_l0 : List DesubTree := d464 :: d460_l1
private theorem d460_l0_ok : checkDesubChildren certSigmaS1Tbl h446_st (A0.setP 0 0) 1 T 0 d460_l0 = true := checkDesubChildren_cons_of d464_ok d460_l1_ok
private def d460 : DesubTree := BS 1 d460_l0
private theorem d460_ok : checkDesubTree certSigmaS1Tbl h446_st (A0.setP 0 0) d460 = true := checkDesubTree_branchS_of rfl d460_l0_ok
private def d447_l0 : List DesubTree := d460 :: d447_l1
private theorem d447_l0_ok : checkDesubChildren certSigmaS1Tbl h446_st A0 0 F 0 d447_l0 = true := checkDesubChildren_cons_of d460_ok d447_l1_ok
private def d447 : DesubTree := BP 0 d447_l0
private theorem d447_ok : checkDesubTree certSigmaS1Tbl h446_st A0 d447 = true := checkDesubTree_branchP_of rfl d447_l0_ok
private def h446 : HereWit := HD d447
private theorem h446_ok : checkHereWit certSigmaS1Tbl st_2067 3 [T,T,F,F,T,F,T,T,F,F] h446 = true := checkHereWit_deadDesub_of (st' := h446_st) rfl d447_ok
private def h466 : HereWit := (DF 2)
private theorem h466_ok : checkHereWit certSigmaS1Tbl st_2067 3 [F,T,T,F,F,T,F,T,T,F,F] h466 = true := rfl
private def t467 : ShortTree := PF
private theorem t467_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,F,T,T,F,F,T,F,T,T,F,F] t467 = true := rfl
private def h469_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F,F,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T,F,F,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,T,T,F,F,T,F,T,T,F,F,T]] [] [F])] 7)
private def d470_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d470_tl_ok : checkDesubChildren certSigmaS1Tbl h469_st A0 0 F 7 d470_tl = true := rfl
private def d471 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d471_ok : checkDesubTree certSigmaS1Tbl h469_st (A0.setP 0 6) d471 = true := rfl
private def d470_l6 : List DesubTree := d471 :: d470_tl
private theorem d470_l6_ok : checkDesubChildren certSigmaS1Tbl h469_st A0 0 F 6 d470_l6 = true := checkDesubChildren_cons_of d471_ok d470_tl_ok
private def d472 : DesubTree := (DR 0)
private theorem d472_ok : checkDesubTree certSigmaS1Tbl h469_st (A0.setP 0 5) d472 = true := rfl
private def d470_l5 : List DesubTree := d472 :: d470_l6
private theorem d470_l5_ok : checkDesubChildren certSigmaS1Tbl h469_st A0 0 F 5 d470_l5 = true := checkDesubChildren_cons_of d472_ok d470_l6_ok
private def d473 : DesubTree := (DR 0)
private theorem d473_ok : checkDesubTree certSigmaS1Tbl h469_st (A0.setP 0 4) d473 = true := rfl
private def d470_l4 : List DesubTree := d473 :: d470_l5
private theorem d470_l4_ok : checkDesubChildren certSigmaS1Tbl h469_st A0 0 F 4 d470_l4 = true := checkDesubChildren_cons_of d473_ok d470_l5_ok
private def d474 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d474_ok : checkDesubTree certSigmaS1Tbl h469_st (A0.setP 0 3) d474 = true := rfl
private def d470_l3 : List DesubTree := d474 :: d470_l4
private theorem d470_l3_ok : checkDesubChildren certSigmaS1Tbl h469_st A0 0 F 3 d470_l3 = true := checkDesubChildren_cons_of d474_ok d470_l4_ok
private def d475 : DesubTree := (DR 0)
private theorem d475_ok : checkDesubTree certSigmaS1Tbl h469_st (A0.setP 0 2) d475 = true := rfl
private def d470_l2 : List DesubTree := d475 :: d470_l3
private theorem d470_l2_ok : checkDesubChildren certSigmaS1Tbl h469_st A0 0 F 2 d470_l2 = true := checkDesubChildren_cons_of d475_ok d470_l3_ok
private def d476_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d476_tl_ok : checkDesubChildren certSigmaS1Tbl h469_st (A0.setP 0 1) 1 T 6 d476_tl = true := rfl
private def d477 : DesubTree := (DG 0 0)
private theorem d477_ok : checkDesubTree certSigmaS1Tbl h469_st ((A0.setP 0 1).setS 1 5) d477 = true := rfl
private def d476_l5 : List DesubTree := d477 :: d476_tl
private theorem d476_l5_ok : checkDesubChildren certSigmaS1Tbl h469_st (A0.setP 0 1) 1 T 5 d476_l5 = true := checkDesubChildren_cons_of d477_ok d476_tl_ok
private def d478 : DesubTree := (DG 0 0)
private theorem d478_ok : checkDesubTree certSigmaS1Tbl h469_st ((A0.setP 0 1).setS 1 4) d478 = true := rfl
private def d476_l4 : List DesubTree := d478 :: d476_l5
private theorem d476_l4_ok : checkDesubChildren certSigmaS1Tbl h469_st (A0.setP 0 1) 1 T 4 d476_l4 = true := checkDesubChildren_cons_of d478_ok d476_l5_ok
private def d479 : DesubTree := (DG 0 0)
private theorem d479_ok : checkDesubTree certSigmaS1Tbl h469_st ((A0.setP 0 1).setS 1 3) d479 = true := rfl
private def d476_l3 : List DesubTree := d479 :: d476_l4
private theorem d476_l3_ok : checkDesubChildren certSigmaS1Tbl h469_st (A0.setP 0 1) 1 T 3 d476_l3 = true := checkDesubChildren_cons_of d479_ok d476_l4_ok
private def d480 : DesubTree := (DG 0 0)
private theorem d480_ok : checkDesubTree certSigmaS1Tbl h469_st ((A0.setP 0 1).setS 1 2) d480 = true := rfl
private def d476_l2 : List DesubTree := d480 :: d476_l3
private theorem d476_l2_ok : checkDesubChildren certSigmaS1Tbl h469_st (A0.setP 0 1) 1 T 2 d476_l2 = true := checkDesubChildren_cons_of d480_ok d476_l3_ok
private def d481 : DesubTree := (DG 0 0)
private theorem d481_ok : checkDesubTree certSigmaS1Tbl h469_st ((A0.setP 0 1).setS 1 1) d481 = true := rfl
private def d476_l1 : List DesubTree := d481 :: d476_l2
private theorem d476_l1_ok : checkDesubChildren certSigmaS1Tbl h469_st (A0.setP 0 1) 1 T 1 d476_l1 = true := checkDesubChildren_cons_of d481_ok d476_l2_ok
private def d482 : DesubTree := (DG 0 0)
private theorem d482_ok : checkDesubTree certSigmaS1Tbl h469_st ((A0.setP 0 1).setS 1 0) d482 = true := rfl
private def d476_l0 : List DesubTree := d482 :: d476_l1
private theorem d476_l0_ok : checkDesubChildren certSigmaS1Tbl h469_st (A0.setP 0 1) 1 T 0 d476_l0 = true := checkDesubChildren_cons_of d482_ok d476_l1_ok
private def d476 : DesubTree := BS 1 d476_l0
private theorem d476_ok : checkDesubTree certSigmaS1Tbl h469_st (A0.setP 0 1) d476 = true := checkDesubTree_branchS_of rfl d476_l0_ok
private def d470_l1 : List DesubTree := d476 :: d470_l2
private theorem d470_l1_ok : checkDesubChildren certSigmaS1Tbl h469_st A0 0 F 1 d470_l1 = true := checkDesubChildren_cons_of d476_ok d470_l2_ok
private def d483_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d483_tl_ok : checkDesubChildren certSigmaS1Tbl h469_st (A0.setP 0 0) 1 T 4 d483_tl = true := rfl
private def d484 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d484_ok : checkDesubTree certSigmaS1Tbl h469_st ((A0.setP 0 0).setS 1 3) d484 = true := rfl
private def d483_l3 : List DesubTree := d484 :: d483_tl
private theorem d483_l3_ok : checkDesubChildren certSigmaS1Tbl h469_st (A0.setP 0 0) 1 T 3 d483_l3 = true := checkDesubChildren_cons_of d484_ok d483_tl_ok
private def d485 : DesubTree := (DG 0 0)
private theorem d485_ok : checkDesubTree certSigmaS1Tbl h469_st ((A0.setP 0 0).setS 1 2) d485 = true := rfl
private def d483_l2 : List DesubTree := d485 :: d483_l3
private theorem d483_l2_ok : checkDesubChildren certSigmaS1Tbl h469_st (A0.setP 0 0) 1 T 2 d483_l2 = true := checkDesubChildren_cons_of d485_ok d483_l3_ok
private def d486 : DesubTree := (DG 0 0)
private theorem d486_ok : checkDesubTree certSigmaS1Tbl h469_st ((A0.setP 0 0).setS 1 1) d486 = true := rfl
private def d483_l1 : List DesubTree := d486 :: d483_l2
private theorem d483_l1_ok : checkDesubChildren certSigmaS1Tbl h469_st (A0.setP 0 0) 1 T 1 d483_l1 = true := checkDesubChildren_cons_of d486_ok d483_l2_ok
private def d487 : DesubTree := (DG 0 0)
private theorem d487_ok : checkDesubTree certSigmaS1Tbl h469_st ((A0.setP 0 0).setS 1 0) d487 = true := rfl
private def d483_l0 : List DesubTree := d487 :: d483_l1
private theorem d483_l0_ok : checkDesubChildren certSigmaS1Tbl h469_st (A0.setP 0 0) 1 T 0 d483_l0 = true := checkDesubChildren_cons_of d487_ok d483_l1_ok
private def d483 : DesubTree := BS 1 d483_l0
private theorem d483_ok : checkDesubTree certSigmaS1Tbl h469_st (A0.setP 0 0) d483 = true := checkDesubTree_branchS_of rfl d483_l0_ok
private def d470_l0 : List DesubTree := d483 :: d470_l1
private theorem d470_l0_ok : checkDesubChildren certSigmaS1Tbl h469_st A0 0 F 0 d470_l0 = true := checkDesubChildren_cons_of d483_ok d470_l1_ok
private def d470 : DesubTree := BP 0 d470_l0
private theorem d470_ok : checkDesubTree certSigmaS1Tbl h469_st A0 d470 = true := checkDesubTree_branchP_of rfl d470_l0_ok
private def h469 : HereWit := HD d470
private theorem h469_ok : checkHereWit certSigmaS1Tbl st_2067 3 [T,F,T,T,F,F,T,F,T,T,F,F] h469 = true := checkHereWit_deadDesub_of (st' := h469_st) rfl d470_ok
private def t468 : ShortTree := SL h469
private theorem t468_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,F,T,T,F,F,T,F,T,T,F,F] t468 = true := checkShortTree_leaf_of rfl h469_ok
private def t465 : ShortTree := SN (some h466) t467 t468
private theorem t465_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,T,T,F,F,T,F,T,T,F,F] t465 = true := checkShortTree_node_of h466_ok t467_ok t468_ok
private def t488 : ShortTree := PF
private theorem t488_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,T,T,F,F,T,F,T,T,F,F] t488 = true := rfl
private def t445 : ShortTree := SN (some h446) t465 t488
private theorem t445_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,T,F,F,T,F,T,T,F,F] t445 = true := checkShortTree_node_of h446_ok t465_ok t488_ok
private def t403 : ShortTree := SN (some h404) t423 t445
private theorem t403_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,F,F,T,F,T,T,F,F] t403 = true := checkShortTree_node_of h404_ok t423_ok t445_ok
private def t400 : ShortTree := SN (some h401) t402 t403
private theorem t400_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,F,T,F,T,T,F,F] t400 = true := checkShortTree_node_of h401_ok t402_ok t403_ok
private def t489 : ShortTree := PF
private theorem t489_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,F,T,F,T,T,F,F] t489 = true := rfl
private def t380 : ShortTree := SN (some h381) t400 t489
private theorem t380_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,T,F,T,T,F,F] t380 = true := checkShortTree_node_of h381_ok t400_ok t489_ok
private def t490 : ShortTree := PF
private theorem t490_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,T,F,T,T,F,F] t490 = true := rfl
private def t360 : ShortTree := SN (some h361) t380 t490
private theorem t360_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,F,T,T,F,F] t360 = true := checkShortTree_node_of h361_ok t380_ok t490_ok
private def t182 : ShortTree := SN (some h183) t202 t360
private theorem t182_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,T,T,F,F] t182 = true := checkShortTree_node_of h183_ok t202_ok t360_ok
private def t491 : ShortTree := PF
private theorem t491_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,T,T,F,F] t491 = true := rfl
private def t162 : ShortTree := SN (some h163) t182 t491
private theorem t162_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,T,F,F] t162 = true := checkShortTree_node_of h163_ok t182_ok t491_ok
private def t6 : ShortTree := SN (some h7) t26 t162
private theorem t6_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,F,F] t6 = true := checkShortTree_node_of h7_ok t26_ok t162_ok
private def t3 : ShortTree := SN (some h4) t5 t6
private theorem t3_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,F] t3 = true := checkShortTree_node_of h4_ok t5_ok t6_ok
private def h493_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,T]] [] [F])] 7)
private def d494_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d494_tl_ok : checkDesubChildren certSigmaS1Tbl h493_st A0 0 F 7 d494_tl = true := rfl
private def d495 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d495_ok : checkDesubTree certSigmaS1Tbl h493_st (A0.setP 0 6) d495 = true := rfl
private def d494_l6 : List DesubTree := d495 :: d494_tl
private theorem d494_l6_ok : checkDesubChildren certSigmaS1Tbl h493_st A0 0 F 6 d494_l6 = true := checkDesubChildren_cons_of d495_ok d494_tl_ok
private def d496 : DesubTree := (DR 0)
private theorem d496_ok : checkDesubTree certSigmaS1Tbl h493_st (A0.setP 0 5) d496 = true := rfl
private def d494_l5 : List DesubTree := d496 :: d494_l6
private theorem d494_l5_ok : checkDesubChildren certSigmaS1Tbl h493_st A0 0 F 5 d494_l5 = true := checkDesubChildren_cons_of d496_ok d494_l6_ok
private def d497 : DesubTree := (DR 0)
private theorem d497_ok : checkDesubTree certSigmaS1Tbl h493_st (A0.setP 0 4) d497 = true := rfl
private def d494_l4 : List DesubTree := d497 :: d494_l5
private theorem d494_l4_ok : checkDesubChildren certSigmaS1Tbl h493_st A0 0 F 4 d494_l4 = true := checkDesubChildren_cons_of d497_ok d494_l5_ok
private def d498 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d498_ok : checkDesubTree certSigmaS1Tbl h493_st (A0.setP 0 3) d498 = true := rfl
private def d494_l3 : List DesubTree := d498 :: d494_l4
private theorem d494_l3_ok : checkDesubChildren certSigmaS1Tbl h493_st A0 0 F 3 d494_l3 = true := checkDesubChildren_cons_of d498_ok d494_l4_ok
private def d499 : DesubTree := (DR 0)
private theorem d499_ok : checkDesubTree certSigmaS1Tbl h493_st (A0.setP 0 2) d499 = true := rfl
private def d494_l2 : List DesubTree := d499 :: d494_l3
private theorem d494_l2_ok : checkDesubChildren certSigmaS1Tbl h493_st A0 0 F 2 d494_l2 = true := checkDesubChildren_cons_of d499_ok d494_l3_ok
private def d500_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d500_tl_ok : checkDesubChildren certSigmaS1Tbl h493_st (A0.setP 0 1) 1 T 6 d500_tl = true := rfl
private def d501 : DesubTree := (DG 0 0)
private theorem d501_ok : checkDesubTree certSigmaS1Tbl h493_st ((A0.setP 0 1).setS 1 5) d501 = true := rfl
private def d500_l5 : List DesubTree := d501 :: d500_tl
private theorem d500_l5_ok : checkDesubChildren certSigmaS1Tbl h493_st (A0.setP 0 1) 1 T 5 d500_l5 = true := checkDesubChildren_cons_of d501_ok d500_tl_ok
private def d502 : DesubTree := (DG 0 0)
private theorem d502_ok : checkDesubTree certSigmaS1Tbl h493_st ((A0.setP 0 1).setS 1 4) d502 = true := rfl
private def d500_l4 : List DesubTree := d502 :: d500_l5
private theorem d500_l4_ok : checkDesubChildren certSigmaS1Tbl h493_st (A0.setP 0 1) 1 T 4 d500_l4 = true := checkDesubChildren_cons_of d502_ok d500_l5_ok
private def d503 : DesubTree := (DG 0 0)
private theorem d503_ok : checkDesubTree certSigmaS1Tbl h493_st ((A0.setP 0 1).setS 1 3) d503 = true := rfl
private def d500_l3 : List DesubTree := d503 :: d500_l4
private theorem d500_l3_ok : checkDesubChildren certSigmaS1Tbl h493_st (A0.setP 0 1) 1 T 3 d500_l3 = true := checkDesubChildren_cons_of d503_ok d500_l4_ok
private def d504 : DesubTree := (DG 0 0)
private theorem d504_ok : checkDesubTree certSigmaS1Tbl h493_st ((A0.setP 0 1).setS 1 2) d504 = true := rfl
private def d500_l2 : List DesubTree := d504 :: d500_l3
private theorem d500_l2_ok : checkDesubChildren certSigmaS1Tbl h493_st (A0.setP 0 1) 1 T 2 d500_l2 = true := checkDesubChildren_cons_of d504_ok d500_l3_ok
private def d505 : DesubTree := (DG 0 0)
private theorem d505_ok : checkDesubTree certSigmaS1Tbl h493_st ((A0.setP 0 1).setS 1 1) d505 = true := rfl
private def d500_l1 : List DesubTree := d505 :: d500_l2
private theorem d500_l1_ok : checkDesubChildren certSigmaS1Tbl h493_st (A0.setP 0 1) 1 T 1 d500_l1 = true := checkDesubChildren_cons_of d505_ok d500_l2_ok
private def d506 : DesubTree := (DG 0 0)
private theorem d506_ok : checkDesubTree certSigmaS1Tbl h493_st ((A0.setP 0 1).setS 1 0) d506 = true := rfl
private def d500_l0 : List DesubTree := d506 :: d500_l1
private theorem d500_l0_ok : checkDesubChildren certSigmaS1Tbl h493_st (A0.setP 0 1) 1 T 0 d500_l0 = true := checkDesubChildren_cons_of d506_ok d500_l1_ok
private def d500 : DesubTree := BS 1 d500_l0
private theorem d500_ok : checkDesubTree certSigmaS1Tbl h493_st (A0.setP 0 1) d500 = true := checkDesubTree_branchS_of rfl d500_l0_ok
private def d494_l1 : List DesubTree := d500 :: d494_l2
private theorem d494_l1_ok : checkDesubChildren certSigmaS1Tbl h493_st A0 0 F 1 d494_l1 = true := checkDesubChildren_cons_of d500_ok d494_l2_ok
private def d507_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d507_tl_ok : checkDesubChildren certSigmaS1Tbl h493_st (A0.setP 0 0) 1 T 4 d507_tl = true := rfl
private def d508 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d508_ok : checkDesubTree certSigmaS1Tbl h493_st ((A0.setP 0 0).setS 1 3) d508 = true := rfl
private def d507_l3 : List DesubTree := d508 :: d507_tl
private theorem d507_l3_ok : checkDesubChildren certSigmaS1Tbl h493_st (A0.setP 0 0) 1 T 3 d507_l3 = true := checkDesubChildren_cons_of d508_ok d507_tl_ok
private def d509 : DesubTree := (DG 0 0)
private theorem d509_ok : checkDesubTree certSigmaS1Tbl h493_st ((A0.setP 0 0).setS 1 2) d509 = true := rfl
private def d507_l2 : List DesubTree := d509 :: d507_l3
private theorem d507_l2_ok : checkDesubChildren certSigmaS1Tbl h493_st (A0.setP 0 0) 1 T 2 d507_l2 = true := checkDesubChildren_cons_of d509_ok d507_l3_ok
private def d510 : DesubTree := (DG 0 0)
private theorem d510_ok : checkDesubTree certSigmaS1Tbl h493_st ((A0.setP 0 0).setS 1 1) d510 = true := rfl
private def d507_l1 : List DesubTree := d510 :: d507_l2
private theorem d507_l1_ok : checkDesubChildren certSigmaS1Tbl h493_st (A0.setP 0 0) 1 T 1 d507_l1 = true := checkDesubChildren_cons_of d510_ok d507_l2_ok
private def d511 : DesubTree := (DG 0 0)
private theorem d511_ok : checkDesubTree certSigmaS1Tbl h493_st ((A0.setP 0 0).setS 1 0) d511 = true := rfl
private def d507_l0 : List DesubTree := d511 :: d507_l1
private theorem d507_l0_ok : checkDesubChildren certSigmaS1Tbl h493_st (A0.setP 0 0) 1 T 0 d507_l0 = true := checkDesubChildren_cons_of d511_ok d507_l1_ok
private def d507 : DesubTree := BS 1 d507_l0
private theorem d507_ok : checkDesubTree certSigmaS1Tbl h493_st (A0.setP 0 0) d507 = true := checkDesubTree_branchS_of rfl d507_l0_ok
private def d494_l0 : List DesubTree := d507 :: d494_l1
private theorem d494_l0_ok : checkDesubChildren certSigmaS1Tbl h493_st A0 0 F 0 d494_l0 = true := checkDesubChildren_cons_of d507_ok d494_l1_ok
private def d494 : DesubTree := BP 0 d494_l0
private theorem d494_ok : checkDesubTree certSigmaS1Tbl h493_st A0 d494 = true := checkDesubTree_branchP_of rfl d494_l0_ok
private def h493 : HereWit := HD d494
private theorem h493_ok : checkHereWit certSigmaS1Tbl st_2067 3 [T,F] h493 = true := checkHereWit_deadDesub_of (st' := h493_st) rfl d494_ok
private def h513_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,F,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,T]] [] [F])] 7)
private def d514_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d514_tl_ok : checkDesubChildren certSigmaS1Tbl h513_st A0 0 F 7 d514_tl = true := rfl
private def d515 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d515_ok : checkDesubTree certSigmaS1Tbl h513_st (A0.setP 0 6) d515 = true := rfl
private def d514_l6 : List DesubTree := d515 :: d514_tl
private theorem d514_l6_ok : checkDesubChildren certSigmaS1Tbl h513_st A0 0 F 6 d514_l6 = true := checkDesubChildren_cons_of d515_ok d514_tl_ok
private def d516 : DesubTree := (DR 0)
private theorem d516_ok : checkDesubTree certSigmaS1Tbl h513_st (A0.setP 0 5) d516 = true := rfl
private def d514_l5 : List DesubTree := d516 :: d514_l6
private theorem d514_l5_ok : checkDesubChildren certSigmaS1Tbl h513_st A0 0 F 5 d514_l5 = true := checkDesubChildren_cons_of d516_ok d514_l6_ok
private def d517 : DesubTree := (DR 0)
private theorem d517_ok : checkDesubTree certSigmaS1Tbl h513_st (A0.setP 0 4) d517 = true := rfl
private def d514_l4 : List DesubTree := d517 :: d514_l5
private theorem d514_l4_ok : checkDesubChildren certSigmaS1Tbl h513_st A0 0 F 4 d514_l4 = true := checkDesubChildren_cons_of d517_ok d514_l5_ok
private def d518 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d518_ok : checkDesubTree certSigmaS1Tbl h513_st (A0.setP 0 3) d518 = true := rfl
private def d514_l3 : List DesubTree := d518 :: d514_l4
private theorem d514_l3_ok : checkDesubChildren certSigmaS1Tbl h513_st A0 0 F 3 d514_l3 = true := checkDesubChildren_cons_of d518_ok d514_l4_ok
private def d519 : DesubTree := (DR 0)
private theorem d519_ok : checkDesubTree certSigmaS1Tbl h513_st (A0.setP 0 2) d519 = true := rfl
private def d514_l2 : List DesubTree := d519 :: d514_l3
private theorem d514_l2_ok : checkDesubChildren certSigmaS1Tbl h513_st A0 0 F 2 d514_l2 = true := checkDesubChildren_cons_of d519_ok d514_l3_ok
private def d520_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d520_tl_ok : checkDesubChildren certSigmaS1Tbl h513_st (A0.setP 0 1) 1 T 6 d520_tl = true := rfl
private def d521 : DesubTree := (DG 0 0)
private theorem d521_ok : checkDesubTree certSigmaS1Tbl h513_st ((A0.setP 0 1).setS 1 5) d521 = true := rfl
private def d520_l5 : List DesubTree := d521 :: d520_tl
private theorem d520_l5_ok : checkDesubChildren certSigmaS1Tbl h513_st (A0.setP 0 1) 1 T 5 d520_l5 = true := checkDesubChildren_cons_of d521_ok d520_tl_ok
private def d522 : DesubTree := (DG 0 0)
private theorem d522_ok : checkDesubTree certSigmaS1Tbl h513_st ((A0.setP 0 1).setS 1 4) d522 = true := rfl
private def d520_l4 : List DesubTree := d522 :: d520_l5
private theorem d520_l4_ok : checkDesubChildren certSigmaS1Tbl h513_st (A0.setP 0 1) 1 T 4 d520_l4 = true := checkDesubChildren_cons_of d522_ok d520_l5_ok
private def d523 : DesubTree := (DG 0 0)
private theorem d523_ok : checkDesubTree certSigmaS1Tbl h513_st ((A0.setP 0 1).setS 1 3) d523 = true := rfl
private def d520_l3 : List DesubTree := d523 :: d520_l4
private theorem d520_l3_ok : checkDesubChildren certSigmaS1Tbl h513_st (A0.setP 0 1) 1 T 3 d520_l3 = true := checkDesubChildren_cons_of d523_ok d520_l4_ok
private def d524 : DesubTree := (DG 0 0)
private theorem d524_ok : checkDesubTree certSigmaS1Tbl h513_st ((A0.setP 0 1).setS 1 2) d524 = true := rfl
private def d520_l2 : List DesubTree := d524 :: d520_l3
private theorem d520_l2_ok : checkDesubChildren certSigmaS1Tbl h513_st (A0.setP 0 1) 1 T 2 d520_l2 = true := checkDesubChildren_cons_of d524_ok d520_l3_ok
private def d525 : DesubTree := (DG 0 0)
private theorem d525_ok : checkDesubTree certSigmaS1Tbl h513_st ((A0.setP 0 1).setS 1 1) d525 = true := rfl
private def d520_l1 : List DesubTree := d525 :: d520_l2
private theorem d520_l1_ok : checkDesubChildren certSigmaS1Tbl h513_st (A0.setP 0 1) 1 T 1 d520_l1 = true := checkDesubChildren_cons_of d525_ok d520_l2_ok
private def d526 : DesubTree := (DG 0 0)
private theorem d526_ok : checkDesubTree certSigmaS1Tbl h513_st ((A0.setP 0 1).setS 1 0) d526 = true := rfl
private def d520_l0 : List DesubTree := d526 :: d520_l1
private theorem d520_l0_ok : checkDesubChildren certSigmaS1Tbl h513_st (A0.setP 0 1) 1 T 0 d520_l0 = true := checkDesubChildren_cons_of d526_ok d520_l1_ok
private def d520 : DesubTree := BS 1 d520_l0
private theorem d520_ok : checkDesubTree certSigmaS1Tbl h513_st (A0.setP 0 1) d520 = true := checkDesubTree_branchS_of rfl d520_l0_ok
private def d514_l1 : List DesubTree := d520 :: d514_l2
private theorem d514_l1_ok : checkDesubChildren certSigmaS1Tbl h513_st A0 0 F 1 d514_l1 = true := checkDesubChildren_cons_of d520_ok d514_l2_ok
private def d527_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d527_tl_ok : checkDesubChildren certSigmaS1Tbl h513_st (A0.setP 0 0) 1 T 4 d527_tl = true := rfl
private def d528 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d528_ok : checkDesubTree certSigmaS1Tbl h513_st ((A0.setP 0 0).setS 1 3) d528 = true := rfl
private def d527_l3 : List DesubTree := d528 :: d527_tl
private theorem d527_l3_ok : checkDesubChildren certSigmaS1Tbl h513_st (A0.setP 0 0) 1 T 3 d527_l3 = true := checkDesubChildren_cons_of d528_ok d527_tl_ok
private def d529 : DesubTree := (DG 0 0)
private theorem d529_ok : checkDesubTree certSigmaS1Tbl h513_st ((A0.setP 0 0).setS 1 2) d529 = true := rfl
private def d527_l2 : List DesubTree := d529 :: d527_l3
private theorem d527_l2_ok : checkDesubChildren certSigmaS1Tbl h513_st (A0.setP 0 0) 1 T 2 d527_l2 = true := checkDesubChildren_cons_of d529_ok d527_l3_ok
private def d530 : DesubTree := (DG 0 0)
private theorem d530_ok : checkDesubTree certSigmaS1Tbl h513_st ((A0.setP 0 0).setS 1 1) d530 = true := rfl
private def d527_l1 : List DesubTree := d530 :: d527_l2
private theorem d527_l1_ok : checkDesubChildren certSigmaS1Tbl h513_st (A0.setP 0 0) 1 T 1 d527_l1 = true := checkDesubChildren_cons_of d530_ok d527_l2_ok
private def d531 : DesubTree := (DG 0 0)
private theorem d531_ok : checkDesubTree certSigmaS1Tbl h513_st ((A0.setP 0 0).setS 1 0) d531 = true := rfl
private def d527_l0 : List DesubTree := d531 :: d527_l1
private theorem d527_l0_ok : checkDesubChildren certSigmaS1Tbl h513_st (A0.setP 0 0) 1 T 0 d527_l0 = true := checkDesubChildren_cons_of d531_ok d527_l1_ok
private def d527 : DesubTree := BS 1 d527_l0
private theorem d527_ok : checkDesubTree certSigmaS1Tbl h513_st (A0.setP 0 0) d527 = true := checkDesubTree_branchS_of rfl d527_l0_ok
private def d514_l0 : List DesubTree := d527 :: d514_l1
private theorem d514_l0_ok : checkDesubChildren certSigmaS1Tbl h513_st A0 0 F 0 d514_l0 = true := checkDesubChildren_cons_of d527_ok d514_l1_ok
private def d514 : DesubTree := BP 0 d514_l0
private theorem d514_ok : checkDesubTree certSigmaS1Tbl h513_st A0 d514 = true := checkDesubTree_branchP_of rfl d514_l0_ok
private def h513 : HereWit := HD d514
private theorem h513_ok : checkHereWit certSigmaS1Tbl st_2067 3 [F,T,F] h513 = true := checkHereWit_deadDesub_of (st' := h513_st) rfl d514_ok
private def h533 : HereWit := (DF 2)
private theorem h533_ok : checkHereWit certSigmaS1Tbl st_2067 3 [F,F,T,F] h533 = true := rfl
private def t534 : ShortTree := PF
private theorem t534_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,F,F,T,F] t534 = true := rfl
private def h536 : HereWit := (HS (SW 2490 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h536_ok : checkHereWit certSigmaS1Tbl st_2067 3 [T,F,F,T,F] h536 = true := rfl
private def h538_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,F,F,T,F,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,F,T,F,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,F,T,F,T]] [] [F])] 7)
private def d539_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d539_tl_ok : checkDesubChildren certSigmaS1Tbl h538_st A0 0 F 7 d539_tl = true := rfl
private def d540 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d540_ok : checkDesubTree certSigmaS1Tbl h538_st (A0.setP 0 6) d540 = true := rfl
private def d539_l6 : List DesubTree := d540 :: d539_tl
private theorem d539_l6_ok : checkDesubChildren certSigmaS1Tbl h538_st A0 0 F 6 d539_l6 = true := checkDesubChildren_cons_of d540_ok d539_tl_ok
private def d541 : DesubTree := (DR 0)
private theorem d541_ok : checkDesubTree certSigmaS1Tbl h538_st (A0.setP 0 5) d541 = true := rfl
private def d539_l5 : List DesubTree := d541 :: d539_l6
private theorem d539_l5_ok : checkDesubChildren certSigmaS1Tbl h538_st A0 0 F 5 d539_l5 = true := checkDesubChildren_cons_of d541_ok d539_l6_ok
private def d542 : DesubTree := (DR 0)
private theorem d542_ok : checkDesubTree certSigmaS1Tbl h538_st (A0.setP 0 4) d542 = true := rfl
private def d539_l4 : List DesubTree := d542 :: d539_l5
private theorem d539_l4_ok : checkDesubChildren certSigmaS1Tbl h538_st A0 0 F 4 d539_l4 = true := checkDesubChildren_cons_of d542_ok d539_l5_ok
private def d543 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d543_ok : checkDesubTree certSigmaS1Tbl h538_st (A0.setP 0 3) d543 = true := rfl
private def d539_l3 : List DesubTree := d543 :: d539_l4
private theorem d539_l3_ok : checkDesubChildren certSigmaS1Tbl h538_st A0 0 F 3 d539_l3 = true := checkDesubChildren_cons_of d543_ok d539_l4_ok
private def d544 : DesubTree := (DR 0)
private theorem d544_ok : checkDesubTree certSigmaS1Tbl h538_st (A0.setP 0 2) d544 = true := rfl
private def d539_l2 : List DesubTree := d544 :: d539_l3
private theorem d539_l2_ok : checkDesubChildren certSigmaS1Tbl h538_st A0 0 F 2 d539_l2 = true := checkDesubChildren_cons_of d544_ok d539_l3_ok
private def d545_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d545_tl_ok : checkDesubChildren certSigmaS1Tbl h538_st (A0.setP 0 1) 1 T 6 d545_tl = true := rfl
private def d546 : DesubTree := (DG 0 0)
private theorem d546_ok : checkDesubTree certSigmaS1Tbl h538_st ((A0.setP 0 1).setS 1 5) d546 = true := rfl
private def d545_l5 : List DesubTree := d546 :: d545_tl
private theorem d545_l5_ok : checkDesubChildren certSigmaS1Tbl h538_st (A0.setP 0 1) 1 T 5 d545_l5 = true := checkDesubChildren_cons_of d546_ok d545_tl_ok
private def d547 : DesubTree := (DG 0 0)
private theorem d547_ok : checkDesubTree certSigmaS1Tbl h538_st ((A0.setP 0 1).setS 1 4) d547 = true := rfl
private def d545_l4 : List DesubTree := d547 :: d545_l5
private theorem d545_l4_ok : checkDesubChildren certSigmaS1Tbl h538_st (A0.setP 0 1) 1 T 4 d545_l4 = true := checkDesubChildren_cons_of d547_ok d545_l5_ok
private def d548 : DesubTree := (DG 0 0)
private theorem d548_ok : checkDesubTree certSigmaS1Tbl h538_st ((A0.setP 0 1).setS 1 3) d548 = true := rfl
private def d545_l3 : List DesubTree := d548 :: d545_l4
private theorem d545_l3_ok : checkDesubChildren certSigmaS1Tbl h538_st (A0.setP 0 1) 1 T 3 d545_l3 = true := checkDesubChildren_cons_of d548_ok d545_l4_ok
private def d549 : DesubTree := (DG 0 0)
private theorem d549_ok : checkDesubTree certSigmaS1Tbl h538_st ((A0.setP 0 1).setS 1 2) d549 = true := rfl
private def d545_l2 : List DesubTree := d549 :: d545_l3
private theorem d545_l2_ok : checkDesubChildren certSigmaS1Tbl h538_st (A0.setP 0 1) 1 T 2 d545_l2 = true := checkDesubChildren_cons_of d549_ok d545_l3_ok
private def d550 : DesubTree := (DG 0 0)
private theorem d550_ok : checkDesubTree certSigmaS1Tbl h538_st ((A0.setP 0 1).setS 1 1) d550 = true := rfl
private def d545_l1 : List DesubTree := d550 :: d545_l2
private theorem d545_l1_ok : checkDesubChildren certSigmaS1Tbl h538_st (A0.setP 0 1) 1 T 1 d545_l1 = true := checkDesubChildren_cons_of d550_ok d545_l2_ok
private def d551 : DesubTree := (DG 0 0)
private theorem d551_ok : checkDesubTree certSigmaS1Tbl h538_st ((A0.setP 0 1).setS 1 0) d551 = true := rfl
private def d545_l0 : List DesubTree := d551 :: d545_l1
private theorem d545_l0_ok : checkDesubChildren certSigmaS1Tbl h538_st (A0.setP 0 1) 1 T 0 d545_l0 = true := checkDesubChildren_cons_of d551_ok d545_l1_ok
private def d545 : DesubTree := BS 1 d545_l0
private theorem d545_ok : checkDesubTree certSigmaS1Tbl h538_st (A0.setP 0 1) d545 = true := checkDesubTree_branchS_of rfl d545_l0_ok
private def d539_l1 : List DesubTree := d545 :: d539_l2
private theorem d539_l1_ok : checkDesubChildren certSigmaS1Tbl h538_st A0 0 F 1 d539_l1 = true := checkDesubChildren_cons_of d545_ok d539_l2_ok
private def d552_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d552_tl_ok : checkDesubChildren certSigmaS1Tbl h538_st (A0.setP 0 0) 1 T 4 d552_tl = true := rfl
private def d553 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d553_ok : checkDesubTree certSigmaS1Tbl h538_st ((A0.setP 0 0).setS 1 3) d553 = true := rfl
private def d552_l3 : List DesubTree := d553 :: d552_tl
private theorem d552_l3_ok : checkDesubChildren certSigmaS1Tbl h538_st (A0.setP 0 0) 1 T 3 d552_l3 = true := checkDesubChildren_cons_of d553_ok d552_tl_ok
private def d554 : DesubTree := (DG 0 0)
private theorem d554_ok : checkDesubTree certSigmaS1Tbl h538_st ((A0.setP 0 0).setS 1 2) d554 = true := rfl
private def d552_l2 : List DesubTree := d554 :: d552_l3
private theorem d552_l2_ok : checkDesubChildren certSigmaS1Tbl h538_st (A0.setP 0 0) 1 T 2 d552_l2 = true := checkDesubChildren_cons_of d554_ok d552_l3_ok
private def d555 : DesubTree := (DG 0 0)
private theorem d555_ok : checkDesubTree certSigmaS1Tbl h538_st ((A0.setP 0 0).setS 1 1) d555 = true := rfl
private def d552_l1 : List DesubTree := d555 :: d552_l2
private theorem d552_l1_ok : checkDesubChildren certSigmaS1Tbl h538_st (A0.setP 0 0) 1 T 1 d552_l1 = true := checkDesubChildren_cons_of d555_ok d552_l2_ok
private def d556 : DesubTree := (DG 0 0)
private theorem d556_ok : checkDesubTree certSigmaS1Tbl h538_st ((A0.setP 0 0).setS 1 0) d556 = true := rfl
private def d552_l0 : List DesubTree := d556 :: d552_l1
private theorem d552_l0_ok : checkDesubChildren certSigmaS1Tbl h538_st (A0.setP 0 0) 1 T 0 d552_l0 = true := checkDesubChildren_cons_of d556_ok d552_l1_ok
private def d552 : DesubTree := BS 1 d552_l0
private theorem d552_ok : checkDesubTree certSigmaS1Tbl h538_st (A0.setP 0 0) d552 = true := checkDesubTree_branchS_of rfl d552_l0_ok
private def d539_l0 : List DesubTree := d552 :: d539_l1
private theorem d539_l0_ok : checkDesubChildren certSigmaS1Tbl h538_st A0 0 F 0 d539_l0 = true := checkDesubChildren_cons_of d552_ok d539_l1_ok
private def d539 : DesubTree := BP 0 d539_l0
private theorem d539_ok : checkDesubTree certSigmaS1Tbl h538_st A0 d539 = true := checkDesubTree_branchP_of rfl d539_l0_ok
private def h538 : HereWit := HD d539
private theorem h538_ok : checkHereWit certSigmaS1Tbl st_2067 3 [F,T,F,F,T,F] h538 = true := checkHereWit_deadDesub_of (st' := h538_st) rfl d539_ok
private def h558 : HereWit := (DF 2)
private theorem h558_ok : checkHereWit certSigmaS1Tbl st_2067 3 [F,F,T,F,F,T,F] h558 = true := rfl
private def t559 : ShortTree := PF
private theorem t559_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,F,F,T,F,F,T,F] t559 = true := rfl
private def h561 : HereWit := (DF 2)
private theorem h561_ok : checkHereWit certSigmaS1Tbl st_2067 3 [T,F,F,T,F,F,T,F] h561 = true := rfl
private def t562 : ShortTree := PF
private theorem t562_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,T,F,F,T,F,F,T,F] t562 = true := rfl
private def h564_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,F,F,T,F,T]] [] [F])] 7)
private def d565_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d565_tl_ok : checkDesubChildren certSigmaS1Tbl h564_st A0 0 F 7 d565_tl = true := rfl
private def d566 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d566_ok : checkDesubTree certSigmaS1Tbl h564_st (A0.setP 0 6) d566 = true := rfl
private def d565_l6 : List DesubTree := d566 :: d565_tl
private theorem d565_l6_ok : checkDesubChildren certSigmaS1Tbl h564_st A0 0 F 6 d565_l6 = true := checkDesubChildren_cons_of d566_ok d565_tl_ok
private def d567 : DesubTree := (DR 0)
private theorem d567_ok : checkDesubTree certSigmaS1Tbl h564_st (A0.setP 0 5) d567 = true := rfl
private def d565_l5 : List DesubTree := d567 :: d565_l6
private theorem d565_l5_ok : checkDesubChildren certSigmaS1Tbl h564_st A0 0 F 5 d565_l5 = true := checkDesubChildren_cons_of d567_ok d565_l6_ok
private def d568 : DesubTree := (DR 0)
private theorem d568_ok : checkDesubTree certSigmaS1Tbl h564_st (A0.setP 0 4) d568 = true := rfl
private def d565_l4 : List DesubTree := d568 :: d565_l5
private theorem d565_l4_ok : checkDesubChildren certSigmaS1Tbl h564_st A0 0 F 4 d565_l4 = true := checkDesubChildren_cons_of d568_ok d565_l5_ok
private def d569 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d569_ok : checkDesubTree certSigmaS1Tbl h564_st (A0.setP 0 3) d569 = true := rfl
private def d565_l3 : List DesubTree := d569 :: d565_l4
private theorem d565_l3_ok : checkDesubChildren certSigmaS1Tbl h564_st A0 0 F 3 d565_l3 = true := checkDesubChildren_cons_of d569_ok d565_l4_ok
private def d570 : DesubTree := (DR 0)
private theorem d570_ok : checkDesubTree certSigmaS1Tbl h564_st (A0.setP 0 2) d570 = true := rfl
private def d565_l2 : List DesubTree := d570 :: d565_l3
private theorem d565_l2_ok : checkDesubChildren certSigmaS1Tbl h564_st A0 0 F 2 d565_l2 = true := checkDesubChildren_cons_of d570_ok d565_l3_ok
private def d571_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d571_tl_ok : checkDesubChildren certSigmaS1Tbl h564_st (A0.setP 0 1) 1 T 6 d571_tl = true := rfl
private def d572 : DesubTree := (DG 0 0)
private theorem d572_ok : checkDesubTree certSigmaS1Tbl h564_st ((A0.setP 0 1).setS 1 5) d572 = true := rfl
private def d571_l5 : List DesubTree := d572 :: d571_tl
private theorem d571_l5_ok : checkDesubChildren certSigmaS1Tbl h564_st (A0.setP 0 1) 1 T 5 d571_l5 = true := checkDesubChildren_cons_of d572_ok d571_tl_ok
private def d573 : DesubTree := (DG 0 0)
private theorem d573_ok : checkDesubTree certSigmaS1Tbl h564_st ((A0.setP 0 1).setS 1 4) d573 = true := rfl
private def d571_l4 : List DesubTree := d573 :: d571_l5
private theorem d571_l4_ok : checkDesubChildren certSigmaS1Tbl h564_st (A0.setP 0 1) 1 T 4 d571_l4 = true := checkDesubChildren_cons_of d573_ok d571_l5_ok
private def d574 : DesubTree := (DG 0 0)
private theorem d574_ok : checkDesubTree certSigmaS1Tbl h564_st ((A0.setP 0 1).setS 1 3) d574 = true := rfl
private def d571_l3 : List DesubTree := d574 :: d571_l4
private theorem d571_l3_ok : checkDesubChildren certSigmaS1Tbl h564_st (A0.setP 0 1) 1 T 3 d571_l3 = true := checkDesubChildren_cons_of d574_ok d571_l4_ok
private def d575 : DesubTree := (DG 0 0)
private theorem d575_ok : checkDesubTree certSigmaS1Tbl h564_st ((A0.setP 0 1).setS 1 2) d575 = true := rfl
private def d571_l2 : List DesubTree := d575 :: d571_l3
private theorem d571_l2_ok : checkDesubChildren certSigmaS1Tbl h564_st (A0.setP 0 1) 1 T 2 d571_l2 = true := checkDesubChildren_cons_of d575_ok d571_l3_ok
private def d576 : DesubTree := (DG 0 0)
private theorem d576_ok : checkDesubTree certSigmaS1Tbl h564_st ((A0.setP 0 1).setS 1 1) d576 = true := rfl
private def d571_l1 : List DesubTree := d576 :: d571_l2
private theorem d571_l1_ok : checkDesubChildren certSigmaS1Tbl h564_st (A0.setP 0 1) 1 T 1 d571_l1 = true := checkDesubChildren_cons_of d576_ok d571_l2_ok
private def d577 : DesubTree := (DG 0 0)
private theorem d577_ok : checkDesubTree certSigmaS1Tbl h564_st ((A0.setP 0 1).setS 1 0) d577 = true := rfl
private def d571_l0 : List DesubTree := d577 :: d571_l1
private theorem d571_l0_ok : checkDesubChildren certSigmaS1Tbl h564_st (A0.setP 0 1) 1 T 0 d571_l0 = true := checkDesubChildren_cons_of d577_ok d571_l1_ok
private def d571 : DesubTree := BS 1 d571_l0
private theorem d571_ok : checkDesubTree certSigmaS1Tbl h564_st (A0.setP 0 1) d571 = true := checkDesubTree_branchS_of rfl d571_l0_ok
private def d565_l1 : List DesubTree := d571 :: d565_l2
private theorem d565_l1_ok : checkDesubChildren certSigmaS1Tbl h564_st A0 0 F 1 d565_l1 = true := checkDesubChildren_cons_of d571_ok d565_l2_ok
private def d578_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d578_tl_ok : checkDesubChildren certSigmaS1Tbl h564_st (A0.setP 0 0) 1 T 4 d578_tl = true := rfl
private def d579 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d579_ok : checkDesubTree certSigmaS1Tbl h564_st ((A0.setP 0 0).setS 1 3) d579 = true := rfl
private def d578_l3 : List DesubTree := d579 :: d578_tl
private theorem d578_l3_ok : checkDesubChildren certSigmaS1Tbl h564_st (A0.setP 0 0) 1 T 3 d578_l3 = true := checkDesubChildren_cons_of d579_ok d578_tl_ok
private def d580 : DesubTree := (DG 0 0)
private theorem d580_ok : checkDesubTree certSigmaS1Tbl h564_st ((A0.setP 0 0).setS 1 2) d580 = true := rfl
private def d578_l2 : List DesubTree := d580 :: d578_l3
private theorem d578_l2_ok : checkDesubChildren certSigmaS1Tbl h564_st (A0.setP 0 0) 1 T 2 d578_l2 = true := checkDesubChildren_cons_of d580_ok d578_l3_ok
private def d581 : DesubTree := (DG 0 0)
private theorem d581_ok : checkDesubTree certSigmaS1Tbl h564_st ((A0.setP 0 0).setS 1 1) d581 = true := rfl
private def d578_l1 : List DesubTree := d581 :: d578_l2
private theorem d578_l1_ok : checkDesubChildren certSigmaS1Tbl h564_st (A0.setP 0 0) 1 T 1 d578_l1 = true := checkDesubChildren_cons_of d581_ok d578_l2_ok
private def d582 : DesubTree := (DG 0 0)
private theorem d582_ok : checkDesubTree certSigmaS1Tbl h564_st ((A0.setP 0 0).setS 1 0) d582 = true := rfl
private def d578_l0 : List DesubTree := d582 :: d578_l1
private theorem d578_l0_ok : checkDesubChildren certSigmaS1Tbl h564_st (A0.setP 0 0) 1 T 0 d578_l0 = true := checkDesubChildren_cons_of d582_ok d578_l1_ok
private def d578 : DesubTree := BS 1 d578_l0
private theorem d578_ok : checkDesubTree certSigmaS1Tbl h564_st (A0.setP 0 0) d578 = true := checkDesubTree_branchS_of rfl d578_l0_ok
private def d565_l0 : List DesubTree := d578 :: d565_l1
private theorem d565_l0_ok : checkDesubChildren certSigmaS1Tbl h564_st A0 0 F 0 d565_l0 = true := checkDesubChildren_cons_of d578_ok d565_l1_ok
private def d565 : DesubTree := BP 0 d565_l0
private theorem d565_ok : checkDesubTree certSigmaS1Tbl h564_st A0 d565 = true := checkDesubTree_branchP_of rfl d565_l0_ok
private def h564 : HereWit := HD d565
private theorem h564_ok : checkHereWit certSigmaS1Tbl st_2067 3 [T,T,F,F,T,F,F,T,F] h564 = true := checkHereWit_deadDesub_of (st' := h564_st) rfl d565_ok
private def h584_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,T,F,F,T,F,F,T,F,T]] [] [F])] 7)
private def d585_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d585_tl_ok : checkDesubChildren certSigmaS1Tbl h584_st A0 0 F 7 d585_tl = true := rfl
private def d586 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d586_ok : checkDesubTree certSigmaS1Tbl h584_st (A0.setP 0 6) d586 = true := rfl
private def d585_l6 : List DesubTree := d586 :: d585_tl
private theorem d585_l6_ok : checkDesubChildren certSigmaS1Tbl h584_st A0 0 F 6 d585_l6 = true := checkDesubChildren_cons_of d586_ok d585_tl_ok
private def d587 : DesubTree := (DR 0)
private theorem d587_ok : checkDesubTree certSigmaS1Tbl h584_st (A0.setP 0 5) d587 = true := rfl
private def d585_l5 : List DesubTree := d587 :: d585_l6
private theorem d585_l5_ok : checkDesubChildren certSigmaS1Tbl h584_st A0 0 F 5 d585_l5 = true := checkDesubChildren_cons_of d587_ok d585_l6_ok
private def d588 : DesubTree := (DR 0)
private theorem d588_ok : checkDesubTree certSigmaS1Tbl h584_st (A0.setP 0 4) d588 = true := rfl
private def d585_l4 : List DesubTree := d588 :: d585_l5
private theorem d585_l4_ok : checkDesubChildren certSigmaS1Tbl h584_st A0 0 F 4 d585_l4 = true := checkDesubChildren_cons_of d588_ok d585_l5_ok
private def d589 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d589_ok : checkDesubTree certSigmaS1Tbl h584_st (A0.setP 0 3) d589 = true := rfl
private def d585_l3 : List DesubTree := d589 :: d585_l4
private theorem d585_l3_ok : checkDesubChildren certSigmaS1Tbl h584_st A0 0 F 3 d585_l3 = true := checkDesubChildren_cons_of d589_ok d585_l4_ok
private def d590 : DesubTree := (DR 0)
private theorem d590_ok : checkDesubTree certSigmaS1Tbl h584_st (A0.setP 0 2) d590 = true := rfl
private def d585_l2 : List DesubTree := d590 :: d585_l3
private theorem d585_l2_ok : checkDesubChildren certSigmaS1Tbl h584_st A0 0 F 2 d585_l2 = true := checkDesubChildren_cons_of d590_ok d585_l3_ok
private def d591_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d591_tl_ok : checkDesubChildren certSigmaS1Tbl h584_st (A0.setP 0 1) 1 T 6 d591_tl = true := rfl
private def d592 : DesubTree := (DG 0 0)
private theorem d592_ok : checkDesubTree certSigmaS1Tbl h584_st ((A0.setP 0 1).setS 1 5) d592 = true := rfl
private def d591_l5 : List DesubTree := d592 :: d591_tl
private theorem d591_l5_ok : checkDesubChildren certSigmaS1Tbl h584_st (A0.setP 0 1) 1 T 5 d591_l5 = true := checkDesubChildren_cons_of d592_ok d591_tl_ok
private def d593 : DesubTree := (DG 0 0)
private theorem d593_ok : checkDesubTree certSigmaS1Tbl h584_st ((A0.setP 0 1).setS 1 4) d593 = true := rfl
private def d591_l4 : List DesubTree := d593 :: d591_l5
private theorem d591_l4_ok : checkDesubChildren certSigmaS1Tbl h584_st (A0.setP 0 1) 1 T 4 d591_l4 = true := checkDesubChildren_cons_of d593_ok d591_l5_ok
private def d594 : DesubTree := (DG 0 0)
private theorem d594_ok : checkDesubTree certSigmaS1Tbl h584_st ((A0.setP 0 1).setS 1 3) d594 = true := rfl
private def d591_l3 : List DesubTree := d594 :: d591_l4
private theorem d591_l3_ok : checkDesubChildren certSigmaS1Tbl h584_st (A0.setP 0 1) 1 T 3 d591_l3 = true := checkDesubChildren_cons_of d594_ok d591_l4_ok
private def d595 : DesubTree := (DG 0 0)
private theorem d595_ok : checkDesubTree certSigmaS1Tbl h584_st ((A0.setP 0 1).setS 1 2) d595 = true := rfl
private def d591_l2 : List DesubTree := d595 :: d591_l3
private theorem d591_l2_ok : checkDesubChildren certSigmaS1Tbl h584_st (A0.setP 0 1) 1 T 2 d591_l2 = true := checkDesubChildren_cons_of d595_ok d591_l3_ok
private def d596 : DesubTree := (DG 0 0)
private theorem d596_ok : checkDesubTree certSigmaS1Tbl h584_st ((A0.setP 0 1).setS 1 1) d596 = true := rfl
private def d591_l1 : List DesubTree := d596 :: d591_l2
private theorem d591_l1_ok : checkDesubChildren certSigmaS1Tbl h584_st (A0.setP 0 1) 1 T 1 d591_l1 = true := checkDesubChildren_cons_of d596_ok d591_l2_ok
private def d597 : DesubTree := (DG 0 0)
private theorem d597_ok : checkDesubTree certSigmaS1Tbl h584_st ((A0.setP 0 1).setS 1 0) d597 = true := rfl
private def d591_l0 : List DesubTree := d597 :: d591_l1
private theorem d591_l0_ok : checkDesubChildren certSigmaS1Tbl h584_st (A0.setP 0 1) 1 T 0 d591_l0 = true := checkDesubChildren_cons_of d597_ok d591_l1_ok
private def d591 : DesubTree := BS 1 d591_l0
private theorem d591_ok : checkDesubTree certSigmaS1Tbl h584_st (A0.setP 0 1) d591 = true := checkDesubTree_branchS_of rfl d591_l0_ok
private def d585_l1 : List DesubTree := d591 :: d585_l2
private theorem d585_l1_ok : checkDesubChildren certSigmaS1Tbl h584_st A0 0 F 1 d585_l1 = true := checkDesubChildren_cons_of d591_ok d585_l2_ok
private def d598_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d598_tl_ok : checkDesubChildren certSigmaS1Tbl h584_st (A0.setP 0 0) 1 T 4 d598_tl = true := rfl
private def d599 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d599_ok : checkDesubTree certSigmaS1Tbl h584_st ((A0.setP 0 0).setS 1 3) d599 = true := rfl
private def d598_l3 : List DesubTree := d599 :: d598_tl
private theorem d598_l3_ok : checkDesubChildren certSigmaS1Tbl h584_st (A0.setP 0 0) 1 T 3 d598_l3 = true := checkDesubChildren_cons_of d599_ok d598_tl_ok
private def d600 : DesubTree := (DG 0 0)
private theorem d600_ok : checkDesubTree certSigmaS1Tbl h584_st ((A0.setP 0 0).setS 1 2) d600 = true := rfl
private def d598_l2 : List DesubTree := d600 :: d598_l3
private theorem d598_l2_ok : checkDesubChildren certSigmaS1Tbl h584_st (A0.setP 0 0) 1 T 2 d598_l2 = true := checkDesubChildren_cons_of d600_ok d598_l3_ok
private def d601 : DesubTree := (DG 0 0)
private theorem d601_ok : checkDesubTree certSigmaS1Tbl h584_st ((A0.setP 0 0).setS 1 1) d601 = true := rfl
private def d598_l1 : List DesubTree := d601 :: d598_l2
private theorem d598_l1_ok : checkDesubChildren certSigmaS1Tbl h584_st (A0.setP 0 0) 1 T 1 d598_l1 = true := checkDesubChildren_cons_of d601_ok d598_l2_ok
private def d602 : DesubTree := (DG 0 0)
private theorem d602_ok : checkDesubTree certSigmaS1Tbl h584_st ((A0.setP 0 0).setS 1 0) d602 = true := rfl
private def d598_l0 : List DesubTree := d602 :: d598_l1
private theorem d598_l0_ok : checkDesubChildren certSigmaS1Tbl h584_st (A0.setP 0 0) 1 T 0 d598_l0 = true := checkDesubChildren_cons_of d602_ok d598_l1_ok
private def d598 : DesubTree := BS 1 d598_l0
private theorem d598_ok : checkDesubTree certSigmaS1Tbl h584_st (A0.setP 0 0) d598 = true := checkDesubTree_branchS_of rfl d598_l0_ok
private def d585_l0 : List DesubTree := d598 :: d585_l1
private theorem d585_l0_ok : checkDesubChildren certSigmaS1Tbl h584_st A0 0 F 0 d585_l0 = true := checkDesubChildren_cons_of d598_ok d585_l1_ok
private def d585 : DesubTree := BP 0 d585_l0
private theorem d585_ok : checkDesubTree certSigmaS1Tbl h584_st A0 d585 = true := checkDesubTree_branchP_of rfl d585_l0_ok
private def h584 : HereWit := HD d585
private theorem h584_ok : checkHereWit certSigmaS1Tbl st_2067 3 [F,T,T,F,F,T,F,F,T,F] h584 = true := checkHereWit_deadDesub_of (st' := h584_st) rfl d585_ok
private def t603 : ShortTree := (SN (some (DF 2)) PF (SL (HS (SW 2491 0 1 2 0 [2,0,1,3,5,4,6,7,8]))))
private theorem t603_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,F,T,T,F,F,T,F,F,T,F] t603 = true := rfl
private def t604 : ShortTree := PF
private theorem t604_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,F,T,T,F,F,T,F,F,T,F] t604 = true := rfl
private def t583 : ShortTree := SN (some h584) t603 t604
private theorem t583_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,T,T,F,F,T,F,F,T,F] t583 = true := checkShortTree_node_of h584_ok t603_ok t604_ok
private def t605 : ShortTree := PF
private theorem t605_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,T,T,F,F,T,F,F,T,F] t605 = true := rfl
private def t563 : ShortTree := SN (some h564) t583 t605
private theorem t563_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,T,F,F,T,F,F,T,F] t563 = true := checkShortTree_node_of h564_ok t583_ok t605_ok
private def t560 : ShortTree := SN (some h561) t562 t563
private theorem t560_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,F,F,T,F,F,T,F] t560 = true := checkShortTree_node_of h561_ok t562_ok t563_ok
private def t557 : ShortTree := SN (some h558) t559 t560
private theorem t557_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,F,T,F,F,T,F] t557 = true := checkShortTree_node_of h558_ok t559_ok t560_ok
private def t606 : ShortTree := PF
private theorem t606_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,F,T,F,F,T,F] t606 = true := rfl
private def t537 : ShortTree := SN (some h538) t557 t606
private theorem t537_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,T,F,F,T,F] t537 = true := checkShortTree_node_of h538_ok t557_ok t606_ok
private def h608_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,F,T]] [] [F])] 7)
private def d609_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d609_tl_ok : checkDesubChildren certSigmaS1Tbl h608_st A0 0 F 7 d609_tl = true := rfl
private def d610 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d610_ok : checkDesubTree certSigmaS1Tbl h608_st (A0.setP 0 6) d610 = true := rfl
private def d609_l6 : List DesubTree := d610 :: d609_tl
private theorem d609_l6_ok : checkDesubChildren certSigmaS1Tbl h608_st A0 0 F 6 d609_l6 = true := checkDesubChildren_cons_of d610_ok d609_tl_ok
private def d611 : DesubTree := (DR 0)
private theorem d611_ok : checkDesubTree certSigmaS1Tbl h608_st (A0.setP 0 5) d611 = true := rfl
private def d609_l5 : List DesubTree := d611 :: d609_l6
private theorem d609_l5_ok : checkDesubChildren certSigmaS1Tbl h608_st A0 0 F 5 d609_l5 = true := checkDesubChildren_cons_of d611_ok d609_l6_ok
private def d612 : DesubTree := (DR 0)
private theorem d612_ok : checkDesubTree certSigmaS1Tbl h608_st (A0.setP 0 4) d612 = true := rfl
private def d609_l4 : List DesubTree := d612 :: d609_l5
private theorem d609_l4_ok : checkDesubChildren certSigmaS1Tbl h608_st A0 0 F 4 d609_l4 = true := checkDesubChildren_cons_of d612_ok d609_l5_ok
private def d613 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d613_ok : checkDesubTree certSigmaS1Tbl h608_st (A0.setP 0 3) d613 = true := rfl
private def d609_l3 : List DesubTree := d613 :: d609_l4
private theorem d609_l3_ok : checkDesubChildren certSigmaS1Tbl h608_st A0 0 F 3 d609_l3 = true := checkDesubChildren_cons_of d613_ok d609_l4_ok
private def d614 : DesubTree := (DR 0)
private theorem d614_ok : checkDesubTree certSigmaS1Tbl h608_st (A0.setP 0 2) d614 = true := rfl
private def d609_l2 : List DesubTree := d614 :: d609_l3
private theorem d609_l2_ok : checkDesubChildren certSigmaS1Tbl h608_st A0 0 F 2 d609_l2 = true := checkDesubChildren_cons_of d614_ok d609_l3_ok
private def d615_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d615_tl_ok : checkDesubChildren certSigmaS1Tbl h608_st (A0.setP 0 1) 1 T 6 d615_tl = true := rfl
private def d616 : DesubTree := (DG 0 0)
private theorem d616_ok : checkDesubTree certSigmaS1Tbl h608_st ((A0.setP 0 1).setS 1 5) d616 = true := rfl
private def d615_l5 : List DesubTree := d616 :: d615_tl
private theorem d615_l5_ok : checkDesubChildren certSigmaS1Tbl h608_st (A0.setP 0 1) 1 T 5 d615_l5 = true := checkDesubChildren_cons_of d616_ok d615_tl_ok
private def d617 : DesubTree := (DG 0 0)
private theorem d617_ok : checkDesubTree certSigmaS1Tbl h608_st ((A0.setP 0 1).setS 1 4) d617 = true := rfl
private def d615_l4 : List DesubTree := d617 :: d615_l5
private theorem d615_l4_ok : checkDesubChildren certSigmaS1Tbl h608_st (A0.setP 0 1) 1 T 4 d615_l4 = true := checkDesubChildren_cons_of d617_ok d615_l5_ok
private def d618 : DesubTree := (DG 0 0)
private theorem d618_ok : checkDesubTree certSigmaS1Tbl h608_st ((A0.setP 0 1).setS 1 3) d618 = true := rfl
private def d615_l3 : List DesubTree := d618 :: d615_l4
private theorem d615_l3_ok : checkDesubChildren certSigmaS1Tbl h608_st (A0.setP 0 1) 1 T 3 d615_l3 = true := checkDesubChildren_cons_of d618_ok d615_l4_ok
private def d619 : DesubTree := (DG 0 0)
private theorem d619_ok : checkDesubTree certSigmaS1Tbl h608_st ((A0.setP 0 1).setS 1 2) d619 = true := rfl
private def d615_l2 : List DesubTree := d619 :: d615_l3
private theorem d615_l2_ok : checkDesubChildren certSigmaS1Tbl h608_st (A0.setP 0 1) 1 T 2 d615_l2 = true := checkDesubChildren_cons_of d619_ok d615_l3_ok
private def d620 : DesubTree := (DG 0 0)
private theorem d620_ok : checkDesubTree certSigmaS1Tbl h608_st ((A0.setP 0 1).setS 1 1) d620 = true := rfl
private def d615_l1 : List DesubTree := d620 :: d615_l2
private theorem d615_l1_ok : checkDesubChildren certSigmaS1Tbl h608_st (A0.setP 0 1) 1 T 1 d615_l1 = true := checkDesubChildren_cons_of d620_ok d615_l2_ok
private def d621 : DesubTree := (DG 0 0)
private theorem d621_ok : checkDesubTree certSigmaS1Tbl h608_st ((A0.setP 0 1).setS 1 0) d621 = true := rfl
private def d615_l0 : List DesubTree := d621 :: d615_l1
private theorem d615_l0_ok : checkDesubChildren certSigmaS1Tbl h608_st (A0.setP 0 1) 1 T 0 d615_l0 = true := checkDesubChildren_cons_of d621_ok d615_l1_ok
private def d615 : DesubTree := BS 1 d615_l0
private theorem d615_ok : checkDesubTree certSigmaS1Tbl h608_st (A0.setP 0 1) d615 = true := checkDesubTree_branchS_of rfl d615_l0_ok
private def d609_l1 : List DesubTree := d615 :: d609_l2
private theorem d609_l1_ok : checkDesubChildren certSigmaS1Tbl h608_st A0 0 F 1 d609_l1 = true := checkDesubChildren_cons_of d615_ok d609_l2_ok
private def d622_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d622_tl_ok : checkDesubChildren certSigmaS1Tbl h608_st (A0.setP 0 0) 1 T 4 d622_tl = true := rfl
private def d623 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d623_ok : checkDesubTree certSigmaS1Tbl h608_st ((A0.setP 0 0).setS 1 3) d623 = true := rfl
private def d622_l3 : List DesubTree := d623 :: d622_tl
private theorem d622_l3_ok : checkDesubChildren certSigmaS1Tbl h608_st (A0.setP 0 0) 1 T 3 d622_l3 = true := checkDesubChildren_cons_of d623_ok d622_tl_ok
private def d624 : DesubTree := (DG 0 0)
private theorem d624_ok : checkDesubTree certSigmaS1Tbl h608_st ((A0.setP 0 0).setS 1 2) d624 = true := rfl
private def d622_l2 : List DesubTree := d624 :: d622_l3
private theorem d622_l2_ok : checkDesubChildren certSigmaS1Tbl h608_st (A0.setP 0 0) 1 T 2 d622_l2 = true := checkDesubChildren_cons_of d624_ok d622_l3_ok
private def d625 : DesubTree := (DG 0 0)
private theorem d625_ok : checkDesubTree certSigmaS1Tbl h608_st ((A0.setP 0 0).setS 1 1) d625 = true := rfl
private def d622_l1 : List DesubTree := d625 :: d622_l2
private theorem d622_l1_ok : checkDesubChildren certSigmaS1Tbl h608_st (A0.setP 0 0) 1 T 1 d622_l1 = true := checkDesubChildren_cons_of d625_ok d622_l2_ok
private def d626 : DesubTree := (DG 0 0)
private theorem d626_ok : checkDesubTree certSigmaS1Tbl h608_st ((A0.setP 0 0).setS 1 0) d626 = true := rfl
private def d622_l0 : List DesubTree := d626 :: d622_l1
private theorem d622_l0_ok : checkDesubChildren certSigmaS1Tbl h608_st (A0.setP 0 0) 1 T 0 d622_l0 = true := checkDesubChildren_cons_of d626_ok d622_l1_ok
private def d622 : DesubTree := BS 1 d622_l0
private theorem d622_ok : checkDesubTree certSigmaS1Tbl h608_st (A0.setP 0 0) d622 = true := checkDesubTree_branchS_of rfl d622_l0_ok
private def d609_l0 : List DesubTree := d622 :: d609_l1
private theorem d609_l0_ok : checkDesubChildren certSigmaS1Tbl h608_st A0 0 F 0 d609_l0 = true := checkDesubChildren_cons_of d622_ok d609_l1_ok
private def d609 : DesubTree := BP 0 d609_l0
private theorem d609_ok : checkDesubTree certSigmaS1Tbl h608_st A0 d609 = true := checkDesubTree_branchP_of rfl d609_l0_ok
private def h608 : HereWit := HD d609
private theorem h608_ok : checkHereWit certSigmaS1Tbl st_2067 3 [T,T,F,F,T,F] h608 = true := checkHereWit_deadDesub_of (st' := h608_st) rfl d609_ok
private def h628 : HereWit := (DF 2)
private theorem h628_ok : checkHereWit certSigmaS1Tbl st_2067 3 [F,T,T,F,F,T,F] h628 = true := rfl
private def t629 : ShortTree := (PR 2 2)
private theorem t629_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,F,T,T,F,F,T,F] t629 = true := rfl
private def h631_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,T,T,F,F,T,F,T]] [] [F])] 7)
private def d632_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d632_tl_ok : checkDesubChildren certSigmaS1Tbl h631_st A0 0 F 7 d632_tl = true := rfl
private def d633 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d633_ok : checkDesubTree certSigmaS1Tbl h631_st (A0.setP 0 6) d633 = true := rfl
private def d632_l6 : List DesubTree := d633 :: d632_tl
private theorem d632_l6_ok : checkDesubChildren certSigmaS1Tbl h631_st A0 0 F 6 d632_l6 = true := checkDesubChildren_cons_of d633_ok d632_tl_ok
private def d634 : DesubTree := (DR 0)
private theorem d634_ok : checkDesubTree certSigmaS1Tbl h631_st (A0.setP 0 5) d634 = true := rfl
private def d632_l5 : List DesubTree := d634 :: d632_l6
private theorem d632_l5_ok : checkDesubChildren certSigmaS1Tbl h631_st A0 0 F 5 d632_l5 = true := checkDesubChildren_cons_of d634_ok d632_l6_ok
private def d635 : DesubTree := (DR 0)
private theorem d635_ok : checkDesubTree certSigmaS1Tbl h631_st (A0.setP 0 4) d635 = true := rfl
private def d632_l4 : List DesubTree := d635 :: d632_l5
private theorem d632_l4_ok : checkDesubChildren certSigmaS1Tbl h631_st A0 0 F 4 d632_l4 = true := checkDesubChildren_cons_of d635_ok d632_l5_ok
private def d636 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d636_ok : checkDesubTree certSigmaS1Tbl h631_st (A0.setP 0 3) d636 = true := rfl
private def d632_l3 : List DesubTree := d636 :: d632_l4
private theorem d632_l3_ok : checkDesubChildren certSigmaS1Tbl h631_st A0 0 F 3 d632_l3 = true := checkDesubChildren_cons_of d636_ok d632_l4_ok
private def d637 : DesubTree := (DR 0)
private theorem d637_ok : checkDesubTree certSigmaS1Tbl h631_st (A0.setP 0 2) d637 = true := rfl
private def d632_l2 : List DesubTree := d637 :: d632_l3
private theorem d632_l2_ok : checkDesubChildren certSigmaS1Tbl h631_st A0 0 F 2 d632_l2 = true := checkDesubChildren_cons_of d637_ok d632_l3_ok
private def d638_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d638_tl_ok : checkDesubChildren certSigmaS1Tbl h631_st (A0.setP 0 1) 1 T 6 d638_tl = true := rfl
private def d639 : DesubTree := (DG 0 0)
private theorem d639_ok : checkDesubTree certSigmaS1Tbl h631_st ((A0.setP 0 1).setS 1 5) d639 = true := rfl
private def d638_l5 : List DesubTree := d639 :: d638_tl
private theorem d638_l5_ok : checkDesubChildren certSigmaS1Tbl h631_st (A0.setP 0 1) 1 T 5 d638_l5 = true := checkDesubChildren_cons_of d639_ok d638_tl_ok
private def d640 : DesubTree := (DG 0 0)
private theorem d640_ok : checkDesubTree certSigmaS1Tbl h631_st ((A0.setP 0 1).setS 1 4) d640 = true := rfl
private def d638_l4 : List DesubTree := d640 :: d638_l5
private theorem d638_l4_ok : checkDesubChildren certSigmaS1Tbl h631_st (A0.setP 0 1) 1 T 4 d638_l4 = true := checkDesubChildren_cons_of d640_ok d638_l5_ok
private def d641 : DesubTree := (DG 0 0)
private theorem d641_ok : checkDesubTree certSigmaS1Tbl h631_st ((A0.setP 0 1).setS 1 3) d641 = true := rfl
private def d638_l3 : List DesubTree := d641 :: d638_l4
private theorem d638_l3_ok : checkDesubChildren certSigmaS1Tbl h631_st (A0.setP 0 1) 1 T 3 d638_l3 = true := checkDesubChildren_cons_of d641_ok d638_l4_ok
private def d642 : DesubTree := (DG 0 0)
private theorem d642_ok : checkDesubTree certSigmaS1Tbl h631_st ((A0.setP 0 1).setS 1 2) d642 = true := rfl
private def d638_l2 : List DesubTree := d642 :: d638_l3
private theorem d638_l2_ok : checkDesubChildren certSigmaS1Tbl h631_st (A0.setP 0 1) 1 T 2 d638_l2 = true := checkDesubChildren_cons_of d642_ok d638_l3_ok
private def d643 : DesubTree := (DG 0 0)
private theorem d643_ok : checkDesubTree certSigmaS1Tbl h631_st ((A0.setP 0 1).setS 1 1) d643 = true := rfl
private def d638_l1 : List DesubTree := d643 :: d638_l2
private theorem d638_l1_ok : checkDesubChildren certSigmaS1Tbl h631_st (A0.setP 0 1) 1 T 1 d638_l1 = true := checkDesubChildren_cons_of d643_ok d638_l2_ok
private def d644 : DesubTree := (DG 0 0)
private theorem d644_ok : checkDesubTree certSigmaS1Tbl h631_st ((A0.setP 0 1).setS 1 0) d644 = true := rfl
private def d638_l0 : List DesubTree := d644 :: d638_l1
private theorem d638_l0_ok : checkDesubChildren certSigmaS1Tbl h631_st (A0.setP 0 1) 1 T 0 d638_l0 = true := checkDesubChildren_cons_of d644_ok d638_l1_ok
private def d638 : DesubTree := BS 1 d638_l0
private theorem d638_ok : checkDesubTree certSigmaS1Tbl h631_st (A0.setP 0 1) d638 = true := checkDesubTree_branchS_of rfl d638_l0_ok
private def d632_l1 : List DesubTree := d638 :: d632_l2
private theorem d632_l1_ok : checkDesubChildren certSigmaS1Tbl h631_st A0 0 F 1 d632_l1 = true := checkDesubChildren_cons_of d638_ok d632_l2_ok
private def d645_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d645_tl_ok : checkDesubChildren certSigmaS1Tbl h631_st (A0.setP 0 0) 1 T 4 d645_tl = true := rfl
private def d646 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d646_ok : checkDesubTree certSigmaS1Tbl h631_st ((A0.setP 0 0).setS 1 3) d646 = true := rfl
private def d645_l3 : List DesubTree := d646 :: d645_tl
private theorem d645_l3_ok : checkDesubChildren certSigmaS1Tbl h631_st (A0.setP 0 0) 1 T 3 d645_l3 = true := checkDesubChildren_cons_of d646_ok d645_tl_ok
private def d647 : DesubTree := (DG 0 0)
private theorem d647_ok : checkDesubTree certSigmaS1Tbl h631_st ((A0.setP 0 0).setS 1 2) d647 = true := rfl
private def d645_l2 : List DesubTree := d647 :: d645_l3
private theorem d645_l2_ok : checkDesubChildren certSigmaS1Tbl h631_st (A0.setP 0 0) 1 T 2 d645_l2 = true := checkDesubChildren_cons_of d647_ok d645_l3_ok
private def d648 : DesubTree := (DG 0 0)
private theorem d648_ok : checkDesubTree certSigmaS1Tbl h631_st ((A0.setP 0 0).setS 1 1) d648 = true := rfl
private def d645_l1 : List DesubTree := d648 :: d645_l2
private theorem d645_l1_ok : checkDesubChildren certSigmaS1Tbl h631_st (A0.setP 0 0) 1 T 1 d645_l1 = true := checkDesubChildren_cons_of d648_ok d645_l2_ok
private def d649 : DesubTree := (DG 0 0)
private theorem d649_ok : checkDesubTree certSigmaS1Tbl h631_st ((A0.setP 0 0).setS 1 0) d649 = true := rfl
private def d645_l0 : List DesubTree := d649 :: d645_l1
private theorem d645_l0_ok : checkDesubChildren certSigmaS1Tbl h631_st (A0.setP 0 0) 1 T 0 d645_l0 = true := checkDesubChildren_cons_of d649_ok d645_l1_ok
private def d645 : DesubTree := BS 1 d645_l0
private theorem d645_ok : checkDesubTree certSigmaS1Tbl h631_st (A0.setP 0 0) d645 = true := checkDesubTree_branchS_of rfl d645_l0_ok
private def d632_l0 : List DesubTree := d645 :: d632_l1
private theorem d632_l0_ok : checkDesubChildren certSigmaS1Tbl h631_st A0 0 F 0 d632_l0 = true := checkDesubChildren_cons_of d645_ok d632_l1_ok
private def d632 : DesubTree := BP 0 d632_l0
private theorem d632_ok : checkDesubTree certSigmaS1Tbl h631_st A0 d632 = true := checkDesubTree_branchP_of rfl d632_l0_ok
private def h631 : HereWit := HD d632
private theorem h631_ok : checkHereWit certSigmaS1Tbl st_2067 3 [T,F,T,T,F,F,T,F] h631 = true := checkHereWit_deadDesub_of (st' := h631_st) rfl d632_ok
private def h651_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,T,T,F,F,T,F,T]] [] [F])] 7)
private def d652_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d652_tl_ok : checkDesubChildren certSigmaS1Tbl h651_st A0 0 F 7 d652_tl = true := rfl
private def d653 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d653_ok : checkDesubTree certSigmaS1Tbl h651_st (A0.setP 0 6) d653 = true := rfl
private def d652_l6 : List DesubTree := d653 :: d652_tl
private theorem d652_l6_ok : checkDesubChildren certSigmaS1Tbl h651_st A0 0 F 6 d652_l6 = true := checkDesubChildren_cons_of d653_ok d652_tl_ok
private def d654 : DesubTree := (DR 0)
private theorem d654_ok : checkDesubTree certSigmaS1Tbl h651_st (A0.setP 0 5) d654 = true := rfl
private def d652_l5 : List DesubTree := d654 :: d652_l6
private theorem d652_l5_ok : checkDesubChildren certSigmaS1Tbl h651_st A0 0 F 5 d652_l5 = true := checkDesubChildren_cons_of d654_ok d652_l6_ok
private def d655 : DesubTree := (DR 0)
private theorem d655_ok : checkDesubTree certSigmaS1Tbl h651_st (A0.setP 0 4) d655 = true := rfl
private def d652_l4 : List DesubTree := d655 :: d652_l5
private theorem d652_l4_ok : checkDesubChildren certSigmaS1Tbl h651_st A0 0 F 4 d652_l4 = true := checkDesubChildren_cons_of d655_ok d652_l5_ok
private def d656 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d656_ok : checkDesubTree certSigmaS1Tbl h651_st (A0.setP 0 3) d656 = true := rfl
private def d652_l3 : List DesubTree := d656 :: d652_l4
private theorem d652_l3_ok : checkDesubChildren certSigmaS1Tbl h651_st A0 0 F 3 d652_l3 = true := checkDesubChildren_cons_of d656_ok d652_l4_ok
private def d657 : DesubTree := (DR 0)
private theorem d657_ok : checkDesubTree certSigmaS1Tbl h651_st (A0.setP 0 2) d657 = true := rfl
private def d652_l2 : List DesubTree := d657 :: d652_l3
private theorem d652_l2_ok : checkDesubChildren certSigmaS1Tbl h651_st A0 0 F 2 d652_l2 = true := checkDesubChildren_cons_of d657_ok d652_l3_ok
private def d658_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d658_tl_ok : checkDesubChildren certSigmaS1Tbl h651_st (A0.setP 0 1) 1 T 6 d658_tl = true := rfl
private def d659 : DesubTree := (DG 0 0)
private theorem d659_ok : checkDesubTree certSigmaS1Tbl h651_st ((A0.setP 0 1).setS 1 5) d659 = true := rfl
private def d658_l5 : List DesubTree := d659 :: d658_tl
private theorem d658_l5_ok : checkDesubChildren certSigmaS1Tbl h651_st (A0.setP 0 1) 1 T 5 d658_l5 = true := checkDesubChildren_cons_of d659_ok d658_tl_ok
private def d660 : DesubTree := (DG 0 0)
private theorem d660_ok : checkDesubTree certSigmaS1Tbl h651_st ((A0.setP 0 1).setS 1 4) d660 = true := rfl
private def d658_l4 : List DesubTree := d660 :: d658_l5
private theorem d658_l4_ok : checkDesubChildren certSigmaS1Tbl h651_st (A0.setP 0 1) 1 T 4 d658_l4 = true := checkDesubChildren_cons_of d660_ok d658_l5_ok
private def d661 : DesubTree := (DG 0 0)
private theorem d661_ok : checkDesubTree certSigmaS1Tbl h651_st ((A0.setP 0 1).setS 1 3) d661 = true := rfl
private def d658_l3 : List DesubTree := d661 :: d658_l4
private theorem d658_l3_ok : checkDesubChildren certSigmaS1Tbl h651_st (A0.setP 0 1) 1 T 3 d658_l3 = true := checkDesubChildren_cons_of d661_ok d658_l4_ok
private def d662 : DesubTree := (DG 0 0)
private theorem d662_ok : checkDesubTree certSigmaS1Tbl h651_st ((A0.setP 0 1).setS 1 2) d662 = true := rfl
private def d658_l2 : List DesubTree := d662 :: d658_l3
private theorem d658_l2_ok : checkDesubChildren certSigmaS1Tbl h651_st (A0.setP 0 1) 1 T 2 d658_l2 = true := checkDesubChildren_cons_of d662_ok d658_l3_ok
private def d663 : DesubTree := (DG 0 0)
private theorem d663_ok : checkDesubTree certSigmaS1Tbl h651_st ((A0.setP 0 1).setS 1 1) d663 = true := rfl
private def d658_l1 : List DesubTree := d663 :: d658_l2
private theorem d658_l1_ok : checkDesubChildren certSigmaS1Tbl h651_st (A0.setP 0 1) 1 T 1 d658_l1 = true := checkDesubChildren_cons_of d663_ok d658_l2_ok
private def d664 : DesubTree := (DG 0 0)
private theorem d664_ok : checkDesubTree certSigmaS1Tbl h651_st ((A0.setP 0 1).setS 1 0) d664 = true := rfl
private def d658_l0 : List DesubTree := d664 :: d658_l1
private theorem d658_l0_ok : checkDesubChildren certSigmaS1Tbl h651_st (A0.setP 0 1) 1 T 0 d658_l0 = true := checkDesubChildren_cons_of d664_ok d658_l1_ok
private def d658 : DesubTree := BS 1 d658_l0
private theorem d658_ok : checkDesubTree certSigmaS1Tbl h651_st (A0.setP 0 1) d658 = true := checkDesubTree_branchS_of rfl d658_l0_ok
private def d652_l1 : List DesubTree := d658 :: d652_l2
private theorem d652_l1_ok : checkDesubChildren certSigmaS1Tbl h651_st A0 0 F 1 d652_l1 = true := checkDesubChildren_cons_of d658_ok d652_l2_ok
private def d665_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d665_tl_ok : checkDesubChildren certSigmaS1Tbl h651_st (A0.setP 0 0) 1 T 4 d665_tl = true := rfl
private def d666 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d666_ok : checkDesubTree certSigmaS1Tbl h651_st ((A0.setP 0 0).setS 1 3) d666 = true := rfl
private def d665_l3 : List DesubTree := d666 :: d665_tl
private theorem d665_l3_ok : checkDesubChildren certSigmaS1Tbl h651_st (A0.setP 0 0) 1 T 3 d665_l3 = true := checkDesubChildren_cons_of d666_ok d665_tl_ok
private def d667 : DesubTree := (DG 0 0)
private theorem d667_ok : checkDesubTree certSigmaS1Tbl h651_st ((A0.setP 0 0).setS 1 2) d667 = true := rfl
private def d665_l2 : List DesubTree := d667 :: d665_l3
private theorem d665_l2_ok : checkDesubChildren certSigmaS1Tbl h651_st (A0.setP 0 0) 1 T 2 d665_l2 = true := checkDesubChildren_cons_of d667_ok d665_l3_ok
private def d668 : DesubTree := (DG 0 0)
private theorem d668_ok : checkDesubTree certSigmaS1Tbl h651_st ((A0.setP 0 0).setS 1 1) d668 = true := rfl
private def d665_l1 : List DesubTree := d668 :: d665_l2
private theorem d665_l1_ok : checkDesubChildren certSigmaS1Tbl h651_st (A0.setP 0 0) 1 T 1 d665_l1 = true := checkDesubChildren_cons_of d668_ok d665_l2_ok
private def d669 : DesubTree := (DG 0 0)
private theorem d669_ok : checkDesubTree certSigmaS1Tbl h651_st ((A0.setP 0 0).setS 1 0) d669 = true := rfl
private def d665_l0 : List DesubTree := d669 :: d665_l1
private theorem d665_l0_ok : checkDesubChildren certSigmaS1Tbl h651_st (A0.setP 0 0) 1 T 0 d665_l0 = true := checkDesubChildren_cons_of d669_ok d665_l1_ok
private def d665 : DesubTree := BS 1 d665_l0
private theorem d665_ok : checkDesubTree certSigmaS1Tbl h651_st (A0.setP 0 0) d665 = true := checkDesubTree_branchS_of rfl d665_l0_ok
private def d652_l0 : List DesubTree := d665 :: d652_l1
private theorem d652_l0_ok : checkDesubChildren certSigmaS1Tbl h651_st A0 0 F 0 d652_l0 = true := checkDesubChildren_cons_of d665_ok d652_l1_ok
private def d652 : DesubTree := BP 0 d652_l0
private theorem d652_ok : checkDesubTree certSigmaS1Tbl h651_st A0 d652 = true := checkDesubTree_branchP_of rfl d652_l0_ok
private def h651 : HereWit := HD d652
private theorem h651_ok : checkHereWit certSigmaS1Tbl st_2067 3 [F,T,F,T,T,F,F,T,F] h651 = true := checkHereWit_deadDesub_of (st' := h651_st) rfl d652_ok
private def h671 : HereWit := (DF 2)
private theorem h671_ok : checkHereWit certSigmaS1Tbl st_2067 3 [F,F,T,F,T,T,F,F,T,F] h671 = true := rfl
private def t672 : ShortTree := PF
private theorem t672_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,F,F,T,F,T,T,F,F,T,F] t672 = true := rfl
private def h674 : HereWit := (HS (SW 2492 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h674_ok : checkHereWit certSigmaS1Tbl st_2067 3 [T,F,F,T,F,T,T,F,F,T,F] h674 = true := rfl
private def h676_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F,F,T,F,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,F,T,F,T,T,F,F,T,F,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,F,T,F,T,T,F,F,T,F,T]] [] [F])] 7)
private def d677_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d677_tl_ok : checkDesubChildren certSigmaS1Tbl h676_st A0 0 F 7 d677_tl = true := rfl
private def d678 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d678_ok : checkDesubTree certSigmaS1Tbl h676_st (A0.setP 0 6) d678 = true := rfl
private def d677_l6 : List DesubTree := d678 :: d677_tl
private theorem d677_l6_ok : checkDesubChildren certSigmaS1Tbl h676_st A0 0 F 6 d677_l6 = true := checkDesubChildren_cons_of d678_ok d677_tl_ok
private def d679 : DesubTree := (DR 0)
private theorem d679_ok : checkDesubTree certSigmaS1Tbl h676_st (A0.setP 0 5) d679 = true := rfl
private def d677_l5 : List DesubTree := d679 :: d677_l6
private theorem d677_l5_ok : checkDesubChildren certSigmaS1Tbl h676_st A0 0 F 5 d677_l5 = true := checkDesubChildren_cons_of d679_ok d677_l6_ok
private def d680 : DesubTree := (DR 0)
private theorem d680_ok : checkDesubTree certSigmaS1Tbl h676_st (A0.setP 0 4) d680 = true := rfl
private def d677_l4 : List DesubTree := d680 :: d677_l5
private theorem d677_l4_ok : checkDesubChildren certSigmaS1Tbl h676_st A0 0 F 4 d677_l4 = true := checkDesubChildren_cons_of d680_ok d677_l5_ok
private def d681 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d681_ok : checkDesubTree certSigmaS1Tbl h676_st (A0.setP 0 3) d681 = true := rfl
private def d677_l3 : List DesubTree := d681 :: d677_l4
private theorem d677_l3_ok : checkDesubChildren certSigmaS1Tbl h676_st A0 0 F 3 d677_l3 = true := checkDesubChildren_cons_of d681_ok d677_l4_ok
private def d682 : DesubTree := (DR 0)
private theorem d682_ok : checkDesubTree certSigmaS1Tbl h676_st (A0.setP 0 2) d682 = true := rfl
private def d677_l2 : List DesubTree := d682 :: d677_l3
private theorem d677_l2_ok : checkDesubChildren certSigmaS1Tbl h676_st A0 0 F 2 d677_l2 = true := checkDesubChildren_cons_of d682_ok d677_l3_ok
private def d683_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d683_tl_ok : checkDesubChildren certSigmaS1Tbl h676_st (A0.setP 0 1) 1 T 6 d683_tl = true := rfl
private def d684 : DesubTree := (DG 0 0)
private theorem d684_ok : checkDesubTree certSigmaS1Tbl h676_st ((A0.setP 0 1).setS 1 5) d684 = true := rfl
private def d683_l5 : List DesubTree := d684 :: d683_tl
private theorem d683_l5_ok : checkDesubChildren certSigmaS1Tbl h676_st (A0.setP 0 1) 1 T 5 d683_l5 = true := checkDesubChildren_cons_of d684_ok d683_tl_ok
private def d685 : DesubTree := (DG 0 0)
private theorem d685_ok : checkDesubTree certSigmaS1Tbl h676_st ((A0.setP 0 1).setS 1 4) d685 = true := rfl
private def d683_l4 : List DesubTree := d685 :: d683_l5
private theorem d683_l4_ok : checkDesubChildren certSigmaS1Tbl h676_st (A0.setP 0 1) 1 T 4 d683_l4 = true := checkDesubChildren_cons_of d685_ok d683_l5_ok
private def d686 : DesubTree := (DG 0 0)
private theorem d686_ok : checkDesubTree certSigmaS1Tbl h676_st ((A0.setP 0 1).setS 1 3) d686 = true := rfl
private def d683_l3 : List DesubTree := d686 :: d683_l4
private theorem d683_l3_ok : checkDesubChildren certSigmaS1Tbl h676_st (A0.setP 0 1) 1 T 3 d683_l3 = true := checkDesubChildren_cons_of d686_ok d683_l4_ok
private def d687 : DesubTree := (DG 0 0)
private theorem d687_ok : checkDesubTree certSigmaS1Tbl h676_st ((A0.setP 0 1).setS 1 2) d687 = true := rfl
private def d683_l2 : List DesubTree := d687 :: d683_l3
private theorem d683_l2_ok : checkDesubChildren certSigmaS1Tbl h676_st (A0.setP 0 1) 1 T 2 d683_l2 = true := checkDesubChildren_cons_of d687_ok d683_l3_ok
private def d688 : DesubTree := (DG 0 0)
private theorem d688_ok : checkDesubTree certSigmaS1Tbl h676_st ((A0.setP 0 1).setS 1 1) d688 = true := rfl
private def d683_l1 : List DesubTree := d688 :: d683_l2
private theorem d683_l1_ok : checkDesubChildren certSigmaS1Tbl h676_st (A0.setP 0 1) 1 T 1 d683_l1 = true := checkDesubChildren_cons_of d688_ok d683_l2_ok
private def d689 : DesubTree := (DG 0 0)
private theorem d689_ok : checkDesubTree certSigmaS1Tbl h676_st ((A0.setP 0 1).setS 1 0) d689 = true := rfl
private def d683_l0 : List DesubTree := d689 :: d683_l1
private theorem d683_l0_ok : checkDesubChildren certSigmaS1Tbl h676_st (A0.setP 0 1) 1 T 0 d683_l0 = true := checkDesubChildren_cons_of d689_ok d683_l1_ok
private def d683 : DesubTree := BS 1 d683_l0
private theorem d683_ok : checkDesubTree certSigmaS1Tbl h676_st (A0.setP 0 1) d683 = true := checkDesubTree_branchS_of rfl d683_l0_ok
private def d677_l1 : List DesubTree := d683 :: d677_l2
private theorem d677_l1_ok : checkDesubChildren certSigmaS1Tbl h676_st A0 0 F 1 d677_l1 = true := checkDesubChildren_cons_of d683_ok d677_l2_ok
private def d690_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d690_tl_ok : checkDesubChildren certSigmaS1Tbl h676_st (A0.setP 0 0) 1 T 4 d690_tl = true := rfl
private def d691 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d691_ok : checkDesubTree certSigmaS1Tbl h676_st ((A0.setP 0 0).setS 1 3) d691 = true := rfl
private def d690_l3 : List DesubTree := d691 :: d690_tl
private theorem d690_l3_ok : checkDesubChildren certSigmaS1Tbl h676_st (A0.setP 0 0) 1 T 3 d690_l3 = true := checkDesubChildren_cons_of d691_ok d690_tl_ok
private def d692 : DesubTree := (DG 0 0)
private theorem d692_ok : checkDesubTree certSigmaS1Tbl h676_st ((A0.setP 0 0).setS 1 2) d692 = true := rfl
private def d690_l2 : List DesubTree := d692 :: d690_l3
private theorem d690_l2_ok : checkDesubChildren certSigmaS1Tbl h676_st (A0.setP 0 0) 1 T 2 d690_l2 = true := checkDesubChildren_cons_of d692_ok d690_l3_ok
private def d693 : DesubTree := (DG 0 0)
private theorem d693_ok : checkDesubTree certSigmaS1Tbl h676_st ((A0.setP 0 0).setS 1 1) d693 = true := rfl
private def d690_l1 : List DesubTree := d693 :: d690_l2
private theorem d690_l1_ok : checkDesubChildren certSigmaS1Tbl h676_st (A0.setP 0 0) 1 T 1 d690_l1 = true := checkDesubChildren_cons_of d693_ok d690_l2_ok
private def d694 : DesubTree := (DG 0 0)
private theorem d694_ok : checkDesubTree certSigmaS1Tbl h676_st ((A0.setP 0 0).setS 1 0) d694 = true := rfl
private def d690_l0 : List DesubTree := d694 :: d690_l1
private theorem d690_l0_ok : checkDesubChildren certSigmaS1Tbl h676_st (A0.setP 0 0) 1 T 0 d690_l0 = true := checkDesubChildren_cons_of d694_ok d690_l1_ok
private def d690 : DesubTree := BS 1 d690_l0
private theorem d690_ok : checkDesubTree certSigmaS1Tbl h676_st (A0.setP 0 0) d690 = true := checkDesubTree_branchS_of rfl d690_l0_ok
private def d677_l0 : List DesubTree := d690 :: d677_l1
private theorem d677_l0_ok : checkDesubChildren certSigmaS1Tbl h676_st A0 0 F 0 d677_l0 = true := checkDesubChildren_cons_of d690_ok d677_l1_ok
private def d677 : DesubTree := BP 0 d677_l0
private theorem d677_ok : checkDesubTree certSigmaS1Tbl h676_st A0 d677 = true := checkDesubTree_branchP_of rfl d677_l0_ok
private def h676 : HereWit := HD d677
private theorem h676_ok : checkHereWit certSigmaS1Tbl st_2067 3 [F,T,F,F,T,F,T,T,F,F,T,F] h676 = true := checkHereWit_deadDesub_of (st' := h676_st) rfl d677_ok
private def t675 : ShortTree := SL h676
private theorem t675_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,T,F,F,T,F,T,T,F,F,T,F] t675 = true := checkShortTree_leaf_of rfl h676_ok
private def t695 : ShortTree := PF
private theorem t695_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,T,F,F,T,F,T,T,F,F,T,F] t695 = true := rfl
private def t673 : ShortTree := SN (some h674) t675 t695
private theorem t673_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,F,F,T,F,T,T,F,F,T,F] t673 = true := checkShortTree_node_of h674_ok t675_ok t695_ok
private def t670 : ShortTree := SN (some h671) t672 t673
private theorem t670_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,F,T,F,T,T,F,F,T,F] t670 = true := checkShortTree_node_of h671_ok t672_ok t673_ok
private def t696 : ShortTree := PF
private theorem t696_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,F,T,F,T,T,F,F,T,F] t696 = true := rfl
private def t650 : ShortTree := SN (some h651) t670 t696
private theorem t650_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,T,F,T,T,F,F,T,F] t650 = true := checkShortTree_node_of h651_ok t670_ok t696_ok
private def t697 : ShortTree := PF
private theorem t697_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,T,F,T,T,F,F,T,F] t697 = true := rfl
private def t630 : ShortTree := SN (some h631) t650 t697
private theorem t630_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,F,T,T,F,F,T,F] t630 = true := checkShortTree_node_of h631_ok t650_ok t697_ok
private def t627 : ShortTree := SN (some h628) t629 t630
private theorem t627_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,T,T,F,F,T,F] t627 = true := checkShortTree_node_of h628_ok t629_ok t630_ok
private def t698 : ShortTree := PF
private theorem t698_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,T,T,F,F,T,F] t698 = true := rfl
private def t607 : ShortTree := SN (some h608) t627 t698
private theorem t607_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,T,F,F,T,F] t607 = true := checkShortTree_node_of h608_ok t627_ok t698_ok
private def t535 : ShortTree := SN (some h536) t537 t607
private theorem t535_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,F,F,T,F] t535 = true := checkShortTree_node_of h536_ok t537_ok t607_ok
private def t532 : ShortTree := SN (some h533) t534 t535
private theorem t532_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,F,T,F] t532 = true := checkShortTree_node_of h533_ok t534_ok t535_ok
private def t699 : ShortTree := PF
private theorem t699_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,F,T,F] t699 = true := rfl
private def t512 : ShortTree := SN (some h513) t532 t699
private theorem t512_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,T,F] t512 = true := checkShortTree_node_of h513_ok t532_ok t699_ok
private def t700 : ShortTree := (PR 2 2)
private theorem t700_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,T,F] t700 = true := rfl
private def t492 : ShortTree := SN (some h493) t512 t700
private theorem t492_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,F] t492 = true := checkShortTree_node_of h493_ok t512_ok t700_ok
private def t1 : ShortTree := SN (some h2) t3 t492
private theorem t1_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F] t1 = true := checkShortTree_node_of h2_ok t3_ok t492_ok
private def h702_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T]] [] [F])] 7)
private def d703_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d703_tl_ok : checkDesubChildren certSigmaS1Tbl h702_st A0 0 F 7 d703_tl = true := rfl
private def d704 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d704_ok : checkDesubTree certSigmaS1Tbl h702_st (A0.setP 0 6) d704 = true := rfl
private def d703_l6 : List DesubTree := d704 :: d703_tl
private theorem d703_l6_ok : checkDesubChildren certSigmaS1Tbl h702_st A0 0 F 6 d703_l6 = true := checkDesubChildren_cons_of d704_ok d703_tl_ok
private def d705 : DesubTree := (DR 0)
private theorem d705_ok : checkDesubTree certSigmaS1Tbl h702_st (A0.setP 0 5) d705 = true := rfl
private def d703_l5 : List DesubTree := d705 :: d703_l6
private theorem d703_l5_ok : checkDesubChildren certSigmaS1Tbl h702_st A0 0 F 5 d703_l5 = true := checkDesubChildren_cons_of d705_ok d703_l6_ok
private def d706 : DesubTree := (DR 0)
private theorem d706_ok : checkDesubTree certSigmaS1Tbl h702_st (A0.setP 0 4) d706 = true := rfl
private def d703_l4 : List DesubTree := d706 :: d703_l5
private theorem d703_l4_ok : checkDesubChildren certSigmaS1Tbl h702_st A0 0 F 4 d703_l4 = true := checkDesubChildren_cons_of d706_ok d703_l5_ok
private def d707 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d707_ok : checkDesubTree certSigmaS1Tbl h702_st (A0.setP 0 3) d707 = true := rfl
private def d703_l3 : List DesubTree := d707 :: d703_l4
private theorem d703_l3_ok : checkDesubChildren certSigmaS1Tbl h702_st A0 0 F 3 d703_l3 = true := checkDesubChildren_cons_of d707_ok d703_l4_ok
private def d708 : DesubTree := (DR 0)
private theorem d708_ok : checkDesubTree certSigmaS1Tbl h702_st (A0.setP 0 2) d708 = true := rfl
private def d703_l2 : List DesubTree := d708 :: d703_l3
private theorem d703_l2_ok : checkDesubChildren certSigmaS1Tbl h702_st A0 0 F 2 d703_l2 = true := checkDesubChildren_cons_of d708_ok d703_l3_ok
private def d709_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d709_tl_ok : checkDesubChildren certSigmaS1Tbl h702_st (A0.setP 0 1) 1 T 6 d709_tl = true := rfl
private def d710 : DesubTree := (DG 0 0)
private theorem d710_ok : checkDesubTree certSigmaS1Tbl h702_st ((A0.setP 0 1).setS 1 5) d710 = true := rfl
private def d709_l5 : List DesubTree := d710 :: d709_tl
private theorem d709_l5_ok : checkDesubChildren certSigmaS1Tbl h702_st (A0.setP 0 1) 1 T 5 d709_l5 = true := checkDesubChildren_cons_of d710_ok d709_tl_ok
private def d711 : DesubTree := (DG 0 0)
private theorem d711_ok : checkDesubTree certSigmaS1Tbl h702_st ((A0.setP 0 1).setS 1 4) d711 = true := rfl
private def d709_l4 : List DesubTree := d711 :: d709_l5
private theorem d709_l4_ok : checkDesubChildren certSigmaS1Tbl h702_st (A0.setP 0 1) 1 T 4 d709_l4 = true := checkDesubChildren_cons_of d711_ok d709_l5_ok
private def d712 : DesubTree := (DG 0 0)
private theorem d712_ok : checkDesubTree certSigmaS1Tbl h702_st ((A0.setP 0 1).setS 1 3) d712 = true := rfl
private def d709_l3 : List DesubTree := d712 :: d709_l4
private theorem d709_l3_ok : checkDesubChildren certSigmaS1Tbl h702_st (A0.setP 0 1) 1 T 3 d709_l3 = true := checkDesubChildren_cons_of d712_ok d709_l4_ok
private def d713 : DesubTree := (DG 0 0)
private theorem d713_ok : checkDesubTree certSigmaS1Tbl h702_st ((A0.setP 0 1).setS 1 2) d713 = true := rfl
private def d709_l2 : List DesubTree := d713 :: d709_l3
private theorem d709_l2_ok : checkDesubChildren certSigmaS1Tbl h702_st (A0.setP 0 1) 1 T 2 d709_l2 = true := checkDesubChildren_cons_of d713_ok d709_l3_ok
private def d714 : DesubTree := (DG 0 0)
private theorem d714_ok : checkDesubTree certSigmaS1Tbl h702_st ((A0.setP 0 1).setS 1 1) d714 = true := rfl
private def d709_l1 : List DesubTree := d714 :: d709_l2
private theorem d709_l1_ok : checkDesubChildren certSigmaS1Tbl h702_st (A0.setP 0 1) 1 T 1 d709_l1 = true := checkDesubChildren_cons_of d714_ok d709_l2_ok
private def d715 : DesubTree := (DG 0 0)
private theorem d715_ok : checkDesubTree certSigmaS1Tbl h702_st ((A0.setP 0 1).setS 1 0) d715 = true := rfl
private def d709_l0 : List DesubTree := d715 :: d709_l1
private theorem d709_l0_ok : checkDesubChildren certSigmaS1Tbl h702_st (A0.setP 0 1) 1 T 0 d709_l0 = true := checkDesubChildren_cons_of d715_ok d709_l1_ok
private def d709 : DesubTree := BS 1 d709_l0
private theorem d709_ok : checkDesubTree certSigmaS1Tbl h702_st (A0.setP 0 1) d709 = true := checkDesubTree_branchS_of rfl d709_l0_ok
private def d703_l1 : List DesubTree := d709 :: d703_l2
private theorem d703_l1_ok : checkDesubChildren certSigmaS1Tbl h702_st A0 0 F 1 d703_l1 = true := checkDesubChildren_cons_of d709_ok d703_l2_ok
private def d716_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d716_tl_ok : checkDesubChildren certSigmaS1Tbl h702_st (A0.setP 0 0) 1 T 4 d716_tl = true := rfl
private def d717 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d717_ok : checkDesubTree certSigmaS1Tbl h702_st ((A0.setP 0 0).setS 1 3) d717 = true := rfl
private def d716_l3 : List DesubTree := d717 :: d716_tl
private theorem d716_l3_ok : checkDesubChildren certSigmaS1Tbl h702_st (A0.setP 0 0) 1 T 3 d716_l3 = true := checkDesubChildren_cons_of d717_ok d716_tl_ok
private def d718 : DesubTree := (DG 0 0)
private theorem d718_ok : checkDesubTree certSigmaS1Tbl h702_st ((A0.setP 0 0).setS 1 2) d718 = true := rfl
private def d716_l2 : List DesubTree := d718 :: d716_l3
private theorem d716_l2_ok : checkDesubChildren certSigmaS1Tbl h702_st (A0.setP 0 0) 1 T 2 d716_l2 = true := checkDesubChildren_cons_of d718_ok d716_l3_ok
private def d719 : DesubTree := (DG 0 0)
private theorem d719_ok : checkDesubTree certSigmaS1Tbl h702_st ((A0.setP 0 0).setS 1 1) d719 = true := rfl
private def d716_l1 : List DesubTree := d719 :: d716_l2
private theorem d716_l1_ok : checkDesubChildren certSigmaS1Tbl h702_st (A0.setP 0 0) 1 T 1 d716_l1 = true := checkDesubChildren_cons_of d719_ok d716_l2_ok
private def d720 : DesubTree := (DG 0 0)
private theorem d720_ok : checkDesubTree certSigmaS1Tbl h702_st ((A0.setP 0 0).setS 1 0) d720 = true := rfl
private def d716_l0 : List DesubTree := d720 :: d716_l1
private theorem d716_l0_ok : checkDesubChildren certSigmaS1Tbl h702_st (A0.setP 0 0) 1 T 0 d716_l0 = true := checkDesubChildren_cons_of d720_ok d716_l1_ok
private def d716 : DesubTree := BS 1 d716_l0
private theorem d716_ok : checkDesubTree certSigmaS1Tbl h702_st (A0.setP 0 0) d716 = true := checkDesubTree_branchS_of rfl d716_l0_ok
private def d703_l0 : List DesubTree := d716 :: d703_l1
private theorem d703_l0_ok : checkDesubChildren certSigmaS1Tbl h702_st A0 0 F 0 d703_l0 = true := checkDesubChildren_cons_of d716_ok d703_l1_ok
private def d703 : DesubTree := BP 0 d703_l0
private theorem d703_ok : checkDesubTree certSigmaS1Tbl h702_st A0 d703 = true := checkDesubTree_branchP_of rfl d703_l0_ok
private def h702 : HereWit := HD d703
private theorem h702_ok : checkHereWit certSigmaS1Tbl st_2067 3 [T] h702 = true := checkHereWit_deadDesub_of (st' := h702_st) rfl d703_ok
private def h722_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,T]] [] [F])] 7)
private def d723_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d723_tl_ok : checkDesubChildren certSigmaS1Tbl h722_st A0 0 F 7 d723_tl = true := rfl
private def d724 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d724_ok : checkDesubTree certSigmaS1Tbl h722_st (A0.setP 0 6) d724 = true := rfl
private def d723_l6 : List DesubTree := d724 :: d723_tl
private theorem d723_l6_ok : checkDesubChildren certSigmaS1Tbl h722_st A0 0 F 6 d723_l6 = true := checkDesubChildren_cons_of d724_ok d723_tl_ok
private def d725 : DesubTree := (DR 0)
private theorem d725_ok : checkDesubTree certSigmaS1Tbl h722_st (A0.setP 0 5) d725 = true := rfl
private def d723_l5 : List DesubTree := d725 :: d723_l6
private theorem d723_l5_ok : checkDesubChildren certSigmaS1Tbl h722_st A0 0 F 5 d723_l5 = true := checkDesubChildren_cons_of d725_ok d723_l6_ok
private def d726 : DesubTree := (DR 0)
private theorem d726_ok : checkDesubTree certSigmaS1Tbl h722_st (A0.setP 0 4) d726 = true := rfl
private def d723_l4 : List DesubTree := d726 :: d723_l5
private theorem d723_l4_ok : checkDesubChildren certSigmaS1Tbl h722_st A0 0 F 4 d723_l4 = true := checkDesubChildren_cons_of d726_ok d723_l5_ok
private def d727 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d727_ok : checkDesubTree certSigmaS1Tbl h722_st (A0.setP 0 3) d727 = true := rfl
private def d723_l3 : List DesubTree := d727 :: d723_l4
private theorem d723_l3_ok : checkDesubChildren certSigmaS1Tbl h722_st A0 0 F 3 d723_l3 = true := checkDesubChildren_cons_of d727_ok d723_l4_ok
private def d728 : DesubTree := (DR 0)
private theorem d728_ok : checkDesubTree certSigmaS1Tbl h722_st (A0.setP 0 2) d728 = true := rfl
private def d723_l2 : List DesubTree := d728 :: d723_l3
private theorem d723_l2_ok : checkDesubChildren certSigmaS1Tbl h722_st A0 0 F 2 d723_l2 = true := checkDesubChildren_cons_of d728_ok d723_l3_ok
private def d729_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d729_tl_ok : checkDesubChildren certSigmaS1Tbl h722_st (A0.setP 0 1) 1 T 6 d729_tl = true := rfl
private def d730 : DesubTree := (DG 0 0)
private theorem d730_ok : checkDesubTree certSigmaS1Tbl h722_st ((A0.setP 0 1).setS 1 5) d730 = true := rfl
private def d729_l5 : List DesubTree := d730 :: d729_tl
private theorem d729_l5_ok : checkDesubChildren certSigmaS1Tbl h722_st (A0.setP 0 1) 1 T 5 d729_l5 = true := checkDesubChildren_cons_of d730_ok d729_tl_ok
private def d731 : DesubTree := (DG 0 0)
private theorem d731_ok : checkDesubTree certSigmaS1Tbl h722_st ((A0.setP 0 1).setS 1 4) d731 = true := rfl
private def d729_l4 : List DesubTree := d731 :: d729_l5
private theorem d729_l4_ok : checkDesubChildren certSigmaS1Tbl h722_st (A0.setP 0 1) 1 T 4 d729_l4 = true := checkDesubChildren_cons_of d731_ok d729_l5_ok
private def d732 : DesubTree := (DG 0 0)
private theorem d732_ok : checkDesubTree certSigmaS1Tbl h722_st ((A0.setP 0 1).setS 1 3) d732 = true := rfl
private def d729_l3 : List DesubTree := d732 :: d729_l4
private theorem d729_l3_ok : checkDesubChildren certSigmaS1Tbl h722_st (A0.setP 0 1) 1 T 3 d729_l3 = true := checkDesubChildren_cons_of d732_ok d729_l4_ok
private def d733 : DesubTree := (DG 0 0)
private theorem d733_ok : checkDesubTree certSigmaS1Tbl h722_st ((A0.setP 0 1).setS 1 2) d733 = true := rfl
private def d729_l2 : List DesubTree := d733 :: d729_l3
private theorem d729_l2_ok : checkDesubChildren certSigmaS1Tbl h722_st (A0.setP 0 1) 1 T 2 d729_l2 = true := checkDesubChildren_cons_of d733_ok d729_l3_ok
private def d734 : DesubTree := (DG 0 0)
private theorem d734_ok : checkDesubTree certSigmaS1Tbl h722_st ((A0.setP 0 1).setS 1 1) d734 = true := rfl
private def d729_l1 : List DesubTree := d734 :: d729_l2
private theorem d729_l1_ok : checkDesubChildren certSigmaS1Tbl h722_st (A0.setP 0 1) 1 T 1 d729_l1 = true := checkDesubChildren_cons_of d734_ok d729_l2_ok
private def d735 : DesubTree := (DG 0 0)
private theorem d735_ok : checkDesubTree certSigmaS1Tbl h722_st ((A0.setP 0 1).setS 1 0) d735 = true := rfl
private def d729_l0 : List DesubTree := d735 :: d729_l1
private theorem d729_l0_ok : checkDesubChildren certSigmaS1Tbl h722_st (A0.setP 0 1) 1 T 0 d729_l0 = true := checkDesubChildren_cons_of d735_ok d729_l1_ok
private def d729 : DesubTree := BS 1 d729_l0
private theorem d729_ok : checkDesubTree certSigmaS1Tbl h722_st (A0.setP 0 1) d729 = true := checkDesubTree_branchS_of rfl d729_l0_ok
private def d723_l1 : List DesubTree := d729 :: d723_l2
private theorem d723_l1_ok : checkDesubChildren certSigmaS1Tbl h722_st A0 0 F 1 d723_l1 = true := checkDesubChildren_cons_of d729_ok d723_l2_ok
private def d736_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d736_tl_ok : checkDesubChildren certSigmaS1Tbl h722_st (A0.setP 0 0) 1 T 4 d736_tl = true := rfl
private def d737 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d737_ok : checkDesubTree certSigmaS1Tbl h722_st ((A0.setP 0 0).setS 1 3) d737 = true := rfl
private def d736_l3 : List DesubTree := d737 :: d736_tl
private theorem d736_l3_ok : checkDesubChildren certSigmaS1Tbl h722_st (A0.setP 0 0) 1 T 3 d736_l3 = true := checkDesubChildren_cons_of d737_ok d736_tl_ok
private def d738 : DesubTree := (DG 0 0)
private theorem d738_ok : checkDesubTree certSigmaS1Tbl h722_st ((A0.setP 0 0).setS 1 2) d738 = true := rfl
private def d736_l2 : List DesubTree := d738 :: d736_l3
private theorem d736_l2_ok : checkDesubChildren certSigmaS1Tbl h722_st (A0.setP 0 0) 1 T 2 d736_l2 = true := checkDesubChildren_cons_of d738_ok d736_l3_ok
private def d739 : DesubTree := (DG 0 0)
private theorem d739_ok : checkDesubTree certSigmaS1Tbl h722_st ((A0.setP 0 0).setS 1 1) d739 = true := rfl
private def d736_l1 : List DesubTree := d739 :: d736_l2
private theorem d736_l1_ok : checkDesubChildren certSigmaS1Tbl h722_st (A0.setP 0 0) 1 T 1 d736_l1 = true := checkDesubChildren_cons_of d739_ok d736_l2_ok
private def d740 : DesubTree := (DG 0 0)
private theorem d740_ok : checkDesubTree certSigmaS1Tbl h722_st ((A0.setP 0 0).setS 1 0) d740 = true := rfl
private def d736_l0 : List DesubTree := d740 :: d736_l1
private theorem d736_l0_ok : checkDesubChildren certSigmaS1Tbl h722_st (A0.setP 0 0) 1 T 0 d736_l0 = true := checkDesubChildren_cons_of d740_ok d736_l1_ok
private def d736 : DesubTree := BS 1 d736_l0
private theorem d736_ok : checkDesubTree certSigmaS1Tbl h722_st (A0.setP 0 0) d736 = true := checkDesubTree_branchS_of rfl d736_l0_ok
private def d723_l0 : List DesubTree := d736 :: d723_l1
private theorem d723_l0_ok : checkDesubChildren certSigmaS1Tbl h722_st A0 0 F 0 d723_l0 = true := checkDesubChildren_cons_of d736_ok d723_l1_ok
private def d723 : DesubTree := BP 0 d723_l0
private theorem d723_ok : checkDesubTree certSigmaS1Tbl h722_st A0 d723 = true := checkDesubTree_branchP_of rfl d723_l0_ok
private def h722 : HereWit := HD d723
private theorem h722_ok : checkHereWit certSigmaS1Tbl st_2067 3 [F,T] h722 = true := checkHereWit_deadDesub_of (st' := h722_st) rfl d723_ok
private def h742 : HereWit := (DF 2)
private theorem h742_ok : checkHereWit certSigmaS1Tbl st_2067 3 [F,F,T] h742 = true := rfl
private def t743 : ShortTree := PF
private theorem t743_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,F,F,T] t743 = true := rfl
private def h745_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,F,T,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,T]] [] [F])] 7)
private def d746_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d746_tl_ok : checkDesubChildren certSigmaS1Tbl h745_st A0 0 F 7 d746_tl = true := rfl
private def d747 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d747_ok : checkDesubTree certSigmaS1Tbl h745_st (A0.setP 0 6) d747 = true := rfl
private def d746_l6 : List DesubTree := d747 :: d746_tl
private theorem d746_l6_ok : checkDesubChildren certSigmaS1Tbl h745_st A0 0 F 6 d746_l6 = true := checkDesubChildren_cons_of d747_ok d746_tl_ok
private def d748 : DesubTree := (DR 0)
private theorem d748_ok : checkDesubTree certSigmaS1Tbl h745_st (A0.setP 0 5) d748 = true := rfl
private def d746_l5 : List DesubTree := d748 :: d746_l6
private theorem d746_l5_ok : checkDesubChildren certSigmaS1Tbl h745_st A0 0 F 5 d746_l5 = true := checkDesubChildren_cons_of d748_ok d746_l6_ok
private def d749 : DesubTree := (DR 0)
private theorem d749_ok : checkDesubTree certSigmaS1Tbl h745_st (A0.setP 0 4) d749 = true := rfl
private def d746_l4 : List DesubTree := d749 :: d746_l5
private theorem d746_l4_ok : checkDesubChildren certSigmaS1Tbl h745_st A0 0 F 4 d746_l4 = true := checkDesubChildren_cons_of d749_ok d746_l5_ok
private def d750 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d750_ok : checkDesubTree certSigmaS1Tbl h745_st (A0.setP 0 3) d750 = true := rfl
private def d746_l3 : List DesubTree := d750 :: d746_l4
private theorem d746_l3_ok : checkDesubChildren certSigmaS1Tbl h745_st A0 0 F 3 d746_l3 = true := checkDesubChildren_cons_of d750_ok d746_l4_ok
private def d751 : DesubTree := (DR 0)
private theorem d751_ok : checkDesubTree certSigmaS1Tbl h745_st (A0.setP 0 2) d751 = true := rfl
private def d746_l2 : List DesubTree := d751 :: d746_l3
private theorem d746_l2_ok : checkDesubChildren certSigmaS1Tbl h745_st A0 0 F 2 d746_l2 = true := checkDesubChildren_cons_of d751_ok d746_l3_ok
private def d752_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d752_tl_ok : checkDesubChildren certSigmaS1Tbl h745_st (A0.setP 0 1) 1 T 6 d752_tl = true := rfl
private def d753 : DesubTree := (DG 0 0)
private theorem d753_ok : checkDesubTree certSigmaS1Tbl h745_st ((A0.setP 0 1).setS 1 5) d753 = true := rfl
private def d752_l5 : List DesubTree := d753 :: d752_tl
private theorem d752_l5_ok : checkDesubChildren certSigmaS1Tbl h745_st (A0.setP 0 1) 1 T 5 d752_l5 = true := checkDesubChildren_cons_of d753_ok d752_tl_ok
private def d754 : DesubTree := (DG 0 0)
private theorem d754_ok : checkDesubTree certSigmaS1Tbl h745_st ((A0.setP 0 1).setS 1 4) d754 = true := rfl
private def d752_l4 : List DesubTree := d754 :: d752_l5
private theorem d752_l4_ok : checkDesubChildren certSigmaS1Tbl h745_st (A0.setP 0 1) 1 T 4 d752_l4 = true := checkDesubChildren_cons_of d754_ok d752_l5_ok
private def d755 : DesubTree := (DG 0 0)
private theorem d755_ok : checkDesubTree certSigmaS1Tbl h745_st ((A0.setP 0 1).setS 1 3) d755 = true := rfl
private def d752_l3 : List DesubTree := d755 :: d752_l4
private theorem d752_l3_ok : checkDesubChildren certSigmaS1Tbl h745_st (A0.setP 0 1) 1 T 3 d752_l3 = true := checkDesubChildren_cons_of d755_ok d752_l4_ok
private def d756 : DesubTree := (DG 0 0)
private theorem d756_ok : checkDesubTree certSigmaS1Tbl h745_st ((A0.setP 0 1).setS 1 2) d756 = true := rfl
private def d752_l2 : List DesubTree := d756 :: d752_l3
private theorem d752_l2_ok : checkDesubChildren certSigmaS1Tbl h745_st (A0.setP 0 1) 1 T 2 d752_l2 = true := checkDesubChildren_cons_of d756_ok d752_l3_ok
private def d757 : DesubTree := (DG 0 0)
private theorem d757_ok : checkDesubTree certSigmaS1Tbl h745_st ((A0.setP 0 1).setS 1 1) d757 = true := rfl
private def d752_l1 : List DesubTree := d757 :: d752_l2
private theorem d752_l1_ok : checkDesubChildren certSigmaS1Tbl h745_st (A0.setP 0 1) 1 T 1 d752_l1 = true := checkDesubChildren_cons_of d757_ok d752_l2_ok
private def d758 : DesubTree := (DG 0 0)
private theorem d758_ok : checkDesubTree certSigmaS1Tbl h745_st ((A0.setP 0 1).setS 1 0) d758 = true := rfl
private def d752_l0 : List DesubTree := d758 :: d752_l1
private theorem d752_l0_ok : checkDesubChildren certSigmaS1Tbl h745_st (A0.setP 0 1) 1 T 0 d752_l0 = true := checkDesubChildren_cons_of d758_ok d752_l1_ok
private def d752 : DesubTree := BS 1 d752_l0
private theorem d752_ok : checkDesubTree certSigmaS1Tbl h745_st (A0.setP 0 1) d752 = true := checkDesubTree_branchS_of rfl d752_l0_ok
private def d746_l1 : List DesubTree := d752 :: d746_l2
private theorem d746_l1_ok : checkDesubChildren certSigmaS1Tbl h745_st A0 0 F 1 d746_l1 = true := checkDesubChildren_cons_of d752_ok d746_l2_ok
private def d759_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d759_tl_ok : checkDesubChildren certSigmaS1Tbl h745_st (A0.setP 0 0) 1 T 4 d759_tl = true := rfl
private def d760 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d760_ok : checkDesubTree certSigmaS1Tbl h745_st ((A0.setP 0 0).setS 1 3) d760 = true := rfl
private def d759_l3 : List DesubTree := d760 :: d759_tl
private theorem d759_l3_ok : checkDesubChildren certSigmaS1Tbl h745_st (A0.setP 0 0) 1 T 3 d759_l3 = true := checkDesubChildren_cons_of d760_ok d759_tl_ok
private def d761 : DesubTree := (DG 0 0)
private theorem d761_ok : checkDesubTree certSigmaS1Tbl h745_st ((A0.setP 0 0).setS 1 2) d761 = true := rfl
private def d759_l2 : List DesubTree := d761 :: d759_l3
private theorem d759_l2_ok : checkDesubChildren certSigmaS1Tbl h745_st (A0.setP 0 0) 1 T 2 d759_l2 = true := checkDesubChildren_cons_of d761_ok d759_l3_ok
private def d762 : DesubTree := (DG 0 0)
private theorem d762_ok : checkDesubTree certSigmaS1Tbl h745_st ((A0.setP 0 0).setS 1 1) d762 = true := rfl
private def d759_l1 : List DesubTree := d762 :: d759_l2
private theorem d759_l1_ok : checkDesubChildren certSigmaS1Tbl h745_st (A0.setP 0 0) 1 T 1 d759_l1 = true := checkDesubChildren_cons_of d762_ok d759_l2_ok
private def d763 : DesubTree := (DG 0 0)
private theorem d763_ok : checkDesubTree certSigmaS1Tbl h745_st ((A0.setP 0 0).setS 1 0) d763 = true := rfl
private def d759_l0 : List DesubTree := d763 :: d759_l1
private theorem d759_l0_ok : checkDesubChildren certSigmaS1Tbl h745_st (A0.setP 0 0) 1 T 0 d759_l0 = true := checkDesubChildren_cons_of d763_ok d759_l1_ok
private def d759 : DesubTree := BS 1 d759_l0
private theorem d759_ok : checkDesubTree certSigmaS1Tbl h745_st (A0.setP 0 0) d759 = true := checkDesubTree_branchS_of rfl d759_l0_ok
private def d746_l0 : List DesubTree := d759 :: d746_l1
private theorem d746_l0_ok : checkDesubChildren certSigmaS1Tbl h745_st A0 0 F 0 d746_l0 = true := checkDesubChildren_cons_of d759_ok d746_l1_ok
private def d746 : DesubTree := BP 0 d746_l0
private theorem d746_ok : checkDesubTree certSigmaS1Tbl h745_st A0 d746 = true := checkDesubTree_branchP_of rfl d746_l0_ok
private def h745 : HereWit := HD d746
private theorem h745_ok : checkHereWit certSigmaS1Tbl st_2067 3 [T,F,F,T] h745 = true := checkHereWit_deadDesub_of (st' := h745_st) rfl d746_ok
private def h765_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,F,F,T,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,F,T,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,F,T,T]] [] [F])] 7)
private def d766_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d766_tl_ok : checkDesubChildren certSigmaS1Tbl h765_st A0 0 F 7 d766_tl = true := rfl
private def d767 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d767_ok : checkDesubTree certSigmaS1Tbl h765_st (A0.setP 0 6) d767 = true := rfl
private def d766_l6 : List DesubTree := d767 :: d766_tl
private theorem d766_l6_ok : checkDesubChildren certSigmaS1Tbl h765_st A0 0 F 6 d766_l6 = true := checkDesubChildren_cons_of d767_ok d766_tl_ok
private def d768 : DesubTree := (DR 0)
private theorem d768_ok : checkDesubTree certSigmaS1Tbl h765_st (A0.setP 0 5) d768 = true := rfl
private def d766_l5 : List DesubTree := d768 :: d766_l6
private theorem d766_l5_ok : checkDesubChildren certSigmaS1Tbl h765_st A0 0 F 5 d766_l5 = true := checkDesubChildren_cons_of d768_ok d766_l6_ok
private def d769 : DesubTree := (DR 0)
private theorem d769_ok : checkDesubTree certSigmaS1Tbl h765_st (A0.setP 0 4) d769 = true := rfl
private def d766_l4 : List DesubTree := d769 :: d766_l5
private theorem d766_l4_ok : checkDesubChildren certSigmaS1Tbl h765_st A0 0 F 4 d766_l4 = true := checkDesubChildren_cons_of d769_ok d766_l5_ok
private def d770 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d770_ok : checkDesubTree certSigmaS1Tbl h765_st (A0.setP 0 3) d770 = true := rfl
private def d766_l3 : List DesubTree := d770 :: d766_l4
private theorem d766_l3_ok : checkDesubChildren certSigmaS1Tbl h765_st A0 0 F 3 d766_l3 = true := checkDesubChildren_cons_of d770_ok d766_l4_ok
private def d771 : DesubTree := (DR 0)
private theorem d771_ok : checkDesubTree certSigmaS1Tbl h765_st (A0.setP 0 2) d771 = true := rfl
private def d766_l2 : List DesubTree := d771 :: d766_l3
private theorem d766_l2_ok : checkDesubChildren certSigmaS1Tbl h765_st A0 0 F 2 d766_l2 = true := checkDesubChildren_cons_of d771_ok d766_l3_ok
private def d772_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d772_tl_ok : checkDesubChildren certSigmaS1Tbl h765_st (A0.setP 0 1) 1 T 6 d772_tl = true := rfl
private def d773 : DesubTree := (DG 0 0)
private theorem d773_ok : checkDesubTree certSigmaS1Tbl h765_st ((A0.setP 0 1).setS 1 5) d773 = true := rfl
private def d772_l5 : List DesubTree := d773 :: d772_tl
private theorem d772_l5_ok : checkDesubChildren certSigmaS1Tbl h765_st (A0.setP 0 1) 1 T 5 d772_l5 = true := checkDesubChildren_cons_of d773_ok d772_tl_ok
private def d774 : DesubTree := (DG 0 0)
private theorem d774_ok : checkDesubTree certSigmaS1Tbl h765_st ((A0.setP 0 1).setS 1 4) d774 = true := rfl
private def d772_l4 : List DesubTree := d774 :: d772_l5
private theorem d772_l4_ok : checkDesubChildren certSigmaS1Tbl h765_st (A0.setP 0 1) 1 T 4 d772_l4 = true := checkDesubChildren_cons_of d774_ok d772_l5_ok
private def d775 : DesubTree := (DG 0 0)
private theorem d775_ok : checkDesubTree certSigmaS1Tbl h765_st ((A0.setP 0 1).setS 1 3) d775 = true := rfl
private def d772_l3 : List DesubTree := d775 :: d772_l4
private theorem d772_l3_ok : checkDesubChildren certSigmaS1Tbl h765_st (A0.setP 0 1) 1 T 3 d772_l3 = true := checkDesubChildren_cons_of d775_ok d772_l4_ok
private def d776 : DesubTree := (DG 0 0)
private theorem d776_ok : checkDesubTree certSigmaS1Tbl h765_st ((A0.setP 0 1).setS 1 2) d776 = true := rfl
private def d772_l2 : List DesubTree := d776 :: d772_l3
private theorem d772_l2_ok : checkDesubChildren certSigmaS1Tbl h765_st (A0.setP 0 1) 1 T 2 d772_l2 = true := checkDesubChildren_cons_of d776_ok d772_l3_ok
private def d777 : DesubTree := (DG 0 0)
private theorem d777_ok : checkDesubTree certSigmaS1Tbl h765_st ((A0.setP 0 1).setS 1 1) d777 = true := rfl
private def d772_l1 : List DesubTree := d777 :: d772_l2
private theorem d772_l1_ok : checkDesubChildren certSigmaS1Tbl h765_st (A0.setP 0 1) 1 T 1 d772_l1 = true := checkDesubChildren_cons_of d777_ok d772_l2_ok
private def d778 : DesubTree := (DG 0 0)
private theorem d778_ok : checkDesubTree certSigmaS1Tbl h765_st ((A0.setP 0 1).setS 1 0) d778 = true := rfl
private def d772_l0 : List DesubTree := d778 :: d772_l1
private theorem d772_l0_ok : checkDesubChildren certSigmaS1Tbl h765_st (A0.setP 0 1) 1 T 0 d772_l0 = true := checkDesubChildren_cons_of d778_ok d772_l1_ok
private def d772 : DesubTree := BS 1 d772_l0
private theorem d772_ok : checkDesubTree certSigmaS1Tbl h765_st (A0.setP 0 1) d772 = true := checkDesubTree_branchS_of rfl d772_l0_ok
private def d766_l1 : List DesubTree := d772 :: d766_l2
private theorem d766_l1_ok : checkDesubChildren certSigmaS1Tbl h765_st A0 0 F 1 d766_l1 = true := checkDesubChildren_cons_of d772_ok d766_l2_ok
private def d779_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d779_tl_ok : checkDesubChildren certSigmaS1Tbl h765_st (A0.setP 0 0) 1 T 4 d779_tl = true := rfl
private def d780 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d780_ok : checkDesubTree certSigmaS1Tbl h765_st ((A0.setP 0 0).setS 1 3) d780 = true := rfl
private def d779_l3 : List DesubTree := d780 :: d779_tl
private theorem d779_l3_ok : checkDesubChildren certSigmaS1Tbl h765_st (A0.setP 0 0) 1 T 3 d779_l3 = true := checkDesubChildren_cons_of d780_ok d779_tl_ok
private def d781 : DesubTree := (DG 0 0)
private theorem d781_ok : checkDesubTree certSigmaS1Tbl h765_st ((A0.setP 0 0).setS 1 2) d781 = true := rfl
private def d779_l2 : List DesubTree := d781 :: d779_l3
private theorem d779_l2_ok : checkDesubChildren certSigmaS1Tbl h765_st (A0.setP 0 0) 1 T 2 d779_l2 = true := checkDesubChildren_cons_of d781_ok d779_l3_ok
private def d782 : DesubTree := (DG 0 0)
private theorem d782_ok : checkDesubTree certSigmaS1Tbl h765_st ((A0.setP 0 0).setS 1 1) d782 = true := rfl
private def d779_l1 : List DesubTree := d782 :: d779_l2
private theorem d779_l1_ok : checkDesubChildren certSigmaS1Tbl h765_st (A0.setP 0 0) 1 T 1 d779_l1 = true := checkDesubChildren_cons_of d782_ok d779_l2_ok
private def d783 : DesubTree := (DG 0 0)
private theorem d783_ok : checkDesubTree certSigmaS1Tbl h765_st ((A0.setP 0 0).setS 1 0) d783 = true := rfl
private def d779_l0 : List DesubTree := d783 :: d779_l1
private theorem d779_l0_ok : checkDesubChildren certSigmaS1Tbl h765_st (A0.setP 0 0) 1 T 0 d779_l0 = true := checkDesubChildren_cons_of d783_ok d779_l1_ok
private def d779 : DesubTree := BS 1 d779_l0
private theorem d779_ok : checkDesubTree certSigmaS1Tbl h765_st (A0.setP 0 0) d779 = true := checkDesubTree_branchS_of rfl d779_l0_ok
private def d766_l0 : List DesubTree := d779 :: d766_l1
private theorem d766_l0_ok : checkDesubChildren certSigmaS1Tbl h765_st A0 0 F 0 d766_l0 = true := checkDesubChildren_cons_of d779_ok d766_l1_ok
private def d766 : DesubTree := BP 0 d766_l0
private theorem d766_ok : checkDesubTree certSigmaS1Tbl h765_st A0 d766 = true := checkDesubTree_branchP_of rfl d766_l0_ok
private def h765 : HereWit := HD d766
private theorem h765_ok : checkHereWit certSigmaS1Tbl st_2067 3 [F,T,F,F,T] h765 = true := checkHereWit_deadDesub_of (st' := h765_st) rfl d766_ok
private def h785 : HereWit := (DF 2)
private theorem h785_ok : checkHereWit certSigmaS1Tbl st_2067 3 [F,F,T,F,F,T] h785 = true := rfl
private def t786 : ShortTree := PF
private theorem t786_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,F,F,T,F,F,T] t786 = true := rfl
private def h788 : HereWit := (DF 2)
private theorem h788_ok : checkHereWit certSigmaS1Tbl st_2067 3 [T,F,F,T,F,F,T] h788 = true := rfl
private def t789 : ShortTree := PF
private theorem t789_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,T,F,F,T,F,F,T] t789 = true := rfl
private def h791_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,F,F,T,T]] [] [F])] 7)
private def d792_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d792_tl_ok : checkDesubChildren certSigmaS1Tbl h791_st A0 0 F 7 d792_tl = true := rfl
private def d793 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d793_ok : checkDesubTree certSigmaS1Tbl h791_st (A0.setP 0 6) d793 = true := rfl
private def d792_l6 : List DesubTree := d793 :: d792_tl
private theorem d792_l6_ok : checkDesubChildren certSigmaS1Tbl h791_st A0 0 F 6 d792_l6 = true := checkDesubChildren_cons_of d793_ok d792_tl_ok
private def d794 : DesubTree := (DR 0)
private theorem d794_ok : checkDesubTree certSigmaS1Tbl h791_st (A0.setP 0 5) d794 = true := rfl
private def d792_l5 : List DesubTree := d794 :: d792_l6
private theorem d792_l5_ok : checkDesubChildren certSigmaS1Tbl h791_st A0 0 F 5 d792_l5 = true := checkDesubChildren_cons_of d794_ok d792_l6_ok
private def d795 : DesubTree := (DR 0)
private theorem d795_ok : checkDesubTree certSigmaS1Tbl h791_st (A0.setP 0 4) d795 = true := rfl
private def d792_l4 : List DesubTree := d795 :: d792_l5
private theorem d792_l4_ok : checkDesubChildren certSigmaS1Tbl h791_st A0 0 F 4 d792_l4 = true := checkDesubChildren_cons_of d795_ok d792_l5_ok
private def d796 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d796_ok : checkDesubTree certSigmaS1Tbl h791_st (A0.setP 0 3) d796 = true := rfl
private def d792_l3 : List DesubTree := d796 :: d792_l4
private theorem d792_l3_ok : checkDesubChildren certSigmaS1Tbl h791_st A0 0 F 3 d792_l3 = true := checkDesubChildren_cons_of d796_ok d792_l4_ok
private def d797 : DesubTree := (DR 0)
private theorem d797_ok : checkDesubTree certSigmaS1Tbl h791_st (A0.setP 0 2) d797 = true := rfl
private def d792_l2 : List DesubTree := d797 :: d792_l3
private theorem d792_l2_ok : checkDesubChildren certSigmaS1Tbl h791_st A0 0 F 2 d792_l2 = true := checkDesubChildren_cons_of d797_ok d792_l3_ok
private def d798_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d798_tl_ok : checkDesubChildren certSigmaS1Tbl h791_st (A0.setP 0 1) 1 T 6 d798_tl = true := rfl
private def d799 : DesubTree := (DG 0 0)
private theorem d799_ok : checkDesubTree certSigmaS1Tbl h791_st ((A0.setP 0 1).setS 1 5) d799 = true := rfl
private def d798_l5 : List DesubTree := d799 :: d798_tl
private theorem d798_l5_ok : checkDesubChildren certSigmaS1Tbl h791_st (A0.setP 0 1) 1 T 5 d798_l5 = true := checkDesubChildren_cons_of d799_ok d798_tl_ok
private def d800 : DesubTree := (DG 0 0)
private theorem d800_ok : checkDesubTree certSigmaS1Tbl h791_st ((A0.setP 0 1).setS 1 4) d800 = true := rfl
private def d798_l4 : List DesubTree := d800 :: d798_l5
private theorem d798_l4_ok : checkDesubChildren certSigmaS1Tbl h791_st (A0.setP 0 1) 1 T 4 d798_l4 = true := checkDesubChildren_cons_of d800_ok d798_l5_ok
private def d801 : DesubTree := (DG 0 0)
private theorem d801_ok : checkDesubTree certSigmaS1Tbl h791_st ((A0.setP 0 1).setS 1 3) d801 = true := rfl
private def d798_l3 : List DesubTree := d801 :: d798_l4
private theorem d798_l3_ok : checkDesubChildren certSigmaS1Tbl h791_st (A0.setP 0 1) 1 T 3 d798_l3 = true := checkDesubChildren_cons_of d801_ok d798_l4_ok
private def d802 : DesubTree := (DG 0 0)
private theorem d802_ok : checkDesubTree certSigmaS1Tbl h791_st ((A0.setP 0 1).setS 1 2) d802 = true := rfl
private def d798_l2 : List DesubTree := d802 :: d798_l3
private theorem d798_l2_ok : checkDesubChildren certSigmaS1Tbl h791_st (A0.setP 0 1) 1 T 2 d798_l2 = true := checkDesubChildren_cons_of d802_ok d798_l3_ok
private def d803 : DesubTree := (DG 0 0)
private theorem d803_ok : checkDesubTree certSigmaS1Tbl h791_st ((A0.setP 0 1).setS 1 1) d803 = true := rfl
private def d798_l1 : List DesubTree := d803 :: d798_l2
private theorem d798_l1_ok : checkDesubChildren certSigmaS1Tbl h791_st (A0.setP 0 1) 1 T 1 d798_l1 = true := checkDesubChildren_cons_of d803_ok d798_l2_ok
private def d804 : DesubTree := (DG 0 0)
private theorem d804_ok : checkDesubTree certSigmaS1Tbl h791_st ((A0.setP 0 1).setS 1 0) d804 = true := rfl
private def d798_l0 : List DesubTree := d804 :: d798_l1
private theorem d798_l0_ok : checkDesubChildren certSigmaS1Tbl h791_st (A0.setP 0 1) 1 T 0 d798_l0 = true := checkDesubChildren_cons_of d804_ok d798_l1_ok
private def d798 : DesubTree := BS 1 d798_l0
private theorem d798_ok : checkDesubTree certSigmaS1Tbl h791_st (A0.setP 0 1) d798 = true := checkDesubTree_branchS_of rfl d798_l0_ok
private def d792_l1 : List DesubTree := d798 :: d792_l2
private theorem d792_l1_ok : checkDesubChildren certSigmaS1Tbl h791_st A0 0 F 1 d792_l1 = true := checkDesubChildren_cons_of d798_ok d792_l2_ok
private def d805_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d805_tl_ok : checkDesubChildren certSigmaS1Tbl h791_st (A0.setP 0 0) 1 T 4 d805_tl = true := rfl
private def d806 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d806_ok : checkDesubTree certSigmaS1Tbl h791_st ((A0.setP 0 0).setS 1 3) d806 = true := rfl
private def d805_l3 : List DesubTree := d806 :: d805_tl
private theorem d805_l3_ok : checkDesubChildren certSigmaS1Tbl h791_st (A0.setP 0 0) 1 T 3 d805_l3 = true := checkDesubChildren_cons_of d806_ok d805_tl_ok
private def d807 : DesubTree := (DG 0 0)
private theorem d807_ok : checkDesubTree certSigmaS1Tbl h791_st ((A0.setP 0 0).setS 1 2) d807 = true := rfl
private def d805_l2 : List DesubTree := d807 :: d805_l3
private theorem d805_l2_ok : checkDesubChildren certSigmaS1Tbl h791_st (A0.setP 0 0) 1 T 2 d805_l2 = true := checkDesubChildren_cons_of d807_ok d805_l3_ok
private def d808 : DesubTree := (DG 0 0)
private theorem d808_ok : checkDesubTree certSigmaS1Tbl h791_st ((A0.setP 0 0).setS 1 1) d808 = true := rfl
private def d805_l1 : List DesubTree := d808 :: d805_l2
private theorem d805_l1_ok : checkDesubChildren certSigmaS1Tbl h791_st (A0.setP 0 0) 1 T 1 d805_l1 = true := checkDesubChildren_cons_of d808_ok d805_l2_ok
private def d809 : DesubTree := (DG 0 0)
private theorem d809_ok : checkDesubTree certSigmaS1Tbl h791_st ((A0.setP 0 0).setS 1 0) d809 = true := rfl
private def d805_l0 : List DesubTree := d809 :: d805_l1
private theorem d805_l0_ok : checkDesubChildren certSigmaS1Tbl h791_st (A0.setP 0 0) 1 T 0 d805_l0 = true := checkDesubChildren_cons_of d809_ok d805_l1_ok
private def d805 : DesubTree := BS 1 d805_l0
private theorem d805_ok : checkDesubTree certSigmaS1Tbl h791_st (A0.setP 0 0) d805 = true := checkDesubTree_branchS_of rfl d805_l0_ok
private def d792_l0 : List DesubTree := d805 :: d792_l1
private theorem d792_l0_ok : checkDesubChildren certSigmaS1Tbl h791_st A0 0 F 0 d792_l0 = true := checkDesubChildren_cons_of d805_ok d792_l1_ok
private def d792 : DesubTree := BP 0 d792_l0
private theorem d792_ok : checkDesubTree certSigmaS1Tbl h791_st A0 d792 = true := checkDesubTree_branchP_of rfl d792_l0_ok
private def h791 : HereWit := HD d792
private theorem h791_ok : checkHereWit certSigmaS1Tbl st_2067 3 [T,T,F,F,T,F,F,T] h791 = true := checkHereWit_deadDesub_of (st' := h791_st) rfl d792_ok
private def h811_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,T,F,F,T,F,F,T,T]] [] [F])] 7)
private def d812_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d812_tl_ok : checkDesubChildren certSigmaS1Tbl h811_st A0 0 F 7 d812_tl = true := rfl
private def d813 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d813_ok : checkDesubTree certSigmaS1Tbl h811_st (A0.setP 0 6) d813 = true := rfl
private def d812_l6 : List DesubTree := d813 :: d812_tl
private theorem d812_l6_ok : checkDesubChildren certSigmaS1Tbl h811_st A0 0 F 6 d812_l6 = true := checkDesubChildren_cons_of d813_ok d812_tl_ok
private def d814 : DesubTree := (DR 0)
private theorem d814_ok : checkDesubTree certSigmaS1Tbl h811_st (A0.setP 0 5) d814 = true := rfl
private def d812_l5 : List DesubTree := d814 :: d812_l6
private theorem d812_l5_ok : checkDesubChildren certSigmaS1Tbl h811_st A0 0 F 5 d812_l5 = true := checkDesubChildren_cons_of d814_ok d812_l6_ok
private def d815 : DesubTree := (DR 0)
private theorem d815_ok : checkDesubTree certSigmaS1Tbl h811_st (A0.setP 0 4) d815 = true := rfl
private def d812_l4 : List DesubTree := d815 :: d812_l5
private theorem d812_l4_ok : checkDesubChildren certSigmaS1Tbl h811_st A0 0 F 4 d812_l4 = true := checkDesubChildren_cons_of d815_ok d812_l5_ok
private def d816 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d816_ok : checkDesubTree certSigmaS1Tbl h811_st (A0.setP 0 3) d816 = true := rfl
private def d812_l3 : List DesubTree := d816 :: d812_l4
private theorem d812_l3_ok : checkDesubChildren certSigmaS1Tbl h811_st A0 0 F 3 d812_l3 = true := checkDesubChildren_cons_of d816_ok d812_l4_ok
private def d817 : DesubTree := (DR 0)
private theorem d817_ok : checkDesubTree certSigmaS1Tbl h811_st (A0.setP 0 2) d817 = true := rfl
private def d812_l2 : List DesubTree := d817 :: d812_l3
private theorem d812_l2_ok : checkDesubChildren certSigmaS1Tbl h811_st A0 0 F 2 d812_l2 = true := checkDesubChildren_cons_of d817_ok d812_l3_ok
private def d818_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d818_tl_ok : checkDesubChildren certSigmaS1Tbl h811_st (A0.setP 0 1) 1 T 6 d818_tl = true := rfl
private def d819 : DesubTree := (DG 0 0)
private theorem d819_ok : checkDesubTree certSigmaS1Tbl h811_st ((A0.setP 0 1).setS 1 5) d819 = true := rfl
private def d818_l5 : List DesubTree := d819 :: d818_tl
private theorem d818_l5_ok : checkDesubChildren certSigmaS1Tbl h811_st (A0.setP 0 1) 1 T 5 d818_l5 = true := checkDesubChildren_cons_of d819_ok d818_tl_ok
private def d820 : DesubTree := (DG 0 0)
private theorem d820_ok : checkDesubTree certSigmaS1Tbl h811_st ((A0.setP 0 1).setS 1 4) d820 = true := rfl
private def d818_l4 : List DesubTree := d820 :: d818_l5
private theorem d818_l4_ok : checkDesubChildren certSigmaS1Tbl h811_st (A0.setP 0 1) 1 T 4 d818_l4 = true := checkDesubChildren_cons_of d820_ok d818_l5_ok
private def d821 : DesubTree := (DG 0 0)
private theorem d821_ok : checkDesubTree certSigmaS1Tbl h811_st ((A0.setP 0 1).setS 1 3) d821 = true := rfl
private def d818_l3 : List DesubTree := d821 :: d818_l4
private theorem d818_l3_ok : checkDesubChildren certSigmaS1Tbl h811_st (A0.setP 0 1) 1 T 3 d818_l3 = true := checkDesubChildren_cons_of d821_ok d818_l4_ok
private def d822 : DesubTree := (DG 0 0)
private theorem d822_ok : checkDesubTree certSigmaS1Tbl h811_st ((A0.setP 0 1).setS 1 2) d822 = true := rfl
private def d818_l2 : List DesubTree := d822 :: d818_l3
private theorem d818_l2_ok : checkDesubChildren certSigmaS1Tbl h811_st (A0.setP 0 1) 1 T 2 d818_l2 = true := checkDesubChildren_cons_of d822_ok d818_l3_ok
private def d823 : DesubTree := (DG 0 0)
private theorem d823_ok : checkDesubTree certSigmaS1Tbl h811_st ((A0.setP 0 1).setS 1 1) d823 = true := rfl
private def d818_l1 : List DesubTree := d823 :: d818_l2
private theorem d818_l1_ok : checkDesubChildren certSigmaS1Tbl h811_st (A0.setP 0 1) 1 T 1 d818_l1 = true := checkDesubChildren_cons_of d823_ok d818_l2_ok
private def d824 : DesubTree := (DG 0 0)
private theorem d824_ok : checkDesubTree certSigmaS1Tbl h811_st ((A0.setP 0 1).setS 1 0) d824 = true := rfl
private def d818_l0 : List DesubTree := d824 :: d818_l1
private theorem d818_l0_ok : checkDesubChildren certSigmaS1Tbl h811_st (A0.setP 0 1) 1 T 0 d818_l0 = true := checkDesubChildren_cons_of d824_ok d818_l1_ok
private def d818 : DesubTree := BS 1 d818_l0
private theorem d818_ok : checkDesubTree certSigmaS1Tbl h811_st (A0.setP 0 1) d818 = true := checkDesubTree_branchS_of rfl d818_l0_ok
private def d812_l1 : List DesubTree := d818 :: d812_l2
private theorem d812_l1_ok : checkDesubChildren certSigmaS1Tbl h811_st A0 0 F 1 d812_l1 = true := checkDesubChildren_cons_of d818_ok d812_l2_ok
private def d825_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d825_tl_ok : checkDesubChildren certSigmaS1Tbl h811_st (A0.setP 0 0) 1 T 4 d825_tl = true := rfl
private def d826 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d826_ok : checkDesubTree certSigmaS1Tbl h811_st ((A0.setP 0 0).setS 1 3) d826 = true := rfl
private def d825_l3 : List DesubTree := d826 :: d825_tl
private theorem d825_l3_ok : checkDesubChildren certSigmaS1Tbl h811_st (A0.setP 0 0) 1 T 3 d825_l3 = true := checkDesubChildren_cons_of d826_ok d825_tl_ok
private def d827 : DesubTree := (DG 0 0)
private theorem d827_ok : checkDesubTree certSigmaS1Tbl h811_st ((A0.setP 0 0).setS 1 2) d827 = true := rfl
private def d825_l2 : List DesubTree := d827 :: d825_l3
private theorem d825_l2_ok : checkDesubChildren certSigmaS1Tbl h811_st (A0.setP 0 0) 1 T 2 d825_l2 = true := checkDesubChildren_cons_of d827_ok d825_l3_ok
private def d828 : DesubTree := (DG 0 0)
private theorem d828_ok : checkDesubTree certSigmaS1Tbl h811_st ((A0.setP 0 0).setS 1 1) d828 = true := rfl
private def d825_l1 : List DesubTree := d828 :: d825_l2
private theorem d825_l1_ok : checkDesubChildren certSigmaS1Tbl h811_st (A0.setP 0 0) 1 T 1 d825_l1 = true := checkDesubChildren_cons_of d828_ok d825_l2_ok
private def d829 : DesubTree := (DG 0 0)
private theorem d829_ok : checkDesubTree certSigmaS1Tbl h811_st ((A0.setP 0 0).setS 1 0) d829 = true := rfl
private def d825_l0 : List DesubTree := d829 :: d825_l1
private theorem d825_l0_ok : checkDesubChildren certSigmaS1Tbl h811_st (A0.setP 0 0) 1 T 0 d825_l0 = true := checkDesubChildren_cons_of d829_ok d825_l1_ok
private def d825 : DesubTree := BS 1 d825_l0
private theorem d825_ok : checkDesubTree certSigmaS1Tbl h811_st (A0.setP 0 0) d825 = true := checkDesubTree_branchS_of rfl d825_l0_ok
private def d812_l0 : List DesubTree := d825 :: d812_l1
private theorem d812_l0_ok : checkDesubChildren certSigmaS1Tbl h811_st A0 0 F 0 d812_l0 = true := checkDesubChildren_cons_of d825_ok d812_l1_ok
private def d812 : DesubTree := BP 0 d812_l0
private theorem d812_ok : checkDesubTree certSigmaS1Tbl h811_st A0 d812 = true := checkDesubTree_branchP_of rfl d812_l0_ok
private def h811 : HereWit := HD d812
private theorem h811_ok : checkHereWit certSigmaS1Tbl st_2067 3 [F,T,T,F,F,T,F,F,T] h811 = true := checkHereWit_deadDesub_of (st' := h811_st) rfl d812_ok
private def h831 : HereWit := (DF 2)
private theorem h831_ok : checkHereWit certSigmaS1Tbl st_2067 3 [F,F,T,T,F,F,T,F,F,T] h831 = true := rfl
private def t832 : ShortTree := PF
private theorem t832_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,F,F,T,T,F,F,T,F,F,T] t832 = true := rfl
private def h834 : HereWit := (DF 2)
private theorem h834_ok : checkHereWit certSigmaS1Tbl st_2067 3 [T,F,F,T,T,F,F,T,F,F,T] h834 = true := rfl
private def t835 : ShortTree := (PR 2 2)
private theorem t835_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,T,F,F,T,T,F,F,T,F,F,T] t835 = true := rfl
private def h837_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [] [F])] 7)
private def d838_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d838_tl_ok : checkDesubChildren certSigmaS1Tbl h837_st A0 0 F 7 d838_tl = true := rfl
private def d839 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d839_ok : checkDesubTree certSigmaS1Tbl h837_st (A0.setP 0 6) d839 = true := rfl
private def d838_l6 : List DesubTree := d839 :: d838_tl
private theorem d838_l6_ok : checkDesubChildren certSigmaS1Tbl h837_st A0 0 F 6 d838_l6 = true := checkDesubChildren_cons_of d839_ok d838_tl_ok
private def d840 : DesubTree := (DR 0)
private theorem d840_ok : checkDesubTree certSigmaS1Tbl h837_st (A0.setP 0 5) d840 = true := rfl
private def d838_l5 : List DesubTree := d840 :: d838_l6
private theorem d838_l5_ok : checkDesubChildren certSigmaS1Tbl h837_st A0 0 F 5 d838_l5 = true := checkDesubChildren_cons_of d840_ok d838_l6_ok
private def d841 : DesubTree := (DR 0)
private theorem d841_ok : checkDesubTree certSigmaS1Tbl h837_st (A0.setP 0 4) d841 = true := rfl
private def d838_l4 : List DesubTree := d841 :: d838_l5
private theorem d838_l4_ok : checkDesubChildren certSigmaS1Tbl h837_st A0 0 F 4 d838_l4 = true := checkDesubChildren_cons_of d841_ok d838_l5_ok
private def d842 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d842_ok : checkDesubTree certSigmaS1Tbl h837_st (A0.setP 0 3) d842 = true := rfl
private def d838_l3 : List DesubTree := d842 :: d838_l4
private theorem d838_l3_ok : checkDesubChildren certSigmaS1Tbl h837_st A0 0 F 3 d838_l3 = true := checkDesubChildren_cons_of d842_ok d838_l4_ok
private def d843 : DesubTree := (DR 0)
private theorem d843_ok : checkDesubTree certSigmaS1Tbl h837_st (A0.setP 0 2) d843 = true := rfl
private def d838_l2 : List DesubTree := d843 :: d838_l3
private theorem d838_l2_ok : checkDesubChildren certSigmaS1Tbl h837_st A0 0 F 2 d838_l2 = true := checkDesubChildren_cons_of d843_ok d838_l3_ok
private def d844_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d844_tl_ok : checkDesubChildren certSigmaS1Tbl h837_st (A0.setP 0 1) 1 T 6 d844_tl = true := rfl
private def d845 : DesubTree := (DG 0 0)
private theorem d845_ok : checkDesubTree certSigmaS1Tbl h837_st ((A0.setP 0 1).setS 1 5) d845 = true := rfl
private def d844_l5 : List DesubTree := d845 :: d844_tl
private theorem d844_l5_ok : checkDesubChildren certSigmaS1Tbl h837_st (A0.setP 0 1) 1 T 5 d844_l5 = true := checkDesubChildren_cons_of d845_ok d844_tl_ok
private def d846 : DesubTree := (DG 0 0)
private theorem d846_ok : checkDesubTree certSigmaS1Tbl h837_st ((A0.setP 0 1).setS 1 4) d846 = true := rfl
private def d844_l4 : List DesubTree := d846 :: d844_l5
private theorem d844_l4_ok : checkDesubChildren certSigmaS1Tbl h837_st (A0.setP 0 1) 1 T 4 d844_l4 = true := checkDesubChildren_cons_of d846_ok d844_l5_ok
private def d847 : DesubTree := (DG 0 0)
private theorem d847_ok : checkDesubTree certSigmaS1Tbl h837_st ((A0.setP 0 1).setS 1 3) d847 = true := rfl
private def d844_l3 : List DesubTree := d847 :: d844_l4
private theorem d844_l3_ok : checkDesubChildren certSigmaS1Tbl h837_st (A0.setP 0 1) 1 T 3 d844_l3 = true := checkDesubChildren_cons_of d847_ok d844_l4_ok
private def d848 : DesubTree := (DG 0 0)
private theorem d848_ok : checkDesubTree certSigmaS1Tbl h837_st ((A0.setP 0 1).setS 1 2) d848 = true := rfl
private def d844_l2 : List DesubTree := d848 :: d844_l3
private theorem d844_l2_ok : checkDesubChildren certSigmaS1Tbl h837_st (A0.setP 0 1) 1 T 2 d844_l2 = true := checkDesubChildren_cons_of d848_ok d844_l3_ok
private def d849 : DesubTree := (DG 0 0)
private theorem d849_ok : checkDesubTree certSigmaS1Tbl h837_st ((A0.setP 0 1).setS 1 1) d849 = true := rfl
private def d844_l1 : List DesubTree := d849 :: d844_l2
private theorem d844_l1_ok : checkDesubChildren certSigmaS1Tbl h837_st (A0.setP 0 1) 1 T 1 d844_l1 = true := checkDesubChildren_cons_of d849_ok d844_l2_ok
private def d850 : DesubTree := (DG 0 0)
private theorem d850_ok : checkDesubTree certSigmaS1Tbl h837_st ((A0.setP 0 1).setS 1 0) d850 = true := rfl
private def d844_l0 : List DesubTree := d850 :: d844_l1
private theorem d844_l0_ok : checkDesubChildren certSigmaS1Tbl h837_st (A0.setP 0 1) 1 T 0 d844_l0 = true := checkDesubChildren_cons_of d850_ok d844_l1_ok
private def d844 : DesubTree := BS 1 d844_l0
private theorem d844_ok : checkDesubTree certSigmaS1Tbl h837_st (A0.setP 0 1) d844 = true := checkDesubTree_branchS_of rfl d844_l0_ok
private def d838_l1 : List DesubTree := d844 :: d838_l2
private theorem d838_l1_ok : checkDesubChildren certSigmaS1Tbl h837_st A0 0 F 1 d838_l1 = true := checkDesubChildren_cons_of d844_ok d838_l2_ok
private def d851_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d851_tl_ok : checkDesubChildren certSigmaS1Tbl h837_st (A0.setP 0 0) 1 T 4 d851_tl = true := rfl
private def d852 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d852_ok : checkDesubTree certSigmaS1Tbl h837_st ((A0.setP 0 0).setS 1 3) d852 = true := rfl
private def d851_l3 : List DesubTree := d852 :: d851_tl
private theorem d851_l3_ok : checkDesubChildren certSigmaS1Tbl h837_st (A0.setP 0 0) 1 T 3 d851_l3 = true := checkDesubChildren_cons_of d852_ok d851_tl_ok
private def d853 : DesubTree := (DG 0 0)
private theorem d853_ok : checkDesubTree certSigmaS1Tbl h837_st ((A0.setP 0 0).setS 1 2) d853 = true := rfl
private def d851_l2 : List DesubTree := d853 :: d851_l3
private theorem d851_l2_ok : checkDesubChildren certSigmaS1Tbl h837_st (A0.setP 0 0) 1 T 2 d851_l2 = true := checkDesubChildren_cons_of d853_ok d851_l3_ok
private def d854 : DesubTree := (DG 0 0)
private theorem d854_ok : checkDesubTree certSigmaS1Tbl h837_st ((A0.setP 0 0).setS 1 1) d854 = true := rfl
private def d851_l1 : List DesubTree := d854 :: d851_l2
private theorem d851_l1_ok : checkDesubChildren certSigmaS1Tbl h837_st (A0.setP 0 0) 1 T 1 d851_l1 = true := checkDesubChildren_cons_of d854_ok d851_l2_ok
private def d855 : DesubTree := (DG 0 0)
private theorem d855_ok : checkDesubTree certSigmaS1Tbl h837_st ((A0.setP 0 0).setS 1 0) d855 = true := rfl
private def d851_l0 : List DesubTree := d855 :: d851_l1
private theorem d851_l0_ok : checkDesubChildren certSigmaS1Tbl h837_st (A0.setP 0 0) 1 T 0 d851_l0 = true := checkDesubChildren_cons_of d855_ok d851_l1_ok
private def d851 : DesubTree := BS 1 d851_l0
private theorem d851_ok : checkDesubTree certSigmaS1Tbl h837_st (A0.setP 0 0) d851 = true := checkDesubTree_branchS_of rfl d851_l0_ok
private def d838_l0 : List DesubTree := d851 :: d838_l1
private theorem d838_l0_ok : checkDesubChildren certSigmaS1Tbl h837_st A0 0 F 0 d838_l0 = true := checkDesubChildren_cons_of d851_ok d838_l1_ok
private def d838 : DesubTree := BP 0 d838_l0
private theorem d838_ok : checkDesubTree certSigmaS1Tbl h837_st A0 d838 = true := checkDesubTree_branchP_of rfl d838_l0_ok
private def h837 : HereWit := HD d838
private theorem h837_ok : checkHereWit certSigmaS1Tbl st_2067 3 [T,T,F,F,T,T,F,F,T,F,F,T] h837 = true := checkHereWit_deadDesub_of (st' := h837_st) rfl d838_ok
private def t836 : ShortTree := SL h837
private theorem t836_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,T,F,F,T,T,F,F,T,F,F,T] t836 = true := checkShortTree_leaf_of rfl h837_ok
private def t833 : ShortTree := SN (some h834) t835 t836
private theorem t833_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,F,F,T,T,F,F,T,F,F,T] t833 = true := checkShortTree_node_of h834_ok t835_ok t836_ok
private def t830 : ShortTree := SN (some h831) t832 t833
private theorem t830_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,F,T,T,F,F,T,F,F,T] t830 = true := checkShortTree_node_of h831_ok t832_ok t833_ok
private def t856 : ShortTree := PF
private theorem t856_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,F,T,T,F,F,T,F,F,T] t856 = true := rfl
private def t810 : ShortTree := SN (some h811) t830 t856
private theorem t810_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,T,T,F,F,T,F,F,T] t810 = true := checkShortTree_node_of h811_ok t830_ok t856_ok
private def t857 : ShortTree := PF
private theorem t857_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,T,T,F,F,T,F,F,T] t857 = true := rfl
private def t790 : ShortTree := SN (some h791) t810 t857
private theorem t790_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,T,F,F,T,F,F,T] t790 = true := checkShortTree_node_of h791_ok t810_ok t857_ok
private def t787 : ShortTree := SN (some h788) t789 t790
private theorem t787_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,F,F,T,F,F,T] t787 = true := checkShortTree_node_of h788_ok t789_ok t790_ok
private def t784 : ShortTree := SN (some h785) t786 t787
private theorem t784_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,F,T,F,F,T] t784 = true := checkShortTree_node_of h785_ok t786_ok t787_ok
private def t858 : ShortTree := PF
private theorem t858_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,F,T,F,F,T] t858 = true := rfl
private def t764 : ShortTree := SN (some h765) t784 t858
private theorem t764_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,T,F,F,T] t764 = true := checkShortTree_node_of h765_ok t784_ok t858_ok
private def h860_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,T]] [] [F])] 7)
private def d861_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d861_tl_ok : checkDesubChildren certSigmaS1Tbl h860_st A0 0 F 7 d861_tl = true := rfl
private def d862 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d862_ok : checkDesubTree certSigmaS1Tbl h860_st (A0.setP 0 6) d862 = true := rfl
private def d861_l6 : List DesubTree := d862 :: d861_tl
private theorem d861_l6_ok : checkDesubChildren certSigmaS1Tbl h860_st A0 0 F 6 d861_l6 = true := checkDesubChildren_cons_of d862_ok d861_tl_ok
private def d863 : DesubTree := (DR 0)
private theorem d863_ok : checkDesubTree certSigmaS1Tbl h860_st (A0.setP 0 5) d863 = true := rfl
private def d861_l5 : List DesubTree := d863 :: d861_l6
private theorem d861_l5_ok : checkDesubChildren certSigmaS1Tbl h860_st A0 0 F 5 d861_l5 = true := checkDesubChildren_cons_of d863_ok d861_l6_ok
private def d864 : DesubTree := (DR 0)
private theorem d864_ok : checkDesubTree certSigmaS1Tbl h860_st (A0.setP 0 4) d864 = true := rfl
private def d861_l4 : List DesubTree := d864 :: d861_l5
private theorem d861_l4_ok : checkDesubChildren certSigmaS1Tbl h860_st A0 0 F 4 d861_l4 = true := checkDesubChildren_cons_of d864_ok d861_l5_ok
private def d865 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d865_ok : checkDesubTree certSigmaS1Tbl h860_st (A0.setP 0 3) d865 = true := rfl
private def d861_l3 : List DesubTree := d865 :: d861_l4
private theorem d861_l3_ok : checkDesubChildren certSigmaS1Tbl h860_st A0 0 F 3 d861_l3 = true := checkDesubChildren_cons_of d865_ok d861_l4_ok
private def d866 : DesubTree := (DR 0)
private theorem d866_ok : checkDesubTree certSigmaS1Tbl h860_st (A0.setP 0 2) d866 = true := rfl
private def d861_l2 : List DesubTree := d866 :: d861_l3
private theorem d861_l2_ok : checkDesubChildren certSigmaS1Tbl h860_st A0 0 F 2 d861_l2 = true := checkDesubChildren_cons_of d866_ok d861_l3_ok
private def d867_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d867_tl_ok : checkDesubChildren certSigmaS1Tbl h860_st (A0.setP 0 1) 1 T 6 d867_tl = true := rfl
private def d868 : DesubTree := (DG 0 0)
private theorem d868_ok : checkDesubTree certSigmaS1Tbl h860_st ((A0.setP 0 1).setS 1 5) d868 = true := rfl
private def d867_l5 : List DesubTree := d868 :: d867_tl
private theorem d867_l5_ok : checkDesubChildren certSigmaS1Tbl h860_st (A0.setP 0 1) 1 T 5 d867_l5 = true := checkDesubChildren_cons_of d868_ok d867_tl_ok
private def d869 : DesubTree := (DG 0 0)
private theorem d869_ok : checkDesubTree certSigmaS1Tbl h860_st ((A0.setP 0 1).setS 1 4) d869 = true := rfl
private def d867_l4 : List DesubTree := d869 :: d867_l5
private theorem d867_l4_ok : checkDesubChildren certSigmaS1Tbl h860_st (A0.setP 0 1) 1 T 4 d867_l4 = true := checkDesubChildren_cons_of d869_ok d867_l5_ok
private def d870 : DesubTree := (DG 0 0)
private theorem d870_ok : checkDesubTree certSigmaS1Tbl h860_st ((A0.setP 0 1).setS 1 3) d870 = true := rfl
private def d867_l3 : List DesubTree := d870 :: d867_l4
private theorem d867_l3_ok : checkDesubChildren certSigmaS1Tbl h860_st (A0.setP 0 1) 1 T 3 d867_l3 = true := checkDesubChildren_cons_of d870_ok d867_l4_ok
private def d871 : DesubTree := (DG 0 0)
private theorem d871_ok : checkDesubTree certSigmaS1Tbl h860_st ((A0.setP 0 1).setS 1 2) d871 = true := rfl
private def d867_l2 : List DesubTree := d871 :: d867_l3
private theorem d867_l2_ok : checkDesubChildren certSigmaS1Tbl h860_st (A0.setP 0 1) 1 T 2 d867_l2 = true := checkDesubChildren_cons_of d871_ok d867_l3_ok
private def d872 : DesubTree := (DG 0 0)
private theorem d872_ok : checkDesubTree certSigmaS1Tbl h860_st ((A0.setP 0 1).setS 1 1) d872 = true := rfl
private def d867_l1 : List DesubTree := d872 :: d867_l2
private theorem d867_l1_ok : checkDesubChildren certSigmaS1Tbl h860_st (A0.setP 0 1) 1 T 1 d867_l1 = true := checkDesubChildren_cons_of d872_ok d867_l2_ok
private def d873 : DesubTree := (DG 0 0)
private theorem d873_ok : checkDesubTree certSigmaS1Tbl h860_st ((A0.setP 0 1).setS 1 0) d873 = true := rfl
private def d867_l0 : List DesubTree := d873 :: d867_l1
private theorem d867_l0_ok : checkDesubChildren certSigmaS1Tbl h860_st (A0.setP 0 1) 1 T 0 d867_l0 = true := checkDesubChildren_cons_of d873_ok d867_l1_ok
private def d867 : DesubTree := BS 1 d867_l0
private theorem d867_ok : checkDesubTree certSigmaS1Tbl h860_st (A0.setP 0 1) d867 = true := checkDesubTree_branchS_of rfl d867_l0_ok
private def d861_l1 : List DesubTree := d867 :: d861_l2
private theorem d861_l1_ok : checkDesubChildren certSigmaS1Tbl h860_st A0 0 F 1 d861_l1 = true := checkDesubChildren_cons_of d867_ok d861_l2_ok
private def d874_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d874_tl_ok : checkDesubChildren certSigmaS1Tbl h860_st (A0.setP 0 0) 1 T 4 d874_tl = true := rfl
private def d875 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d875_ok : checkDesubTree certSigmaS1Tbl h860_st ((A0.setP 0 0).setS 1 3) d875 = true := rfl
private def d874_l3 : List DesubTree := d875 :: d874_tl
private theorem d874_l3_ok : checkDesubChildren certSigmaS1Tbl h860_st (A0.setP 0 0) 1 T 3 d874_l3 = true := checkDesubChildren_cons_of d875_ok d874_tl_ok
private def d876 : DesubTree := (DG 0 0)
private theorem d876_ok : checkDesubTree certSigmaS1Tbl h860_st ((A0.setP 0 0).setS 1 2) d876 = true := rfl
private def d874_l2 : List DesubTree := d876 :: d874_l3
private theorem d874_l2_ok : checkDesubChildren certSigmaS1Tbl h860_st (A0.setP 0 0) 1 T 2 d874_l2 = true := checkDesubChildren_cons_of d876_ok d874_l3_ok
private def d877 : DesubTree := (DG 0 0)
private theorem d877_ok : checkDesubTree certSigmaS1Tbl h860_st ((A0.setP 0 0).setS 1 1) d877 = true := rfl
private def d874_l1 : List DesubTree := d877 :: d874_l2
private theorem d874_l1_ok : checkDesubChildren certSigmaS1Tbl h860_st (A0.setP 0 0) 1 T 1 d874_l1 = true := checkDesubChildren_cons_of d877_ok d874_l2_ok
private def d878 : DesubTree := (DG 0 0)
private theorem d878_ok : checkDesubTree certSigmaS1Tbl h860_st ((A0.setP 0 0).setS 1 0) d878 = true := rfl
private def d874_l0 : List DesubTree := d878 :: d874_l1
private theorem d874_l0_ok : checkDesubChildren certSigmaS1Tbl h860_st (A0.setP 0 0) 1 T 0 d874_l0 = true := checkDesubChildren_cons_of d878_ok d874_l1_ok
private def d874 : DesubTree := BS 1 d874_l0
private theorem d874_ok : checkDesubTree certSigmaS1Tbl h860_st (A0.setP 0 0) d874 = true := checkDesubTree_branchS_of rfl d874_l0_ok
private def d861_l0 : List DesubTree := d874 :: d861_l1
private theorem d861_l0_ok : checkDesubChildren certSigmaS1Tbl h860_st A0 0 F 0 d861_l0 = true := checkDesubChildren_cons_of d874_ok d861_l1_ok
private def d861 : DesubTree := BP 0 d861_l0
private theorem d861_ok : checkDesubTree certSigmaS1Tbl h860_st A0 d861 = true := checkDesubTree_branchP_of rfl d861_l0_ok
private def h860 : HereWit := HD d861
private theorem h860_ok : checkHereWit certSigmaS1Tbl st_2067 3 [T,T,F,F,T] h860 = true := checkHereWit_deadDesub_of (st' := h860_st) rfl d861_ok
private def h880 : HereWit := (DF 2)
private theorem h880_ok : checkHereWit certSigmaS1Tbl st_2067 3 [F,T,T,F,F,T] h880 = true := rfl
private def t881 : ShortTree := (PR 2 2)
private theorem t881_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,F,T,T,F,F,T] t881 = true := rfl
private def h883_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,T,T,F,F,T,T]] [] [F])] 7)
private def d884_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d884_tl_ok : checkDesubChildren certSigmaS1Tbl h883_st A0 0 F 7 d884_tl = true := rfl
private def d885 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d885_ok : checkDesubTree certSigmaS1Tbl h883_st (A0.setP 0 6) d885 = true := rfl
private def d884_l6 : List DesubTree := d885 :: d884_tl
private theorem d884_l6_ok : checkDesubChildren certSigmaS1Tbl h883_st A0 0 F 6 d884_l6 = true := checkDesubChildren_cons_of d885_ok d884_tl_ok
private def d886 : DesubTree := (DR 0)
private theorem d886_ok : checkDesubTree certSigmaS1Tbl h883_st (A0.setP 0 5) d886 = true := rfl
private def d884_l5 : List DesubTree := d886 :: d884_l6
private theorem d884_l5_ok : checkDesubChildren certSigmaS1Tbl h883_st A0 0 F 5 d884_l5 = true := checkDesubChildren_cons_of d886_ok d884_l6_ok
private def d887 : DesubTree := (DR 0)
private theorem d887_ok : checkDesubTree certSigmaS1Tbl h883_st (A0.setP 0 4) d887 = true := rfl
private def d884_l4 : List DesubTree := d887 :: d884_l5
private theorem d884_l4_ok : checkDesubChildren certSigmaS1Tbl h883_st A0 0 F 4 d884_l4 = true := checkDesubChildren_cons_of d887_ok d884_l5_ok
private def d888 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d888_ok : checkDesubTree certSigmaS1Tbl h883_st (A0.setP 0 3) d888 = true := rfl
private def d884_l3 : List DesubTree := d888 :: d884_l4
private theorem d884_l3_ok : checkDesubChildren certSigmaS1Tbl h883_st A0 0 F 3 d884_l3 = true := checkDesubChildren_cons_of d888_ok d884_l4_ok
private def d889 : DesubTree := (DR 0)
private theorem d889_ok : checkDesubTree certSigmaS1Tbl h883_st (A0.setP 0 2) d889 = true := rfl
private def d884_l2 : List DesubTree := d889 :: d884_l3
private theorem d884_l2_ok : checkDesubChildren certSigmaS1Tbl h883_st A0 0 F 2 d884_l2 = true := checkDesubChildren_cons_of d889_ok d884_l3_ok
private def d890_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d890_tl_ok : checkDesubChildren certSigmaS1Tbl h883_st (A0.setP 0 1) 1 T 6 d890_tl = true := rfl
private def d891 : DesubTree := (DG 0 0)
private theorem d891_ok : checkDesubTree certSigmaS1Tbl h883_st ((A0.setP 0 1).setS 1 5) d891 = true := rfl
private def d890_l5 : List DesubTree := d891 :: d890_tl
private theorem d890_l5_ok : checkDesubChildren certSigmaS1Tbl h883_st (A0.setP 0 1) 1 T 5 d890_l5 = true := checkDesubChildren_cons_of d891_ok d890_tl_ok
private def d892 : DesubTree := (DG 0 0)
private theorem d892_ok : checkDesubTree certSigmaS1Tbl h883_st ((A0.setP 0 1).setS 1 4) d892 = true := rfl
private def d890_l4 : List DesubTree := d892 :: d890_l5
private theorem d890_l4_ok : checkDesubChildren certSigmaS1Tbl h883_st (A0.setP 0 1) 1 T 4 d890_l4 = true := checkDesubChildren_cons_of d892_ok d890_l5_ok
private def d893 : DesubTree := (DG 0 0)
private theorem d893_ok : checkDesubTree certSigmaS1Tbl h883_st ((A0.setP 0 1).setS 1 3) d893 = true := rfl
private def d890_l3 : List DesubTree := d893 :: d890_l4
private theorem d890_l3_ok : checkDesubChildren certSigmaS1Tbl h883_st (A0.setP 0 1) 1 T 3 d890_l3 = true := checkDesubChildren_cons_of d893_ok d890_l4_ok
private def d894 : DesubTree := (DG 0 0)
private theorem d894_ok : checkDesubTree certSigmaS1Tbl h883_st ((A0.setP 0 1).setS 1 2) d894 = true := rfl
private def d890_l2 : List DesubTree := d894 :: d890_l3
private theorem d890_l2_ok : checkDesubChildren certSigmaS1Tbl h883_st (A0.setP 0 1) 1 T 2 d890_l2 = true := checkDesubChildren_cons_of d894_ok d890_l3_ok
private def d895 : DesubTree := (DG 0 0)
private theorem d895_ok : checkDesubTree certSigmaS1Tbl h883_st ((A0.setP 0 1).setS 1 1) d895 = true := rfl
private def d890_l1 : List DesubTree := d895 :: d890_l2
private theorem d890_l1_ok : checkDesubChildren certSigmaS1Tbl h883_st (A0.setP 0 1) 1 T 1 d890_l1 = true := checkDesubChildren_cons_of d895_ok d890_l2_ok
private def d896 : DesubTree := (DG 0 0)
private theorem d896_ok : checkDesubTree certSigmaS1Tbl h883_st ((A0.setP 0 1).setS 1 0) d896 = true := rfl
private def d890_l0 : List DesubTree := d896 :: d890_l1
private theorem d890_l0_ok : checkDesubChildren certSigmaS1Tbl h883_st (A0.setP 0 1) 1 T 0 d890_l0 = true := checkDesubChildren_cons_of d896_ok d890_l1_ok
private def d890 : DesubTree := BS 1 d890_l0
private theorem d890_ok : checkDesubTree certSigmaS1Tbl h883_st (A0.setP 0 1) d890 = true := checkDesubTree_branchS_of rfl d890_l0_ok
private def d884_l1 : List DesubTree := d890 :: d884_l2
private theorem d884_l1_ok : checkDesubChildren certSigmaS1Tbl h883_st A0 0 F 1 d884_l1 = true := checkDesubChildren_cons_of d890_ok d884_l2_ok
private def d897_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d897_tl_ok : checkDesubChildren certSigmaS1Tbl h883_st (A0.setP 0 0) 1 T 4 d897_tl = true := rfl
private def d898 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d898_ok : checkDesubTree certSigmaS1Tbl h883_st ((A0.setP 0 0).setS 1 3) d898 = true := rfl
private def d897_l3 : List DesubTree := d898 :: d897_tl
private theorem d897_l3_ok : checkDesubChildren certSigmaS1Tbl h883_st (A0.setP 0 0) 1 T 3 d897_l3 = true := checkDesubChildren_cons_of d898_ok d897_tl_ok
private def d899 : DesubTree := (DG 0 0)
private theorem d899_ok : checkDesubTree certSigmaS1Tbl h883_st ((A0.setP 0 0).setS 1 2) d899 = true := rfl
private def d897_l2 : List DesubTree := d899 :: d897_l3
private theorem d897_l2_ok : checkDesubChildren certSigmaS1Tbl h883_st (A0.setP 0 0) 1 T 2 d897_l2 = true := checkDesubChildren_cons_of d899_ok d897_l3_ok
private def d900 : DesubTree := (DG 0 0)
private theorem d900_ok : checkDesubTree certSigmaS1Tbl h883_st ((A0.setP 0 0).setS 1 1) d900 = true := rfl
private def d897_l1 : List DesubTree := d900 :: d897_l2
private theorem d897_l1_ok : checkDesubChildren certSigmaS1Tbl h883_st (A0.setP 0 0) 1 T 1 d897_l1 = true := checkDesubChildren_cons_of d900_ok d897_l2_ok
private def d901 : DesubTree := (DG 0 0)
private theorem d901_ok : checkDesubTree certSigmaS1Tbl h883_st ((A0.setP 0 0).setS 1 0) d901 = true := rfl
private def d897_l0 : List DesubTree := d901 :: d897_l1
private theorem d897_l0_ok : checkDesubChildren certSigmaS1Tbl h883_st (A0.setP 0 0) 1 T 0 d897_l0 = true := checkDesubChildren_cons_of d901_ok d897_l1_ok
private def d897 : DesubTree := BS 1 d897_l0
private theorem d897_ok : checkDesubTree certSigmaS1Tbl h883_st (A0.setP 0 0) d897 = true := checkDesubTree_branchS_of rfl d897_l0_ok
private def d884_l0 : List DesubTree := d897 :: d884_l1
private theorem d884_l0_ok : checkDesubChildren certSigmaS1Tbl h883_st A0 0 F 0 d884_l0 = true := checkDesubChildren_cons_of d897_ok d884_l1_ok
private def d884 : DesubTree := BP 0 d884_l0
private theorem d884_ok : checkDesubTree certSigmaS1Tbl h883_st A0 d884 = true := checkDesubTree_branchP_of rfl d884_l0_ok
private def h883 : HereWit := HD d884
private theorem h883_ok : checkHereWit certSigmaS1Tbl st_2067 3 [T,F,T,T,F,F,T] h883 = true := checkHereWit_deadDesub_of (st' := h883_st) rfl d884_ok
private def h903_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,T,T,F,F,T,T]] [] [F])] 7)
private def d904_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d904_tl_ok : checkDesubChildren certSigmaS1Tbl h903_st A0 0 F 7 d904_tl = true := rfl
private def d905 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d905_ok : checkDesubTree certSigmaS1Tbl h903_st (A0.setP 0 6) d905 = true := rfl
private def d904_l6 : List DesubTree := d905 :: d904_tl
private theorem d904_l6_ok : checkDesubChildren certSigmaS1Tbl h903_st A0 0 F 6 d904_l6 = true := checkDesubChildren_cons_of d905_ok d904_tl_ok
private def d906 : DesubTree := (DR 0)
private theorem d906_ok : checkDesubTree certSigmaS1Tbl h903_st (A0.setP 0 5) d906 = true := rfl
private def d904_l5 : List DesubTree := d906 :: d904_l6
private theorem d904_l5_ok : checkDesubChildren certSigmaS1Tbl h903_st A0 0 F 5 d904_l5 = true := checkDesubChildren_cons_of d906_ok d904_l6_ok
private def d907 : DesubTree := (DR 0)
private theorem d907_ok : checkDesubTree certSigmaS1Tbl h903_st (A0.setP 0 4) d907 = true := rfl
private def d904_l4 : List DesubTree := d907 :: d904_l5
private theorem d904_l4_ok : checkDesubChildren certSigmaS1Tbl h903_st A0 0 F 4 d904_l4 = true := checkDesubChildren_cons_of d907_ok d904_l5_ok
private def d908 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d908_ok : checkDesubTree certSigmaS1Tbl h903_st (A0.setP 0 3) d908 = true := rfl
private def d904_l3 : List DesubTree := d908 :: d904_l4
private theorem d904_l3_ok : checkDesubChildren certSigmaS1Tbl h903_st A0 0 F 3 d904_l3 = true := checkDesubChildren_cons_of d908_ok d904_l4_ok
private def d909 : DesubTree := (DR 0)
private theorem d909_ok : checkDesubTree certSigmaS1Tbl h903_st (A0.setP 0 2) d909 = true := rfl
private def d904_l2 : List DesubTree := d909 :: d904_l3
private theorem d904_l2_ok : checkDesubChildren certSigmaS1Tbl h903_st A0 0 F 2 d904_l2 = true := checkDesubChildren_cons_of d909_ok d904_l3_ok
private def d910_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d910_tl_ok : checkDesubChildren certSigmaS1Tbl h903_st (A0.setP 0 1) 1 T 6 d910_tl = true := rfl
private def d911 : DesubTree := (DG 0 0)
private theorem d911_ok : checkDesubTree certSigmaS1Tbl h903_st ((A0.setP 0 1).setS 1 5) d911 = true := rfl
private def d910_l5 : List DesubTree := d911 :: d910_tl
private theorem d910_l5_ok : checkDesubChildren certSigmaS1Tbl h903_st (A0.setP 0 1) 1 T 5 d910_l5 = true := checkDesubChildren_cons_of d911_ok d910_tl_ok
private def d912 : DesubTree := (DG 0 0)
private theorem d912_ok : checkDesubTree certSigmaS1Tbl h903_st ((A0.setP 0 1).setS 1 4) d912 = true := rfl
private def d910_l4 : List DesubTree := d912 :: d910_l5
private theorem d910_l4_ok : checkDesubChildren certSigmaS1Tbl h903_st (A0.setP 0 1) 1 T 4 d910_l4 = true := checkDesubChildren_cons_of d912_ok d910_l5_ok
private def d913 : DesubTree := (DG 0 0)
private theorem d913_ok : checkDesubTree certSigmaS1Tbl h903_st ((A0.setP 0 1).setS 1 3) d913 = true := rfl
private def d910_l3 : List DesubTree := d913 :: d910_l4
private theorem d910_l3_ok : checkDesubChildren certSigmaS1Tbl h903_st (A0.setP 0 1) 1 T 3 d910_l3 = true := checkDesubChildren_cons_of d913_ok d910_l4_ok
private def d914 : DesubTree := (DG 0 0)
private theorem d914_ok : checkDesubTree certSigmaS1Tbl h903_st ((A0.setP 0 1).setS 1 2) d914 = true := rfl
private def d910_l2 : List DesubTree := d914 :: d910_l3
private theorem d910_l2_ok : checkDesubChildren certSigmaS1Tbl h903_st (A0.setP 0 1) 1 T 2 d910_l2 = true := checkDesubChildren_cons_of d914_ok d910_l3_ok
private def d915 : DesubTree := (DG 0 0)
private theorem d915_ok : checkDesubTree certSigmaS1Tbl h903_st ((A0.setP 0 1).setS 1 1) d915 = true := rfl
private def d910_l1 : List DesubTree := d915 :: d910_l2
private theorem d910_l1_ok : checkDesubChildren certSigmaS1Tbl h903_st (A0.setP 0 1) 1 T 1 d910_l1 = true := checkDesubChildren_cons_of d915_ok d910_l2_ok
private def d916 : DesubTree := (DG 0 0)
private theorem d916_ok : checkDesubTree certSigmaS1Tbl h903_st ((A0.setP 0 1).setS 1 0) d916 = true := rfl
private def d910_l0 : List DesubTree := d916 :: d910_l1
private theorem d910_l0_ok : checkDesubChildren certSigmaS1Tbl h903_st (A0.setP 0 1) 1 T 0 d910_l0 = true := checkDesubChildren_cons_of d916_ok d910_l1_ok
private def d910 : DesubTree := BS 1 d910_l0
private theorem d910_ok : checkDesubTree certSigmaS1Tbl h903_st (A0.setP 0 1) d910 = true := checkDesubTree_branchS_of rfl d910_l0_ok
private def d904_l1 : List DesubTree := d910 :: d904_l2
private theorem d904_l1_ok : checkDesubChildren certSigmaS1Tbl h903_st A0 0 F 1 d904_l1 = true := checkDesubChildren_cons_of d910_ok d904_l2_ok
private def d917_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d917_tl_ok : checkDesubChildren certSigmaS1Tbl h903_st (A0.setP 0 0) 1 T 4 d917_tl = true := rfl
private def d918 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d918_ok : checkDesubTree certSigmaS1Tbl h903_st ((A0.setP 0 0).setS 1 3) d918 = true := rfl
private def d917_l3 : List DesubTree := d918 :: d917_tl
private theorem d917_l3_ok : checkDesubChildren certSigmaS1Tbl h903_st (A0.setP 0 0) 1 T 3 d917_l3 = true := checkDesubChildren_cons_of d918_ok d917_tl_ok
private def d919 : DesubTree := (DG 0 0)
private theorem d919_ok : checkDesubTree certSigmaS1Tbl h903_st ((A0.setP 0 0).setS 1 2) d919 = true := rfl
private def d917_l2 : List DesubTree := d919 :: d917_l3
private theorem d917_l2_ok : checkDesubChildren certSigmaS1Tbl h903_st (A0.setP 0 0) 1 T 2 d917_l2 = true := checkDesubChildren_cons_of d919_ok d917_l3_ok
private def d920 : DesubTree := (DG 0 0)
private theorem d920_ok : checkDesubTree certSigmaS1Tbl h903_st ((A0.setP 0 0).setS 1 1) d920 = true := rfl
private def d917_l1 : List DesubTree := d920 :: d917_l2
private theorem d917_l1_ok : checkDesubChildren certSigmaS1Tbl h903_st (A0.setP 0 0) 1 T 1 d917_l1 = true := checkDesubChildren_cons_of d920_ok d917_l2_ok
private def d921 : DesubTree := (DG 0 0)
private theorem d921_ok : checkDesubTree certSigmaS1Tbl h903_st ((A0.setP 0 0).setS 1 0) d921 = true := rfl
private def d917_l0 : List DesubTree := d921 :: d917_l1
private theorem d917_l0_ok : checkDesubChildren certSigmaS1Tbl h903_st (A0.setP 0 0) 1 T 0 d917_l0 = true := checkDesubChildren_cons_of d921_ok d917_l1_ok
private def d917 : DesubTree := BS 1 d917_l0
private theorem d917_ok : checkDesubTree certSigmaS1Tbl h903_st (A0.setP 0 0) d917 = true := checkDesubTree_branchS_of rfl d917_l0_ok
private def d904_l0 : List DesubTree := d917 :: d904_l1
private theorem d904_l0_ok : checkDesubChildren certSigmaS1Tbl h903_st A0 0 F 0 d904_l0 = true := checkDesubChildren_cons_of d917_ok d904_l1_ok
private def d904 : DesubTree := BP 0 d904_l0
private theorem d904_ok : checkDesubTree certSigmaS1Tbl h903_st A0 d904 = true := checkDesubTree_branchP_of rfl d904_l0_ok
private def h903 : HereWit := HD d904
private theorem h903_ok : checkHereWit certSigmaS1Tbl st_2067 3 [F,T,F,T,T,F,F,T] h903 = true := checkHereWit_deadDesub_of (st' := h903_st) rfl d904_ok
private def h923 : HereWit := (DF 2)
private theorem h923_ok : checkHereWit certSigmaS1Tbl st_2067 3 [F,F,T,F,T,T,F,F,T] h923 = true := rfl
private def t924 : ShortTree := PF
private theorem t924_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,F,F,T,F,T,T,F,F,T] t924 = true := rfl
private def h926_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T,T,F,F,T,T]] [] [F])] 7)
private def d927_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d927_tl_ok : checkDesubChildren certSigmaS1Tbl h926_st A0 0 F 7 d927_tl = true := rfl
private def d928 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d928_ok : checkDesubTree certSigmaS1Tbl h926_st (A0.setP 0 6) d928 = true := rfl
private def d927_l6 : List DesubTree := d928 :: d927_tl
private theorem d927_l6_ok : checkDesubChildren certSigmaS1Tbl h926_st A0 0 F 6 d927_l6 = true := checkDesubChildren_cons_of d928_ok d927_tl_ok
private def d929 : DesubTree := (DR 0)
private theorem d929_ok : checkDesubTree certSigmaS1Tbl h926_st (A0.setP 0 5) d929 = true := rfl
private def d927_l5 : List DesubTree := d929 :: d927_l6
private theorem d927_l5_ok : checkDesubChildren certSigmaS1Tbl h926_st A0 0 F 5 d927_l5 = true := checkDesubChildren_cons_of d929_ok d927_l6_ok
private def d930 : DesubTree := (DR 0)
private theorem d930_ok : checkDesubTree certSigmaS1Tbl h926_st (A0.setP 0 4) d930 = true := rfl
private def d927_l4 : List DesubTree := d930 :: d927_l5
private theorem d927_l4_ok : checkDesubChildren certSigmaS1Tbl h926_st A0 0 F 4 d927_l4 = true := checkDesubChildren_cons_of d930_ok d927_l5_ok
private def d931 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d931_ok : checkDesubTree certSigmaS1Tbl h926_st (A0.setP 0 3) d931 = true := rfl
private def d927_l3 : List DesubTree := d931 :: d927_l4
private theorem d927_l3_ok : checkDesubChildren certSigmaS1Tbl h926_st A0 0 F 3 d927_l3 = true := checkDesubChildren_cons_of d931_ok d927_l4_ok
private def d932 : DesubTree := (DR 0)
private theorem d932_ok : checkDesubTree certSigmaS1Tbl h926_st (A0.setP 0 2) d932 = true := rfl
private def d927_l2 : List DesubTree := d932 :: d927_l3
private theorem d927_l2_ok : checkDesubChildren certSigmaS1Tbl h926_st A0 0 F 2 d927_l2 = true := checkDesubChildren_cons_of d932_ok d927_l3_ok
private def d933_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d933_tl_ok : checkDesubChildren certSigmaS1Tbl h926_st (A0.setP 0 1) 1 T 6 d933_tl = true := rfl
private def d934 : DesubTree := (DG 0 0)
private theorem d934_ok : checkDesubTree certSigmaS1Tbl h926_st ((A0.setP 0 1).setS 1 5) d934 = true := rfl
private def d933_l5 : List DesubTree := d934 :: d933_tl
private theorem d933_l5_ok : checkDesubChildren certSigmaS1Tbl h926_st (A0.setP 0 1) 1 T 5 d933_l5 = true := checkDesubChildren_cons_of d934_ok d933_tl_ok
private def d935 : DesubTree := (DG 0 0)
private theorem d935_ok : checkDesubTree certSigmaS1Tbl h926_st ((A0.setP 0 1).setS 1 4) d935 = true := rfl
private def d933_l4 : List DesubTree := d935 :: d933_l5
private theorem d933_l4_ok : checkDesubChildren certSigmaS1Tbl h926_st (A0.setP 0 1) 1 T 4 d933_l4 = true := checkDesubChildren_cons_of d935_ok d933_l5_ok
private def d936 : DesubTree := (DG 0 0)
private theorem d936_ok : checkDesubTree certSigmaS1Tbl h926_st ((A0.setP 0 1).setS 1 3) d936 = true := rfl
private def d933_l3 : List DesubTree := d936 :: d933_l4
private theorem d933_l3_ok : checkDesubChildren certSigmaS1Tbl h926_st (A0.setP 0 1) 1 T 3 d933_l3 = true := checkDesubChildren_cons_of d936_ok d933_l4_ok
private def d937 : DesubTree := (DG 0 0)
private theorem d937_ok : checkDesubTree certSigmaS1Tbl h926_st ((A0.setP 0 1).setS 1 2) d937 = true := rfl
private def d933_l2 : List DesubTree := d937 :: d933_l3
private theorem d933_l2_ok : checkDesubChildren certSigmaS1Tbl h926_st (A0.setP 0 1) 1 T 2 d933_l2 = true := checkDesubChildren_cons_of d937_ok d933_l3_ok
private def d938 : DesubTree := (DG 0 0)
private theorem d938_ok : checkDesubTree certSigmaS1Tbl h926_st ((A0.setP 0 1).setS 1 1) d938 = true := rfl
private def d933_l1 : List DesubTree := d938 :: d933_l2
private theorem d933_l1_ok : checkDesubChildren certSigmaS1Tbl h926_st (A0.setP 0 1) 1 T 1 d933_l1 = true := checkDesubChildren_cons_of d938_ok d933_l2_ok
private def d939 : DesubTree := (DG 0 0)
private theorem d939_ok : checkDesubTree certSigmaS1Tbl h926_st ((A0.setP 0 1).setS 1 0) d939 = true := rfl
private def d933_l0 : List DesubTree := d939 :: d933_l1
private theorem d933_l0_ok : checkDesubChildren certSigmaS1Tbl h926_st (A0.setP 0 1) 1 T 0 d933_l0 = true := checkDesubChildren_cons_of d939_ok d933_l1_ok
private def d933 : DesubTree := BS 1 d933_l0
private theorem d933_ok : checkDesubTree certSigmaS1Tbl h926_st (A0.setP 0 1) d933 = true := checkDesubTree_branchS_of rfl d933_l0_ok
private def d927_l1 : List DesubTree := d933 :: d927_l2
private theorem d927_l1_ok : checkDesubChildren certSigmaS1Tbl h926_st A0 0 F 1 d927_l1 = true := checkDesubChildren_cons_of d933_ok d927_l2_ok
private def d940_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d940_tl_ok : checkDesubChildren certSigmaS1Tbl h926_st (A0.setP 0 0) 1 T 4 d940_tl = true := rfl
private def d941 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d941_ok : checkDesubTree certSigmaS1Tbl h926_st ((A0.setP 0 0).setS 1 3) d941 = true := rfl
private def d940_l3 : List DesubTree := d941 :: d940_tl
private theorem d940_l3_ok : checkDesubChildren certSigmaS1Tbl h926_st (A0.setP 0 0) 1 T 3 d940_l3 = true := checkDesubChildren_cons_of d941_ok d940_tl_ok
private def d942 : DesubTree := (DG 0 0)
private theorem d942_ok : checkDesubTree certSigmaS1Tbl h926_st ((A0.setP 0 0).setS 1 2) d942 = true := rfl
private def d940_l2 : List DesubTree := d942 :: d940_l3
private theorem d940_l2_ok : checkDesubChildren certSigmaS1Tbl h926_st (A0.setP 0 0) 1 T 2 d940_l2 = true := checkDesubChildren_cons_of d942_ok d940_l3_ok
private def d943 : DesubTree := (DG 0 0)
private theorem d943_ok : checkDesubTree certSigmaS1Tbl h926_st ((A0.setP 0 0).setS 1 1) d943 = true := rfl
private def d940_l1 : List DesubTree := d943 :: d940_l2
private theorem d940_l1_ok : checkDesubChildren certSigmaS1Tbl h926_st (A0.setP 0 0) 1 T 1 d940_l1 = true := checkDesubChildren_cons_of d943_ok d940_l2_ok
private def d944 : DesubTree := (DG 0 0)
private theorem d944_ok : checkDesubTree certSigmaS1Tbl h926_st ((A0.setP 0 0).setS 1 0) d944 = true := rfl
private def d940_l0 : List DesubTree := d944 :: d940_l1
private theorem d940_l0_ok : checkDesubChildren certSigmaS1Tbl h926_st (A0.setP 0 0) 1 T 0 d940_l0 = true := checkDesubChildren_cons_of d944_ok d940_l1_ok
private def d940 : DesubTree := BS 1 d940_l0
private theorem d940_ok : checkDesubTree certSigmaS1Tbl h926_st (A0.setP 0 0) d940 = true := checkDesubTree_branchS_of rfl d940_l0_ok
private def d927_l0 : List DesubTree := d940 :: d927_l1
private theorem d927_l0_ok : checkDesubChildren certSigmaS1Tbl h926_st A0 0 F 0 d927_l0 = true := checkDesubChildren_cons_of d940_ok d927_l1_ok
private def d927 : DesubTree := BP 0 d927_l0
private theorem d927_ok : checkDesubTree certSigmaS1Tbl h926_st A0 d927 = true := checkDesubTree_branchP_of rfl d927_l0_ok
private def h926 : HereWit := HD d927
private theorem h926_ok : checkHereWit certSigmaS1Tbl st_2067 3 [T,F,F,T,F,T,T,F,F,T] h926 = true := checkHereWit_deadDesub_of (st' := h926_st) rfl d927_ok
private def h946_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F,F,T,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,F,T,F,T,T,F,F,T,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,F,T,F,T,T,F,F,T,T]] [] [F])] 7)
private def d947_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d947_tl_ok : checkDesubChildren certSigmaS1Tbl h946_st A0 0 F 7 d947_tl = true := rfl
private def d948 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d948_ok : checkDesubTree certSigmaS1Tbl h946_st (A0.setP 0 6) d948 = true := rfl
private def d947_l6 : List DesubTree := d948 :: d947_tl
private theorem d947_l6_ok : checkDesubChildren certSigmaS1Tbl h946_st A0 0 F 6 d947_l6 = true := checkDesubChildren_cons_of d948_ok d947_tl_ok
private def d949 : DesubTree := (DR 0)
private theorem d949_ok : checkDesubTree certSigmaS1Tbl h946_st (A0.setP 0 5) d949 = true := rfl
private def d947_l5 : List DesubTree := d949 :: d947_l6
private theorem d947_l5_ok : checkDesubChildren certSigmaS1Tbl h946_st A0 0 F 5 d947_l5 = true := checkDesubChildren_cons_of d949_ok d947_l6_ok
private def d950 : DesubTree := (DR 0)
private theorem d950_ok : checkDesubTree certSigmaS1Tbl h946_st (A0.setP 0 4) d950 = true := rfl
private def d947_l4 : List DesubTree := d950 :: d947_l5
private theorem d947_l4_ok : checkDesubChildren certSigmaS1Tbl h946_st A0 0 F 4 d947_l4 = true := checkDesubChildren_cons_of d950_ok d947_l5_ok
private def d951 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d951_ok : checkDesubTree certSigmaS1Tbl h946_st (A0.setP 0 3) d951 = true := rfl
private def d947_l3 : List DesubTree := d951 :: d947_l4
private theorem d947_l3_ok : checkDesubChildren certSigmaS1Tbl h946_st A0 0 F 3 d947_l3 = true := checkDesubChildren_cons_of d951_ok d947_l4_ok
private def d952 : DesubTree := (DR 0)
private theorem d952_ok : checkDesubTree certSigmaS1Tbl h946_st (A0.setP 0 2) d952 = true := rfl
private def d947_l2 : List DesubTree := d952 :: d947_l3
private theorem d947_l2_ok : checkDesubChildren certSigmaS1Tbl h946_st A0 0 F 2 d947_l2 = true := checkDesubChildren_cons_of d952_ok d947_l3_ok
private def d953_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d953_tl_ok : checkDesubChildren certSigmaS1Tbl h946_st (A0.setP 0 1) 1 T 6 d953_tl = true := rfl
private def d954 : DesubTree := (DG 0 0)
private theorem d954_ok : checkDesubTree certSigmaS1Tbl h946_st ((A0.setP 0 1).setS 1 5) d954 = true := rfl
private def d953_l5 : List DesubTree := d954 :: d953_tl
private theorem d953_l5_ok : checkDesubChildren certSigmaS1Tbl h946_st (A0.setP 0 1) 1 T 5 d953_l5 = true := checkDesubChildren_cons_of d954_ok d953_tl_ok
private def d955 : DesubTree := (DG 0 0)
private theorem d955_ok : checkDesubTree certSigmaS1Tbl h946_st ((A0.setP 0 1).setS 1 4) d955 = true := rfl
private def d953_l4 : List DesubTree := d955 :: d953_l5
private theorem d953_l4_ok : checkDesubChildren certSigmaS1Tbl h946_st (A0.setP 0 1) 1 T 4 d953_l4 = true := checkDesubChildren_cons_of d955_ok d953_l5_ok
private def d956 : DesubTree := (DG 0 0)
private theorem d956_ok : checkDesubTree certSigmaS1Tbl h946_st ((A0.setP 0 1).setS 1 3) d956 = true := rfl
private def d953_l3 : List DesubTree := d956 :: d953_l4
private theorem d953_l3_ok : checkDesubChildren certSigmaS1Tbl h946_st (A0.setP 0 1) 1 T 3 d953_l3 = true := checkDesubChildren_cons_of d956_ok d953_l4_ok
private def d957 : DesubTree := (DG 0 0)
private theorem d957_ok : checkDesubTree certSigmaS1Tbl h946_st ((A0.setP 0 1).setS 1 2) d957 = true := rfl
private def d953_l2 : List DesubTree := d957 :: d953_l3
private theorem d953_l2_ok : checkDesubChildren certSigmaS1Tbl h946_st (A0.setP 0 1) 1 T 2 d953_l2 = true := checkDesubChildren_cons_of d957_ok d953_l3_ok
private def d958 : DesubTree := (DG 0 0)
private theorem d958_ok : checkDesubTree certSigmaS1Tbl h946_st ((A0.setP 0 1).setS 1 1) d958 = true := rfl
private def d953_l1 : List DesubTree := d958 :: d953_l2
private theorem d953_l1_ok : checkDesubChildren certSigmaS1Tbl h946_st (A0.setP 0 1) 1 T 1 d953_l1 = true := checkDesubChildren_cons_of d958_ok d953_l2_ok
private def d959 : DesubTree := (DG 0 0)
private theorem d959_ok : checkDesubTree certSigmaS1Tbl h946_st ((A0.setP 0 1).setS 1 0) d959 = true := rfl
private def d953_l0 : List DesubTree := d959 :: d953_l1
private theorem d953_l0_ok : checkDesubChildren certSigmaS1Tbl h946_st (A0.setP 0 1) 1 T 0 d953_l0 = true := checkDesubChildren_cons_of d959_ok d953_l1_ok
private def d953 : DesubTree := BS 1 d953_l0
private theorem d953_ok : checkDesubTree certSigmaS1Tbl h946_st (A0.setP 0 1) d953 = true := checkDesubTree_branchS_of rfl d953_l0_ok
private def d947_l1 : List DesubTree := d953 :: d947_l2
private theorem d947_l1_ok : checkDesubChildren certSigmaS1Tbl h946_st A0 0 F 1 d947_l1 = true := checkDesubChildren_cons_of d953_ok d947_l2_ok
private def d960_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d960_tl_ok : checkDesubChildren certSigmaS1Tbl h946_st (A0.setP 0 0) 1 T 4 d960_tl = true := rfl
private def d961 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d961_ok : checkDesubTree certSigmaS1Tbl h946_st ((A0.setP 0 0).setS 1 3) d961 = true := rfl
private def d960_l3 : List DesubTree := d961 :: d960_tl
private theorem d960_l3_ok : checkDesubChildren certSigmaS1Tbl h946_st (A0.setP 0 0) 1 T 3 d960_l3 = true := checkDesubChildren_cons_of d961_ok d960_tl_ok
private def d962 : DesubTree := (DG 0 0)
private theorem d962_ok : checkDesubTree certSigmaS1Tbl h946_st ((A0.setP 0 0).setS 1 2) d962 = true := rfl
private def d960_l2 : List DesubTree := d962 :: d960_l3
private theorem d960_l2_ok : checkDesubChildren certSigmaS1Tbl h946_st (A0.setP 0 0) 1 T 2 d960_l2 = true := checkDesubChildren_cons_of d962_ok d960_l3_ok
private def d963 : DesubTree := (DG 0 0)
private theorem d963_ok : checkDesubTree certSigmaS1Tbl h946_st ((A0.setP 0 0).setS 1 1) d963 = true := rfl
private def d960_l1 : List DesubTree := d963 :: d960_l2
private theorem d960_l1_ok : checkDesubChildren certSigmaS1Tbl h946_st (A0.setP 0 0) 1 T 1 d960_l1 = true := checkDesubChildren_cons_of d963_ok d960_l2_ok
private def d964 : DesubTree := (DG 0 0)
private theorem d964_ok : checkDesubTree certSigmaS1Tbl h946_st ((A0.setP 0 0).setS 1 0) d964 = true := rfl
private def d960_l0 : List DesubTree := d964 :: d960_l1
private theorem d960_l0_ok : checkDesubChildren certSigmaS1Tbl h946_st (A0.setP 0 0) 1 T 0 d960_l0 = true := checkDesubChildren_cons_of d964_ok d960_l1_ok
private def d960 : DesubTree := BS 1 d960_l0
private theorem d960_ok : checkDesubTree certSigmaS1Tbl h946_st (A0.setP 0 0) d960 = true := checkDesubTree_branchS_of rfl d960_l0_ok
private def d947_l0 : List DesubTree := d960 :: d947_l1
private theorem d947_l0_ok : checkDesubChildren certSigmaS1Tbl h946_st A0 0 F 0 d947_l0 = true := checkDesubChildren_cons_of d960_ok d947_l1_ok
private def d947 : DesubTree := BP 0 d947_l0
private theorem d947_ok : checkDesubTree certSigmaS1Tbl h946_st A0 d947 = true := checkDesubTree_branchP_of rfl d947_l0_ok
private def h946 : HereWit := HD d947
private theorem h946_ok : checkHereWit certSigmaS1Tbl st_2067 3 [F,T,F,F,T,F,T,T,F,F,T] h946 = true := checkHereWit_deadDesub_of (st' := h946_st) rfl d947_ok
private def t965 : ShortTree := (SL (DF 2))
private theorem t965_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,F,T,F,F,T,F,T,T,F,F,T] t965 = true := rfl
private def t966 : ShortTree := PF
private theorem t966_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,F,T,F,F,T,F,T,T,F,F,T] t966 = true := rfl
private def t945 : ShortTree := SN (some h946) t965 t966
private theorem t945_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,T,F,F,T,F,T,T,F,F,T] t945 = true := checkShortTree_node_of h946_ok t965_ok t966_ok
private def h968_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F,T,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,T,T,F,F,T,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,F,T,T,F,F,T,T]] [] [F])] 7)
private def d969_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d969_tl_ok : checkDesubChildren certSigmaS1Tbl h968_st A0 0 F 7 d969_tl = true := rfl
private def d970 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d970_ok : checkDesubTree certSigmaS1Tbl h968_st (A0.setP 0 6) d970 = true := rfl
private def d969_l6 : List DesubTree := d970 :: d969_tl
private theorem d969_l6_ok : checkDesubChildren certSigmaS1Tbl h968_st A0 0 F 6 d969_l6 = true := checkDesubChildren_cons_of d970_ok d969_tl_ok
private def d971 : DesubTree := (DR 0)
private theorem d971_ok : checkDesubTree certSigmaS1Tbl h968_st (A0.setP 0 5) d971 = true := rfl
private def d969_l5 : List DesubTree := d971 :: d969_l6
private theorem d969_l5_ok : checkDesubChildren certSigmaS1Tbl h968_st A0 0 F 5 d969_l5 = true := checkDesubChildren_cons_of d971_ok d969_l6_ok
private def d972 : DesubTree := (DR 0)
private theorem d972_ok : checkDesubTree certSigmaS1Tbl h968_st (A0.setP 0 4) d972 = true := rfl
private def d969_l4 : List DesubTree := d972 :: d969_l5
private theorem d969_l4_ok : checkDesubChildren certSigmaS1Tbl h968_st A0 0 F 4 d969_l4 = true := checkDesubChildren_cons_of d972_ok d969_l5_ok
private def d973 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d973_ok : checkDesubTree certSigmaS1Tbl h968_st (A0.setP 0 3) d973 = true := rfl
private def d969_l3 : List DesubTree := d973 :: d969_l4
private theorem d969_l3_ok : checkDesubChildren certSigmaS1Tbl h968_st A0 0 F 3 d969_l3 = true := checkDesubChildren_cons_of d973_ok d969_l4_ok
private def d974 : DesubTree := (DR 0)
private theorem d974_ok : checkDesubTree certSigmaS1Tbl h968_st (A0.setP 0 2) d974 = true := rfl
private def d969_l2 : List DesubTree := d974 :: d969_l3
private theorem d969_l2_ok : checkDesubChildren certSigmaS1Tbl h968_st A0 0 F 2 d969_l2 = true := checkDesubChildren_cons_of d974_ok d969_l3_ok
private def d975_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d975_tl_ok : checkDesubChildren certSigmaS1Tbl h968_st (A0.setP 0 1) 1 T 6 d975_tl = true := rfl
private def d976 : DesubTree := (DG 0 0)
private theorem d976_ok : checkDesubTree certSigmaS1Tbl h968_st ((A0.setP 0 1).setS 1 5) d976 = true := rfl
private def d975_l5 : List DesubTree := d976 :: d975_tl
private theorem d975_l5_ok : checkDesubChildren certSigmaS1Tbl h968_st (A0.setP 0 1) 1 T 5 d975_l5 = true := checkDesubChildren_cons_of d976_ok d975_tl_ok
private def d977 : DesubTree := (DG 0 0)
private theorem d977_ok : checkDesubTree certSigmaS1Tbl h968_st ((A0.setP 0 1).setS 1 4) d977 = true := rfl
private def d975_l4 : List DesubTree := d977 :: d975_l5
private theorem d975_l4_ok : checkDesubChildren certSigmaS1Tbl h968_st (A0.setP 0 1) 1 T 4 d975_l4 = true := checkDesubChildren_cons_of d977_ok d975_l5_ok
private def d978 : DesubTree := (DG 0 0)
private theorem d978_ok : checkDesubTree certSigmaS1Tbl h968_st ((A0.setP 0 1).setS 1 3) d978 = true := rfl
private def d975_l3 : List DesubTree := d978 :: d975_l4
private theorem d975_l3_ok : checkDesubChildren certSigmaS1Tbl h968_st (A0.setP 0 1) 1 T 3 d975_l3 = true := checkDesubChildren_cons_of d978_ok d975_l4_ok
private def d979 : DesubTree := (DG 0 0)
private theorem d979_ok : checkDesubTree certSigmaS1Tbl h968_st ((A0.setP 0 1).setS 1 2) d979 = true := rfl
private def d975_l2 : List DesubTree := d979 :: d975_l3
private theorem d975_l2_ok : checkDesubChildren certSigmaS1Tbl h968_st (A0.setP 0 1) 1 T 2 d975_l2 = true := checkDesubChildren_cons_of d979_ok d975_l3_ok
private def d980 : DesubTree := (DG 0 0)
private theorem d980_ok : checkDesubTree certSigmaS1Tbl h968_st ((A0.setP 0 1).setS 1 1) d980 = true := rfl
private def d975_l1 : List DesubTree := d980 :: d975_l2
private theorem d975_l1_ok : checkDesubChildren certSigmaS1Tbl h968_st (A0.setP 0 1) 1 T 1 d975_l1 = true := checkDesubChildren_cons_of d980_ok d975_l2_ok
private def d981 : DesubTree := (DG 0 0)
private theorem d981_ok : checkDesubTree certSigmaS1Tbl h968_st ((A0.setP 0 1).setS 1 0) d981 = true := rfl
private def d975_l0 : List DesubTree := d981 :: d975_l1
private theorem d975_l0_ok : checkDesubChildren certSigmaS1Tbl h968_st (A0.setP 0 1) 1 T 0 d975_l0 = true := checkDesubChildren_cons_of d981_ok d975_l1_ok
private def d975 : DesubTree := BS 1 d975_l0
private theorem d975_ok : checkDesubTree certSigmaS1Tbl h968_st (A0.setP 0 1) d975 = true := checkDesubTree_branchS_of rfl d975_l0_ok
private def d969_l1 : List DesubTree := d975 :: d969_l2
private theorem d969_l1_ok : checkDesubChildren certSigmaS1Tbl h968_st A0 0 F 1 d969_l1 = true := checkDesubChildren_cons_of d975_ok d969_l2_ok
private def d982_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d982_tl_ok : checkDesubChildren certSigmaS1Tbl h968_st (A0.setP 0 0) 1 T 4 d982_tl = true := rfl
private def d983 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d983_ok : checkDesubTree certSigmaS1Tbl h968_st ((A0.setP 0 0).setS 1 3) d983 = true := rfl
private def d982_l3 : List DesubTree := d983 :: d982_tl
private theorem d982_l3_ok : checkDesubChildren certSigmaS1Tbl h968_st (A0.setP 0 0) 1 T 3 d982_l3 = true := checkDesubChildren_cons_of d983_ok d982_tl_ok
private def d984 : DesubTree := (DG 0 0)
private theorem d984_ok : checkDesubTree certSigmaS1Tbl h968_st ((A0.setP 0 0).setS 1 2) d984 = true := rfl
private def d982_l2 : List DesubTree := d984 :: d982_l3
private theorem d982_l2_ok : checkDesubChildren certSigmaS1Tbl h968_st (A0.setP 0 0) 1 T 2 d982_l2 = true := checkDesubChildren_cons_of d984_ok d982_l3_ok
private def d985 : DesubTree := (DG 0 0)
private theorem d985_ok : checkDesubTree certSigmaS1Tbl h968_st ((A0.setP 0 0).setS 1 1) d985 = true := rfl
private def d982_l1 : List DesubTree := d985 :: d982_l2
private theorem d982_l1_ok : checkDesubChildren certSigmaS1Tbl h968_st (A0.setP 0 0) 1 T 1 d982_l1 = true := checkDesubChildren_cons_of d985_ok d982_l2_ok
private def d986 : DesubTree := (DG 0 0)
private theorem d986_ok : checkDesubTree certSigmaS1Tbl h968_st ((A0.setP 0 0).setS 1 0) d986 = true := rfl
private def d982_l0 : List DesubTree := d986 :: d982_l1
private theorem d982_l0_ok : checkDesubChildren certSigmaS1Tbl h968_st (A0.setP 0 0) 1 T 0 d982_l0 = true := checkDesubChildren_cons_of d986_ok d982_l1_ok
private def d982 : DesubTree := BS 1 d982_l0
private theorem d982_ok : checkDesubTree certSigmaS1Tbl h968_st (A0.setP 0 0) d982 = true := checkDesubTree_branchS_of rfl d982_l0_ok
private def d969_l0 : List DesubTree := d982 :: d969_l1
private theorem d969_l0_ok : checkDesubChildren certSigmaS1Tbl h968_st A0 0 F 0 d969_l0 = true := checkDesubChildren_cons_of d982_ok d969_l1_ok
private def d969 : DesubTree := BP 0 d969_l0
private theorem d969_ok : checkDesubTree certSigmaS1Tbl h968_st A0 d969 = true := checkDesubTree_branchP_of rfl d969_l0_ok
private def h968 : HereWit := HD d969
private theorem h968_ok : checkHereWit certSigmaS1Tbl st_2067 3 [T,T,F,F,T,F,T,T,F,F,T] h968 = true := checkHereWit_deadDesub_of (st' := h968_st) rfl d969_ok
private def t987 : ShortTree := (SL (DF 2))
private theorem t987_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,T,T,F,F,T,F,T,T,F,F,T] t987 = true := rfl
private def t988 : ShortTree := PF
private theorem t988_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,T,T,F,F,T,F,T,T,F,F,T] t988 = true := rfl
private def t967 : ShortTree := SN (some h968) t987 t988
private theorem t967_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,T,F,F,T,F,T,T,F,F,T] t967 = true := checkShortTree_node_of h968_ok t987_ok t988_ok
private def t925 : ShortTree := SN (some h926) t945 t967
private theorem t925_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,F,F,T,F,T,T,F,F,T] t925 = true := checkShortTree_node_of h926_ok t945_ok t967_ok
private def t922 : ShortTree := SN (some h923) t924 t925
private theorem t922_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,F,T,F,T,T,F,F,T] t922 = true := checkShortTree_node_of h923_ok t924_ok t925_ok
private def t989 : ShortTree := PF
private theorem t989_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,F,T,F,T,T,F,F,T] t989 = true := rfl
private def t902 : ShortTree := SN (some h903) t922 t989
private theorem t902_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,T,F,T,T,F,F,T] t902 = true := checkShortTree_node_of h903_ok t922_ok t989_ok
private def t990 : ShortTree := PF
private theorem t990_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,T,F,T,T,F,F,T] t990 = true := rfl
private def t882 : ShortTree := SN (some h883) t902 t990
private theorem t882_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,F,T,T,F,F,T] t882 = true := checkShortTree_node_of h883_ok t902_ok t990_ok
private def t879 : ShortTree := SN (some h880) t881 t882
private theorem t879_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,T,T,F,F,T] t879 = true := checkShortTree_node_of h880_ok t881_ok t882_ok
private def t991 : ShortTree := PF
private theorem t991_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,T,T,F,F,T] t991 = true := rfl
private def t859 : ShortTree := SN (some h860) t879 t991
private theorem t859_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,T,F,F,T] t859 = true := checkShortTree_node_of h860_ok t879_ok t991_ok
private def t744 : ShortTree := SN (some h745) t764 t859
private theorem t744_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,F,F,T] t744 = true := checkShortTree_node_of h745_ok t764_ok t859_ok
private def t741 : ShortTree := SN (some h742) t743 t744
private theorem t741_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,F,T] t741 = true := checkShortTree_node_of h742_ok t743_ok t744_ok
private def h993_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,T,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,T,T]] [] [F])] 7)
private def d994_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d994_tl_ok : checkDesubChildren certSigmaS1Tbl h993_st A0 0 F 7 d994_tl = true := rfl
private def d995 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d995_ok : checkDesubTree certSigmaS1Tbl h993_st (A0.setP 0 6) d995 = true := rfl
private def d994_l6 : List DesubTree := d995 :: d994_tl
private theorem d994_l6_ok : checkDesubChildren certSigmaS1Tbl h993_st A0 0 F 6 d994_l6 = true := checkDesubChildren_cons_of d995_ok d994_tl_ok
private def d996 : DesubTree := (DR 0)
private theorem d996_ok : checkDesubTree certSigmaS1Tbl h993_st (A0.setP 0 5) d996 = true := rfl
private def d994_l5 : List DesubTree := d996 :: d994_l6
private theorem d994_l5_ok : checkDesubChildren certSigmaS1Tbl h993_st A0 0 F 5 d994_l5 = true := checkDesubChildren_cons_of d996_ok d994_l6_ok
private def d997 : DesubTree := (DR 0)
private theorem d997_ok : checkDesubTree certSigmaS1Tbl h993_st (A0.setP 0 4) d997 = true := rfl
private def d994_l4 : List DesubTree := d997 :: d994_l5
private theorem d994_l4_ok : checkDesubChildren certSigmaS1Tbl h993_st A0 0 F 4 d994_l4 = true := checkDesubChildren_cons_of d997_ok d994_l5_ok
private def d998 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d998_ok : checkDesubTree certSigmaS1Tbl h993_st (A0.setP 0 3) d998 = true := rfl
private def d994_l3 : List DesubTree := d998 :: d994_l4
private theorem d994_l3_ok : checkDesubChildren certSigmaS1Tbl h993_st A0 0 F 3 d994_l3 = true := checkDesubChildren_cons_of d998_ok d994_l4_ok
private def d999 : DesubTree := (DR 0)
private theorem d999_ok : checkDesubTree certSigmaS1Tbl h993_st (A0.setP 0 2) d999 = true := rfl
private def d994_l2 : List DesubTree := d999 :: d994_l3
private theorem d994_l2_ok : checkDesubChildren certSigmaS1Tbl h993_st A0 0 F 2 d994_l2 = true := checkDesubChildren_cons_of d999_ok d994_l3_ok
private def d1000_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d1000_tl_ok : checkDesubChildren certSigmaS1Tbl h993_st (A0.setP 0 1) 1 T 6 d1000_tl = true := rfl
private def d1001 : DesubTree := (DG 0 0)
private theorem d1001_ok : checkDesubTree certSigmaS1Tbl h993_st ((A0.setP 0 1).setS 1 5) d1001 = true := rfl
private def d1000_l5 : List DesubTree := d1001 :: d1000_tl
private theorem d1000_l5_ok : checkDesubChildren certSigmaS1Tbl h993_st (A0.setP 0 1) 1 T 5 d1000_l5 = true := checkDesubChildren_cons_of d1001_ok d1000_tl_ok
private def d1002 : DesubTree := (DG 0 0)
private theorem d1002_ok : checkDesubTree certSigmaS1Tbl h993_st ((A0.setP 0 1).setS 1 4) d1002 = true := rfl
private def d1000_l4 : List DesubTree := d1002 :: d1000_l5
private theorem d1000_l4_ok : checkDesubChildren certSigmaS1Tbl h993_st (A0.setP 0 1) 1 T 4 d1000_l4 = true := checkDesubChildren_cons_of d1002_ok d1000_l5_ok
private def d1003 : DesubTree := (DG 0 0)
private theorem d1003_ok : checkDesubTree certSigmaS1Tbl h993_st ((A0.setP 0 1).setS 1 3) d1003 = true := rfl
private def d1000_l3 : List DesubTree := d1003 :: d1000_l4
private theorem d1000_l3_ok : checkDesubChildren certSigmaS1Tbl h993_st (A0.setP 0 1) 1 T 3 d1000_l3 = true := checkDesubChildren_cons_of d1003_ok d1000_l4_ok
private def d1004 : DesubTree := (DG 0 0)
private theorem d1004_ok : checkDesubTree certSigmaS1Tbl h993_st ((A0.setP 0 1).setS 1 2) d1004 = true := rfl
private def d1000_l2 : List DesubTree := d1004 :: d1000_l3
private theorem d1000_l2_ok : checkDesubChildren certSigmaS1Tbl h993_st (A0.setP 0 1) 1 T 2 d1000_l2 = true := checkDesubChildren_cons_of d1004_ok d1000_l3_ok
private def d1005 : DesubTree := (DG 0 0)
private theorem d1005_ok : checkDesubTree certSigmaS1Tbl h993_st ((A0.setP 0 1).setS 1 1) d1005 = true := rfl
private def d1000_l1 : List DesubTree := d1005 :: d1000_l2
private theorem d1000_l1_ok : checkDesubChildren certSigmaS1Tbl h993_st (A0.setP 0 1) 1 T 1 d1000_l1 = true := checkDesubChildren_cons_of d1005_ok d1000_l2_ok
private def d1006 : DesubTree := (DG 0 0)
private theorem d1006_ok : checkDesubTree certSigmaS1Tbl h993_st ((A0.setP 0 1).setS 1 0) d1006 = true := rfl
private def d1000_l0 : List DesubTree := d1006 :: d1000_l1
private theorem d1000_l0_ok : checkDesubChildren certSigmaS1Tbl h993_st (A0.setP 0 1) 1 T 0 d1000_l0 = true := checkDesubChildren_cons_of d1006_ok d1000_l1_ok
private def d1000 : DesubTree := BS 1 d1000_l0
private theorem d1000_ok : checkDesubTree certSigmaS1Tbl h993_st (A0.setP 0 1) d1000 = true := checkDesubTree_branchS_of rfl d1000_l0_ok
private def d994_l1 : List DesubTree := d1000 :: d994_l2
private theorem d994_l1_ok : checkDesubChildren certSigmaS1Tbl h993_st A0 0 F 1 d994_l1 = true := checkDesubChildren_cons_of d1000_ok d994_l2_ok
private def d1007_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d1007_tl_ok : checkDesubChildren certSigmaS1Tbl h993_st (A0.setP 0 0) 1 T 4 d1007_tl = true := rfl
private def d1008 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d1008_ok : checkDesubTree certSigmaS1Tbl h993_st ((A0.setP 0 0).setS 1 3) d1008 = true := rfl
private def d1007_l3 : List DesubTree := d1008 :: d1007_tl
private theorem d1007_l3_ok : checkDesubChildren certSigmaS1Tbl h993_st (A0.setP 0 0) 1 T 3 d1007_l3 = true := checkDesubChildren_cons_of d1008_ok d1007_tl_ok
private def d1009 : DesubTree := (DG 0 0)
private theorem d1009_ok : checkDesubTree certSigmaS1Tbl h993_st ((A0.setP 0 0).setS 1 2) d1009 = true := rfl
private def d1007_l2 : List DesubTree := d1009 :: d1007_l3
private theorem d1007_l2_ok : checkDesubChildren certSigmaS1Tbl h993_st (A0.setP 0 0) 1 T 2 d1007_l2 = true := checkDesubChildren_cons_of d1009_ok d1007_l3_ok
private def d1010 : DesubTree := (DG 0 0)
private theorem d1010_ok : checkDesubTree certSigmaS1Tbl h993_st ((A0.setP 0 0).setS 1 1) d1010 = true := rfl
private def d1007_l1 : List DesubTree := d1010 :: d1007_l2
private theorem d1007_l1_ok : checkDesubChildren certSigmaS1Tbl h993_st (A0.setP 0 0) 1 T 1 d1007_l1 = true := checkDesubChildren_cons_of d1010_ok d1007_l2_ok
private def d1011 : DesubTree := (DG 0 0)
private theorem d1011_ok : checkDesubTree certSigmaS1Tbl h993_st ((A0.setP 0 0).setS 1 0) d1011 = true := rfl
private def d1007_l0 : List DesubTree := d1011 :: d1007_l1
private theorem d1007_l0_ok : checkDesubChildren certSigmaS1Tbl h993_st (A0.setP 0 0) 1 T 0 d1007_l0 = true := checkDesubChildren_cons_of d1011_ok d1007_l1_ok
private def d1007 : DesubTree := BS 1 d1007_l0
private theorem d1007_ok : checkDesubTree certSigmaS1Tbl h993_st (A0.setP 0 0) d1007 = true := checkDesubTree_branchS_of rfl d1007_l0_ok
private def d994_l0 : List DesubTree := d1007 :: d994_l1
private theorem d994_l0_ok : checkDesubChildren certSigmaS1Tbl h993_st A0 0 F 0 d994_l0 = true := checkDesubChildren_cons_of d1007_ok d994_l1_ok
private def d994 : DesubTree := BP 0 d994_l0
private theorem d994_ok : checkDesubTree certSigmaS1Tbl h993_st A0 d994 = true := checkDesubTree_branchP_of rfl d994_l0_ok
private def h993 : HereWit := HD d994
private theorem h993_ok : checkHereWit certSigmaS1Tbl st_2067 3 [T,F,T] h993 = true := checkHereWit_deadDesub_of (st' := h993_st) rfl d994_ok
private def h1013_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,F,T,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,T,T]] [] [F])] 7)
private def d1014_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d1014_tl_ok : checkDesubChildren certSigmaS1Tbl h1013_st A0 0 F 7 d1014_tl = true := rfl
private def d1015 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d1015_ok : checkDesubTree certSigmaS1Tbl h1013_st (A0.setP 0 6) d1015 = true := rfl
private def d1014_l6 : List DesubTree := d1015 :: d1014_tl
private theorem d1014_l6_ok : checkDesubChildren certSigmaS1Tbl h1013_st A0 0 F 6 d1014_l6 = true := checkDesubChildren_cons_of d1015_ok d1014_tl_ok
private def d1016 : DesubTree := (DR 0)
private theorem d1016_ok : checkDesubTree certSigmaS1Tbl h1013_st (A0.setP 0 5) d1016 = true := rfl
private def d1014_l5 : List DesubTree := d1016 :: d1014_l6
private theorem d1014_l5_ok : checkDesubChildren certSigmaS1Tbl h1013_st A0 0 F 5 d1014_l5 = true := checkDesubChildren_cons_of d1016_ok d1014_l6_ok
private def d1017 : DesubTree := (DR 0)
private theorem d1017_ok : checkDesubTree certSigmaS1Tbl h1013_st (A0.setP 0 4) d1017 = true := rfl
private def d1014_l4 : List DesubTree := d1017 :: d1014_l5
private theorem d1014_l4_ok : checkDesubChildren certSigmaS1Tbl h1013_st A0 0 F 4 d1014_l4 = true := checkDesubChildren_cons_of d1017_ok d1014_l5_ok
private def d1018 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d1018_ok : checkDesubTree certSigmaS1Tbl h1013_st (A0.setP 0 3) d1018 = true := rfl
private def d1014_l3 : List DesubTree := d1018 :: d1014_l4
private theorem d1014_l3_ok : checkDesubChildren certSigmaS1Tbl h1013_st A0 0 F 3 d1014_l3 = true := checkDesubChildren_cons_of d1018_ok d1014_l4_ok
private def d1019 : DesubTree := (DR 0)
private theorem d1019_ok : checkDesubTree certSigmaS1Tbl h1013_st (A0.setP 0 2) d1019 = true := rfl
private def d1014_l2 : List DesubTree := d1019 :: d1014_l3
private theorem d1014_l2_ok : checkDesubChildren certSigmaS1Tbl h1013_st A0 0 F 2 d1014_l2 = true := checkDesubChildren_cons_of d1019_ok d1014_l3_ok
private def d1020_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d1020_tl_ok : checkDesubChildren certSigmaS1Tbl h1013_st (A0.setP 0 1) 1 T 6 d1020_tl = true := rfl
private def d1021 : DesubTree := (DG 0 0)
private theorem d1021_ok : checkDesubTree certSigmaS1Tbl h1013_st ((A0.setP 0 1).setS 1 5) d1021 = true := rfl
private def d1020_l5 : List DesubTree := d1021 :: d1020_tl
private theorem d1020_l5_ok : checkDesubChildren certSigmaS1Tbl h1013_st (A0.setP 0 1) 1 T 5 d1020_l5 = true := checkDesubChildren_cons_of d1021_ok d1020_tl_ok
private def d1022 : DesubTree := (DG 0 0)
private theorem d1022_ok : checkDesubTree certSigmaS1Tbl h1013_st ((A0.setP 0 1).setS 1 4) d1022 = true := rfl
private def d1020_l4 : List DesubTree := d1022 :: d1020_l5
private theorem d1020_l4_ok : checkDesubChildren certSigmaS1Tbl h1013_st (A0.setP 0 1) 1 T 4 d1020_l4 = true := checkDesubChildren_cons_of d1022_ok d1020_l5_ok
private def d1023 : DesubTree := (DG 0 0)
private theorem d1023_ok : checkDesubTree certSigmaS1Tbl h1013_st ((A0.setP 0 1).setS 1 3) d1023 = true := rfl
private def d1020_l3 : List DesubTree := d1023 :: d1020_l4
private theorem d1020_l3_ok : checkDesubChildren certSigmaS1Tbl h1013_st (A0.setP 0 1) 1 T 3 d1020_l3 = true := checkDesubChildren_cons_of d1023_ok d1020_l4_ok
private def d1024 : DesubTree := (DG 0 0)
private theorem d1024_ok : checkDesubTree certSigmaS1Tbl h1013_st ((A0.setP 0 1).setS 1 2) d1024 = true := rfl
private def d1020_l2 : List DesubTree := d1024 :: d1020_l3
private theorem d1020_l2_ok : checkDesubChildren certSigmaS1Tbl h1013_st (A0.setP 0 1) 1 T 2 d1020_l2 = true := checkDesubChildren_cons_of d1024_ok d1020_l3_ok
private def d1025 : DesubTree := (DG 0 0)
private theorem d1025_ok : checkDesubTree certSigmaS1Tbl h1013_st ((A0.setP 0 1).setS 1 1) d1025 = true := rfl
private def d1020_l1 : List DesubTree := d1025 :: d1020_l2
private theorem d1020_l1_ok : checkDesubChildren certSigmaS1Tbl h1013_st (A0.setP 0 1) 1 T 1 d1020_l1 = true := checkDesubChildren_cons_of d1025_ok d1020_l2_ok
private def d1026 : DesubTree := (DG 0 0)
private theorem d1026_ok : checkDesubTree certSigmaS1Tbl h1013_st ((A0.setP 0 1).setS 1 0) d1026 = true := rfl
private def d1020_l0 : List DesubTree := d1026 :: d1020_l1
private theorem d1020_l0_ok : checkDesubChildren certSigmaS1Tbl h1013_st (A0.setP 0 1) 1 T 0 d1020_l0 = true := checkDesubChildren_cons_of d1026_ok d1020_l1_ok
private def d1020 : DesubTree := BS 1 d1020_l0
private theorem d1020_ok : checkDesubTree certSigmaS1Tbl h1013_st (A0.setP 0 1) d1020 = true := checkDesubTree_branchS_of rfl d1020_l0_ok
private def d1014_l1 : List DesubTree := d1020 :: d1014_l2
private theorem d1014_l1_ok : checkDesubChildren certSigmaS1Tbl h1013_st A0 0 F 1 d1014_l1 = true := checkDesubChildren_cons_of d1020_ok d1014_l2_ok
private def d1027_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d1027_tl_ok : checkDesubChildren certSigmaS1Tbl h1013_st (A0.setP 0 0) 1 T 4 d1027_tl = true := rfl
private def d1028 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d1028_ok : checkDesubTree certSigmaS1Tbl h1013_st ((A0.setP 0 0).setS 1 3) d1028 = true := rfl
private def d1027_l3 : List DesubTree := d1028 :: d1027_tl
private theorem d1027_l3_ok : checkDesubChildren certSigmaS1Tbl h1013_st (A0.setP 0 0) 1 T 3 d1027_l3 = true := checkDesubChildren_cons_of d1028_ok d1027_tl_ok
private def d1029 : DesubTree := (DG 0 0)
private theorem d1029_ok : checkDesubTree certSigmaS1Tbl h1013_st ((A0.setP 0 0).setS 1 2) d1029 = true := rfl
private def d1027_l2 : List DesubTree := d1029 :: d1027_l3
private theorem d1027_l2_ok : checkDesubChildren certSigmaS1Tbl h1013_st (A0.setP 0 0) 1 T 2 d1027_l2 = true := checkDesubChildren_cons_of d1029_ok d1027_l3_ok
private def d1030 : DesubTree := (DG 0 0)
private theorem d1030_ok : checkDesubTree certSigmaS1Tbl h1013_st ((A0.setP 0 0).setS 1 1) d1030 = true := rfl
private def d1027_l1 : List DesubTree := d1030 :: d1027_l2
private theorem d1027_l1_ok : checkDesubChildren certSigmaS1Tbl h1013_st (A0.setP 0 0) 1 T 1 d1027_l1 = true := checkDesubChildren_cons_of d1030_ok d1027_l2_ok
private def d1031 : DesubTree := (DG 0 0)
private theorem d1031_ok : checkDesubTree certSigmaS1Tbl h1013_st ((A0.setP 0 0).setS 1 0) d1031 = true := rfl
private def d1027_l0 : List DesubTree := d1031 :: d1027_l1
private theorem d1027_l0_ok : checkDesubChildren certSigmaS1Tbl h1013_st (A0.setP 0 0) 1 T 0 d1027_l0 = true := checkDesubChildren_cons_of d1031_ok d1027_l1_ok
private def d1027 : DesubTree := BS 1 d1027_l0
private theorem d1027_ok : checkDesubTree certSigmaS1Tbl h1013_st (A0.setP 0 0) d1027 = true := checkDesubTree_branchS_of rfl d1027_l0_ok
private def d1014_l0 : List DesubTree := d1027 :: d1014_l1
private theorem d1014_l0_ok : checkDesubChildren certSigmaS1Tbl h1013_st A0 0 F 0 d1014_l0 = true := checkDesubChildren_cons_of d1027_ok d1014_l1_ok
private def d1014 : DesubTree := BP 0 d1014_l0
private theorem d1014_ok : checkDesubTree certSigmaS1Tbl h1013_st A0 d1014 = true := checkDesubTree_branchP_of rfl d1014_l0_ok
private def h1013 : HereWit := HD d1014
private theorem h1013_ok : checkHereWit certSigmaS1Tbl st_2067 3 [F,T,F,T] h1013 = true := checkHereWit_deadDesub_of (st' := h1013_st) rfl d1014_ok
private def h1033 : HereWit := (DF 2)
private theorem h1033_ok : checkHereWit certSigmaS1Tbl st_2067 3 [F,F,T,F,T] h1033 = true := rfl
private def t1034 : ShortTree := PF
private theorem t1034_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,F,F,T,F,T] t1034 = true := rfl
private def h1036_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,F,T,F,T,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T,T]] [] [F])] 7)
private def d1037_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d1037_tl_ok : checkDesubChildren certSigmaS1Tbl h1036_st A0 0 F 7 d1037_tl = true := rfl
private def d1038 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d1038_ok : checkDesubTree certSigmaS1Tbl h1036_st (A0.setP 0 6) d1038 = true := rfl
private def d1037_l6 : List DesubTree := d1038 :: d1037_tl
private theorem d1037_l6_ok : checkDesubChildren certSigmaS1Tbl h1036_st A0 0 F 6 d1037_l6 = true := checkDesubChildren_cons_of d1038_ok d1037_tl_ok
private def d1039 : DesubTree := (DR 0)
private theorem d1039_ok : checkDesubTree certSigmaS1Tbl h1036_st (A0.setP 0 5) d1039 = true := rfl
private def d1037_l5 : List DesubTree := d1039 :: d1037_l6
private theorem d1037_l5_ok : checkDesubChildren certSigmaS1Tbl h1036_st A0 0 F 5 d1037_l5 = true := checkDesubChildren_cons_of d1039_ok d1037_l6_ok
private def d1040 : DesubTree := (DR 0)
private theorem d1040_ok : checkDesubTree certSigmaS1Tbl h1036_st (A0.setP 0 4) d1040 = true := rfl
private def d1037_l4 : List DesubTree := d1040 :: d1037_l5
private theorem d1037_l4_ok : checkDesubChildren certSigmaS1Tbl h1036_st A0 0 F 4 d1037_l4 = true := checkDesubChildren_cons_of d1040_ok d1037_l5_ok
private def d1041 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d1041_ok : checkDesubTree certSigmaS1Tbl h1036_st (A0.setP 0 3) d1041 = true := rfl
private def d1037_l3 : List DesubTree := d1041 :: d1037_l4
private theorem d1037_l3_ok : checkDesubChildren certSigmaS1Tbl h1036_st A0 0 F 3 d1037_l3 = true := checkDesubChildren_cons_of d1041_ok d1037_l4_ok
private def d1042 : DesubTree := (DR 0)
private theorem d1042_ok : checkDesubTree certSigmaS1Tbl h1036_st (A0.setP 0 2) d1042 = true := rfl
private def d1037_l2 : List DesubTree := d1042 :: d1037_l3
private theorem d1037_l2_ok : checkDesubChildren certSigmaS1Tbl h1036_st A0 0 F 2 d1037_l2 = true := checkDesubChildren_cons_of d1042_ok d1037_l3_ok
private def d1043_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d1043_tl_ok : checkDesubChildren certSigmaS1Tbl h1036_st (A0.setP 0 1) 1 T 6 d1043_tl = true := rfl
private def d1044 : DesubTree := (DG 0 0)
private theorem d1044_ok : checkDesubTree certSigmaS1Tbl h1036_st ((A0.setP 0 1).setS 1 5) d1044 = true := rfl
private def d1043_l5 : List DesubTree := d1044 :: d1043_tl
private theorem d1043_l5_ok : checkDesubChildren certSigmaS1Tbl h1036_st (A0.setP 0 1) 1 T 5 d1043_l5 = true := checkDesubChildren_cons_of d1044_ok d1043_tl_ok
private def d1045 : DesubTree := (DG 0 0)
private theorem d1045_ok : checkDesubTree certSigmaS1Tbl h1036_st ((A0.setP 0 1).setS 1 4) d1045 = true := rfl
private def d1043_l4 : List DesubTree := d1045 :: d1043_l5
private theorem d1043_l4_ok : checkDesubChildren certSigmaS1Tbl h1036_st (A0.setP 0 1) 1 T 4 d1043_l4 = true := checkDesubChildren_cons_of d1045_ok d1043_l5_ok
private def d1046 : DesubTree := (DG 0 0)
private theorem d1046_ok : checkDesubTree certSigmaS1Tbl h1036_st ((A0.setP 0 1).setS 1 3) d1046 = true := rfl
private def d1043_l3 : List DesubTree := d1046 :: d1043_l4
private theorem d1043_l3_ok : checkDesubChildren certSigmaS1Tbl h1036_st (A0.setP 0 1) 1 T 3 d1043_l3 = true := checkDesubChildren_cons_of d1046_ok d1043_l4_ok
private def d1047 : DesubTree := (DG 0 0)
private theorem d1047_ok : checkDesubTree certSigmaS1Tbl h1036_st ((A0.setP 0 1).setS 1 2) d1047 = true := rfl
private def d1043_l2 : List DesubTree := d1047 :: d1043_l3
private theorem d1043_l2_ok : checkDesubChildren certSigmaS1Tbl h1036_st (A0.setP 0 1) 1 T 2 d1043_l2 = true := checkDesubChildren_cons_of d1047_ok d1043_l3_ok
private def d1048 : DesubTree := (DG 0 0)
private theorem d1048_ok : checkDesubTree certSigmaS1Tbl h1036_st ((A0.setP 0 1).setS 1 1) d1048 = true := rfl
private def d1043_l1 : List DesubTree := d1048 :: d1043_l2
private theorem d1043_l1_ok : checkDesubChildren certSigmaS1Tbl h1036_st (A0.setP 0 1) 1 T 1 d1043_l1 = true := checkDesubChildren_cons_of d1048_ok d1043_l2_ok
private def d1049 : DesubTree := (DG 0 0)
private theorem d1049_ok : checkDesubTree certSigmaS1Tbl h1036_st ((A0.setP 0 1).setS 1 0) d1049 = true := rfl
private def d1043_l0 : List DesubTree := d1049 :: d1043_l1
private theorem d1043_l0_ok : checkDesubChildren certSigmaS1Tbl h1036_st (A0.setP 0 1) 1 T 0 d1043_l0 = true := checkDesubChildren_cons_of d1049_ok d1043_l1_ok
private def d1043 : DesubTree := BS 1 d1043_l0
private theorem d1043_ok : checkDesubTree certSigmaS1Tbl h1036_st (A0.setP 0 1) d1043 = true := checkDesubTree_branchS_of rfl d1043_l0_ok
private def d1037_l1 : List DesubTree := d1043 :: d1037_l2
private theorem d1037_l1_ok : checkDesubChildren certSigmaS1Tbl h1036_st A0 0 F 1 d1037_l1 = true := checkDesubChildren_cons_of d1043_ok d1037_l2_ok
private def d1050_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d1050_tl_ok : checkDesubChildren certSigmaS1Tbl h1036_st (A0.setP 0 0) 1 T 4 d1050_tl = true := rfl
private def d1051 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d1051_ok : checkDesubTree certSigmaS1Tbl h1036_st ((A0.setP 0 0).setS 1 3) d1051 = true := rfl
private def d1050_l3 : List DesubTree := d1051 :: d1050_tl
private theorem d1050_l3_ok : checkDesubChildren certSigmaS1Tbl h1036_st (A0.setP 0 0) 1 T 3 d1050_l3 = true := checkDesubChildren_cons_of d1051_ok d1050_tl_ok
private def d1052 : DesubTree := (DG 0 0)
private theorem d1052_ok : checkDesubTree certSigmaS1Tbl h1036_st ((A0.setP 0 0).setS 1 2) d1052 = true := rfl
private def d1050_l2 : List DesubTree := d1052 :: d1050_l3
private theorem d1050_l2_ok : checkDesubChildren certSigmaS1Tbl h1036_st (A0.setP 0 0) 1 T 2 d1050_l2 = true := checkDesubChildren_cons_of d1052_ok d1050_l3_ok
private def d1053 : DesubTree := (DG 0 0)
private theorem d1053_ok : checkDesubTree certSigmaS1Tbl h1036_st ((A0.setP 0 0).setS 1 1) d1053 = true := rfl
private def d1050_l1 : List DesubTree := d1053 :: d1050_l2
private theorem d1050_l1_ok : checkDesubChildren certSigmaS1Tbl h1036_st (A0.setP 0 0) 1 T 1 d1050_l1 = true := checkDesubChildren_cons_of d1053_ok d1050_l2_ok
private def d1054 : DesubTree := (DG 0 0)
private theorem d1054_ok : checkDesubTree certSigmaS1Tbl h1036_st ((A0.setP 0 0).setS 1 0) d1054 = true := rfl
private def d1050_l0 : List DesubTree := d1054 :: d1050_l1
private theorem d1050_l0_ok : checkDesubChildren certSigmaS1Tbl h1036_st (A0.setP 0 0) 1 T 0 d1050_l0 = true := checkDesubChildren_cons_of d1054_ok d1050_l1_ok
private def d1050 : DesubTree := BS 1 d1050_l0
private theorem d1050_ok : checkDesubTree certSigmaS1Tbl h1036_st (A0.setP 0 0) d1050 = true := checkDesubTree_branchS_of rfl d1050_l0_ok
private def d1037_l0 : List DesubTree := d1050 :: d1037_l1
private theorem d1037_l0_ok : checkDesubChildren certSigmaS1Tbl h1036_st A0 0 F 0 d1037_l0 = true := checkDesubChildren_cons_of d1050_ok d1037_l1_ok
private def d1037 : DesubTree := BP 0 d1037_l0
private theorem d1037_ok : checkDesubTree certSigmaS1Tbl h1036_st A0 d1037 = true := checkDesubTree_branchP_of rfl d1037_l0_ok
private def h1036 : HereWit := HD d1037
private theorem h1036_ok : checkHereWit certSigmaS1Tbl st_2067 3 [T,F,F,T,F,T] h1036 = true := checkHereWit_deadDesub_of (st' := h1036_st) rfl d1037_ok
private def h1056_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,F,F,T,F,T,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,F,T,F,T,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,F,T,F,T,T]] [] [F])] 7)
private def d1057_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d1057_tl_ok : checkDesubChildren certSigmaS1Tbl h1056_st A0 0 F 7 d1057_tl = true := rfl
private def d1058 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d1058_ok : checkDesubTree certSigmaS1Tbl h1056_st (A0.setP 0 6) d1058 = true := rfl
private def d1057_l6 : List DesubTree := d1058 :: d1057_tl
private theorem d1057_l6_ok : checkDesubChildren certSigmaS1Tbl h1056_st A0 0 F 6 d1057_l6 = true := checkDesubChildren_cons_of d1058_ok d1057_tl_ok
private def d1059 : DesubTree := (DR 0)
private theorem d1059_ok : checkDesubTree certSigmaS1Tbl h1056_st (A0.setP 0 5) d1059 = true := rfl
private def d1057_l5 : List DesubTree := d1059 :: d1057_l6
private theorem d1057_l5_ok : checkDesubChildren certSigmaS1Tbl h1056_st A0 0 F 5 d1057_l5 = true := checkDesubChildren_cons_of d1059_ok d1057_l6_ok
private def d1060 : DesubTree := (DR 0)
private theorem d1060_ok : checkDesubTree certSigmaS1Tbl h1056_st (A0.setP 0 4) d1060 = true := rfl
private def d1057_l4 : List DesubTree := d1060 :: d1057_l5
private theorem d1057_l4_ok : checkDesubChildren certSigmaS1Tbl h1056_st A0 0 F 4 d1057_l4 = true := checkDesubChildren_cons_of d1060_ok d1057_l5_ok
private def d1061 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d1061_ok : checkDesubTree certSigmaS1Tbl h1056_st (A0.setP 0 3) d1061 = true := rfl
private def d1057_l3 : List DesubTree := d1061 :: d1057_l4
private theorem d1057_l3_ok : checkDesubChildren certSigmaS1Tbl h1056_st A0 0 F 3 d1057_l3 = true := checkDesubChildren_cons_of d1061_ok d1057_l4_ok
private def d1062 : DesubTree := (DR 0)
private theorem d1062_ok : checkDesubTree certSigmaS1Tbl h1056_st (A0.setP 0 2) d1062 = true := rfl
private def d1057_l2 : List DesubTree := d1062 :: d1057_l3
private theorem d1057_l2_ok : checkDesubChildren certSigmaS1Tbl h1056_st A0 0 F 2 d1057_l2 = true := checkDesubChildren_cons_of d1062_ok d1057_l3_ok
private def d1063_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d1063_tl_ok : checkDesubChildren certSigmaS1Tbl h1056_st (A0.setP 0 1) 1 T 6 d1063_tl = true := rfl
private def d1064 : DesubTree := (DG 0 0)
private theorem d1064_ok : checkDesubTree certSigmaS1Tbl h1056_st ((A0.setP 0 1).setS 1 5) d1064 = true := rfl
private def d1063_l5 : List DesubTree := d1064 :: d1063_tl
private theorem d1063_l5_ok : checkDesubChildren certSigmaS1Tbl h1056_st (A0.setP 0 1) 1 T 5 d1063_l5 = true := checkDesubChildren_cons_of d1064_ok d1063_tl_ok
private def d1065 : DesubTree := (DG 0 0)
private theorem d1065_ok : checkDesubTree certSigmaS1Tbl h1056_st ((A0.setP 0 1).setS 1 4) d1065 = true := rfl
private def d1063_l4 : List DesubTree := d1065 :: d1063_l5
private theorem d1063_l4_ok : checkDesubChildren certSigmaS1Tbl h1056_st (A0.setP 0 1) 1 T 4 d1063_l4 = true := checkDesubChildren_cons_of d1065_ok d1063_l5_ok
private def d1066 : DesubTree := (DG 0 0)
private theorem d1066_ok : checkDesubTree certSigmaS1Tbl h1056_st ((A0.setP 0 1).setS 1 3) d1066 = true := rfl
private def d1063_l3 : List DesubTree := d1066 :: d1063_l4
private theorem d1063_l3_ok : checkDesubChildren certSigmaS1Tbl h1056_st (A0.setP 0 1) 1 T 3 d1063_l3 = true := checkDesubChildren_cons_of d1066_ok d1063_l4_ok
private def d1067 : DesubTree := (DG 0 0)
private theorem d1067_ok : checkDesubTree certSigmaS1Tbl h1056_st ((A0.setP 0 1).setS 1 2) d1067 = true := rfl
private def d1063_l2 : List DesubTree := d1067 :: d1063_l3
private theorem d1063_l2_ok : checkDesubChildren certSigmaS1Tbl h1056_st (A0.setP 0 1) 1 T 2 d1063_l2 = true := checkDesubChildren_cons_of d1067_ok d1063_l3_ok
private def d1068 : DesubTree := (DG 0 0)
private theorem d1068_ok : checkDesubTree certSigmaS1Tbl h1056_st ((A0.setP 0 1).setS 1 1) d1068 = true := rfl
private def d1063_l1 : List DesubTree := d1068 :: d1063_l2
private theorem d1063_l1_ok : checkDesubChildren certSigmaS1Tbl h1056_st (A0.setP 0 1) 1 T 1 d1063_l1 = true := checkDesubChildren_cons_of d1068_ok d1063_l2_ok
private def d1069 : DesubTree := (DG 0 0)
private theorem d1069_ok : checkDesubTree certSigmaS1Tbl h1056_st ((A0.setP 0 1).setS 1 0) d1069 = true := rfl
private def d1063_l0 : List DesubTree := d1069 :: d1063_l1
private theorem d1063_l0_ok : checkDesubChildren certSigmaS1Tbl h1056_st (A0.setP 0 1) 1 T 0 d1063_l0 = true := checkDesubChildren_cons_of d1069_ok d1063_l1_ok
private def d1063 : DesubTree := BS 1 d1063_l0
private theorem d1063_ok : checkDesubTree certSigmaS1Tbl h1056_st (A0.setP 0 1) d1063 = true := checkDesubTree_branchS_of rfl d1063_l0_ok
private def d1057_l1 : List DesubTree := d1063 :: d1057_l2
private theorem d1057_l1_ok : checkDesubChildren certSigmaS1Tbl h1056_st A0 0 F 1 d1057_l1 = true := checkDesubChildren_cons_of d1063_ok d1057_l2_ok
private def d1070_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d1070_tl_ok : checkDesubChildren certSigmaS1Tbl h1056_st (A0.setP 0 0) 1 T 4 d1070_tl = true := rfl
private def d1071 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d1071_ok : checkDesubTree certSigmaS1Tbl h1056_st ((A0.setP 0 0).setS 1 3) d1071 = true := rfl
private def d1070_l3 : List DesubTree := d1071 :: d1070_tl
private theorem d1070_l3_ok : checkDesubChildren certSigmaS1Tbl h1056_st (A0.setP 0 0) 1 T 3 d1070_l3 = true := checkDesubChildren_cons_of d1071_ok d1070_tl_ok
private def d1072 : DesubTree := (DG 0 0)
private theorem d1072_ok : checkDesubTree certSigmaS1Tbl h1056_st ((A0.setP 0 0).setS 1 2) d1072 = true := rfl
private def d1070_l2 : List DesubTree := d1072 :: d1070_l3
private theorem d1070_l2_ok : checkDesubChildren certSigmaS1Tbl h1056_st (A0.setP 0 0) 1 T 2 d1070_l2 = true := checkDesubChildren_cons_of d1072_ok d1070_l3_ok
private def d1073 : DesubTree := (DG 0 0)
private theorem d1073_ok : checkDesubTree certSigmaS1Tbl h1056_st ((A0.setP 0 0).setS 1 1) d1073 = true := rfl
private def d1070_l1 : List DesubTree := d1073 :: d1070_l2
private theorem d1070_l1_ok : checkDesubChildren certSigmaS1Tbl h1056_st (A0.setP 0 0) 1 T 1 d1070_l1 = true := checkDesubChildren_cons_of d1073_ok d1070_l2_ok
private def d1074 : DesubTree := (DG 0 0)
private theorem d1074_ok : checkDesubTree certSigmaS1Tbl h1056_st ((A0.setP 0 0).setS 1 0) d1074 = true := rfl
private def d1070_l0 : List DesubTree := d1074 :: d1070_l1
private theorem d1070_l0_ok : checkDesubChildren certSigmaS1Tbl h1056_st (A0.setP 0 0) 1 T 0 d1070_l0 = true := checkDesubChildren_cons_of d1074_ok d1070_l1_ok
private def d1070 : DesubTree := BS 1 d1070_l0
private theorem d1070_ok : checkDesubTree certSigmaS1Tbl h1056_st (A0.setP 0 0) d1070 = true := checkDesubTree_branchS_of rfl d1070_l0_ok
private def d1057_l0 : List DesubTree := d1070 :: d1057_l1
private theorem d1057_l0_ok : checkDesubChildren certSigmaS1Tbl h1056_st A0 0 F 0 d1057_l0 = true := checkDesubChildren_cons_of d1070_ok d1057_l1_ok
private def d1057 : DesubTree := BP 0 d1057_l0
private theorem d1057_ok : checkDesubTree certSigmaS1Tbl h1056_st A0 d1057 = true := checkDesubTree_branchP_of rfl d1057_l0_ok
private def h1056 : HereWit := HD d1057
private theorem h1056_ok : checkHereWit certSigmaS1Tbl st_2067 3 [F,T,F,F,T,F,T] h1056 = true := checkHereWit_deadDesub_of (st' := h1056_st) rfl d1057_ok
private def h1076 : HereWit := (DF 2)
private theorem h1076_ok : checkHereWit certSigmaS1Tbl st_2067 3 [F,F,T,F,F,T,F,T] h1076 = true := rfl
private def t1077 : ShortTree := PF
private theorem t1077_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,F,F,T,F,F,T,F,T] t1077 = true := rfl
private def h1079 : HereWit := (DF 2)
private theorem h1079_ok : checkHereWit certSigmaS1Tbl st_2067 3 [T,F,F,T,F,F,T,F,T] h1079 = true := rfl
private def t1080 : ShortTree := PF
private theorem t1080_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,T,F,F,T,F,F,T,F,T] t1080 = true := rfl
private def h1082_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,F,F,T,F,T,T]] [] [F])] 7)
private def d1083_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d1083_tl_ok : checkDesubChildren certSigmaS1Tbl h1082_st A0 0 F 7 d1083_tl = true := rfl
private def d1084 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d1084_ok : checkDesubTree certSigmaS1Tbl h1082_st (A0.setP 0 6) d1084 = true := rfl
private def d1083_l6 : List DesubTree := d1084 :: d1083_tl
private theorem d1083_l6_ok : checkDesubChildren certSigmaS1Tbl h1082_st A0 0 F 6 d1083_l6 = true := checkDesubChildren_cons_of d1084_ok d1083_tl_ok
private def d1085 : DesubTree := (DR 0)
private theorem d1085_ok : checkDesubTree certSigmaS1Tbl h1082_st (A0.setP 0 5) d1085 = true := rfl
private def d1083_l5 : List DesubTree := d1085 :: d1083_l6
private theorem d1083_l5_ok : checkDesubChildren certSigmaS1Tbl h1082_st A0 0 F 5 d1083_l5 = true := checkDesubChildren_cons_of d1085_ok d1083_l6_ok
private def d1086 : DesubTree := (DR 0)
private theorem d1086_ok : checkDesubTree certSigmaS1Tbl h1082_st (A0.setP 0 4) d1086 = true := rfl
private def d1083_l4 : List DesubTree := d1086 :: d1083_l5
private theorem d1083_l4_ok : checkDesubChildren certSigmaS1Tbl h1082_st A0 0 F 4 d1083_l4 = true := checkDesubChildren_cons_of d1086_ok d1083_l5_ok
private def d1087 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d1087_ok : checkDesubTree certSigmaS1Tbl h1082_st (A0.setP 0 3) d1087 = true := rfl
private def d1083_l3 : List DesubTree := d1087 :: d1083_l4
private theorem d1083_l3_ok : checkDesubChildren certSigmaS1Tbl h1082_st A0 0 F 3 d1083_l3 = true := checkDesubChildren_cons_of d1087_ok d1083_l4_ok
private def d1088 : DesubTree := (DR 0)
private theorem d1088_ok : checkDesubTree certSigmaS1Tbl h1082_st (A0.setP 0 2) d1088 = true := rfl
private def d1083_l2 : List DesubTree := d1088 :: d1083_l3
private theorem d1083_l2_ok : checkDesubChildren certSigmaS1Tbl h1082_st A0 0 F 2 d1083_l2 = true := checkDesubChildren_cons_of d1088_ok d1083_l3_ok
private def d1089_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d1089_tl_ok : checkDesubChildren certSigmaS1Tbl h1082_st (A0.setP 0 1) 1 T 6 d1089_tl = true := rfl
private def d1090 : DesubTree := (DG 0 0)
private theorem d1090_ok : checkDesubTree certSigmaS1Tbl h1082_st ((A0.setP 0 1).setS 1 5) d1090 = true := rfl
private def d1089_l5 : List DesubTree := d1090 :: d1089_tl
private theorem d1089_l5_ok : checkDesubChildren certSigmaS1Tbl h1082_st (A0.setP 0 1) 1 T 5 d1089_l5 = true := checkDesubChildren_cons_of d1090_ok d1089_tl_ok
private def d1091 : DesubTree := (DG 0 0)
private theorem d1091_ok : checkDesubTree certSigmaS1Tbl h1082_st ((A0.setP 0 1).setS 1 4) d1091 = true := rfl
private def d1089_l4 : List DesubTree := d1091 :: d1089_l5
private theorem d1089_l4_ok : checkDesubChildren certSigmaS1Tbl h1082_st (A0.setP 0 1) 1 T 4 d1089_l4 = true := checkDesubChildren_cons_of d1091_ok d1089_l5_ok
private def d1092 : DesubTree := (DG 0 0)
private theorem d1092_ok : checkDesubTree certSigmaS1Tbl h1082_st ((A0.setP 0 1).setS 1 3) d1092 = true := rfl
private def d1089_l3 : List DesubTree := d1092 :: d1089_l4
private theorem d1089_l3_ok : checkDesubChildren certSigmaS1Tbl h1082_st (A0.setP 0 1) 1 T 3 d1089_l3 = true := checkDesubChildren_cons_of d1092_ok d1089_l4_ok
private def d1093 : DesubTree := (DG 0 0)
private theorem d1093_ok : checkDesubTree certSigmaS1Tbl h1082_st ((A0.setP 0 1).setS 1 2) d1093 = true := rfl
private def d1089_l2 : List DesubTree := d1093 :: d1089_l3
private theorem d1089_l2_ok : checkDesubChildren certSigmaS1Tbl h1082_st (A0.setP 0 1) 1 T 2 d1089_l2 = true := checkDesubChildren_cons_of d1093_ok d1089_l3_ok
private def d1094 : DesubTree := (DG 0 0)
private theorem d1094_ok : checkDesubTree certSigmaS1Tbl h1082_st ((A0.setP 0 1).setS 1 1) d1094 = true := rfl
private def d1089_l1 : List DesubTree := d1094 :: d1089_l2
private theorem d1089_l1_ok : checkDesubChildren certSigmaS1Tbl h1082_st (A0.setP 0 1) 1 T 1 d1089_l1 = true := checkDesubChildren_cons_of d1094_ok d1089_l2_ok
private def d1095 : DesubTree := (DG 0 0)
private theorem d1095_ok : checkDesubTree certSigmaS1Tbl h1082_st ((A0.setP 0 1).setS 1 0) d1095 = true := rfl
private def d1089_l0 : List DesubTree := d1095 :: d1089_l1
private theorem d1089_l0_ok : checkDesubChildren certSigmaS1Tbl h1082_st (A0.setP 0 1) 1 T 0 d1089_l0 = true := checkDesubChildren_cons_of d1095_ok d1089_l1_ok
private def d1089 : DesubTree := BS 1 d1089_l0
private theorem d1089_ok : checkDesubTree certSigmaS1Tbl h1082_st (A0.setP 0 1) d1089 = true := checkDesubTree_branchS_of rfl d1089_l0_ok
private def d1083_l1 : List DesubTree := d1089 :: d1083_l2
private theorem d1083_l1_ok : checkDesubChildren certSigmaS1Tbl h1082_st A0 0 F 1 d1083_l1 = true := checkDesubChildren_cons_of d1089_ok d1083_l2_ok
private def d1096_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d1096_tl_ok : checkDesubChildren certSigmaS1Tbl h1082_st (A0.setP 0 0) 1 T 4 d1096_tl = true := rfl
private def d1097 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d1097_ok : checkDesubTree certSigmaS1Tbl h1082_st ((A0.setP 0 0).setS 1 3) d1097 = true := rfl
private def d1096_l3 : List DesubTree := d1097 :: d1096_tl
private theorem d1096_l3_ok : checkDesubChildren certSigmaS1Tbl h1082_st (A0.setP 0 0) 1 T 3 d1096_l3 = true := checkDesubChildren_cons_of d1097_ok d1096_tl_ok
private def d1098 : DesubTree := (DG 0 0)
private theorem d1098_ok : checkDesubTree certSigmaS1Tbl h1082_st ((A0.setP 0 0).setS 1 2) d1098 = true := rfl
private def d1096_l2 : List DesubTree := d1098 :: d1096_l3
private theorem d1096_l2_ok : checkDesubChildren certSigmaS1Tbl h1082_st (A0.setP 0 0) 1 T 2 d1096_l2 = true := checkDesubChildren_cons_of d1098_ok d1096_l3_ok
private def d1099 : DesubTree := (DG 0 0)
private theorem d1099_ok : checkDesubTree certSigmaS1Tbl h1082_st ((A0.setP 0 0).setS 1 1) d1099 = true := rfl
private def d1096_l1 : List DesubTree := d1099 :: d1096_l2
private theorem d1096_l1_ok : checkDesubChildren certSigmaS1Tbl h1082_st (A0.setP 0 0) 1 T 1 d1096_l1 = true := checkDesubChildren_cons_of d1099_ok d1096_l2_ok
private def d1100 : DesubTree := (DG 0 0)
private theorem d1100_ok : checkDesubTree certSigmaS1Tbl h1082_st ((A0.setP 0 0).setS 1 0) d1100 = true := rfl
private def d1096_l0 : List DesubTree := d1100 :: d1096_l1
private theorem d1096_l0_ok : checkDesubChildren certSigmaS1Tbl h1082_st (A0.setP 0 0) 1 T 0 d1096_l0 = true := checkDesubChildren_cons_of d1100_ok d1096_l1_ok
private def d1096 : DesubTree := BS 1 d1096_l0
private theorem d1096_ok : checkDesubTree certSigmaS1Tbl h1082_st (A0.setP 0 0) d1096 = true := checkDesubTree_branchS_of rfl d1096_l0_ok
private def d1083_l0 : List DesubTree := d1096 :: d1083_l1
private theorem d1083_l0_ok : checkDesubChildren certSigmaS1Tbl h1082_st A0 0 F 0 d1083_l0 = true := checkDesubChildren_cons_of d1096_ok d1083_l1_ok
private def d1083 : DesubTree := BP 0 d1083_l0
private theorem d1083_ok : checkDesubTree certSigmaS1Tbl h1082_st A0 d1083 = true := checkDesubTree_branchP_of rfl d1083_l0_ok
private def h1082 : HereWit := HD d1083
private theorem h1082_ok : checkHereWit certSigmaS1Tbl st_2067 3 [T,T,F,F,T,F,F,T,F,T] h1082 = true := checkHereWit_deadDesub_of (st' := h1082_st) rfl d1083_ok
private def h1102_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [F])] 7)
private def d1103_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d1103_tl_ok : checkDesubChildren certSigmaS1Tbl h1102_st A0 0 F 7 d1103_tl = true := rfl
private def d1104 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d1104_ok : checkDesubTree certSigmaS1Tbl h1102_st (A0.setP 0 6) d1104 = true := rfl
private def d1103_l6 : List DesubTree := d1104 :: d1103_tl
private theorem d1103_l6_ok : checkDesubChildren certSigmaS1Tbl h1102_st A0 0 F 6 d1103_l6 = true := checkDesubChildren_cons_of d1104_ok d1103_tl_ok
private def d1105 : DesubTree := (DR 0)
private theorem d1105_ok : checkDesubTree certSigmaS1Tbl h1102_st (A0.setP 0 5) d1105 = true := rfl
private def d1103_l5 : List DesubTree := d1105 :: d1103_l6
private theorem d1103_l5_ok : checkDesubChildren certSigmaS1Tbl h1102_st A0 0 F 5 d1103_l5 = true := checkDesubChildren_cons_of d1105_ok d1103_l6_ok
private def d1106 : DesubTree := (DR 0)
private theorem d1106_ok : checkDesubTree certSigmaS1Tbl h1102_st (A0.setP 0 4) d1106 = true := rfl
private def d1103_l4 : List DesubTree := d1106 :: d1103_l5
private theorem d1103_l4_ok : checkDesubChildren certSigmaS1Tbl h1102_st A0 0 F 4 d1103_l4 = true := checkDesubChildren_cons_of d1106_ok d1103_l5_ok
private def d1107 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d1107_ok : checkDesubTree certSigmaS1Tbl h1102_st (A0.setP 0 3) d1107 = true := rfl
private def d1103_l3 : List DesubTree := d1107 :: d1103_l4
private theorem d1103_l3_ok : checkDesubChildren certSigmaS1Tbl h1102_st A0 0 F 3 d1103_l3 = true := checkDesubChildren_cons_of d1107_ok d1103_l4_ok
private def d1108 : DesubTree := (DR 0)
private theorem d1108_ok : checkDesubTree certSigmaS1Tbl h1102_st (A0.setP 0 2) d1108 = true := rfl
private def d1103_l2 : List DesubTree := d1108 :: d1103_l3
private theorem d1103_l2_ok : checkDesubChildren certSigmaS1Tbl h1102_st A0 0 F 2 d1103_l2 = true := checkDesubChildren_cons_of d1108_ok d1103_l3_ok
private def d1109_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d1109_tl_ok : checkDesubChildren certSigmaS1Tbl h1102_st (A0.setP 0 1) 1 T 6 d1109_tl = true := rfl
private def d1110 : DesubTree := (DG 0 0)
private theorem d1110_ok : checkDesubTree certSigmaS1Tbl h1102_st ((A0.setP 0 1).setS 1 5) d1110 = true := rfl
private def d1109_l5 : List DesubTree := d1110 :: d1109_tl
private theorem d1109_l5_ok : checkDesubChildren certSigmaS1Tbl h1102_st (A0.setP 0 1) 1 T 5 d1109_l5 = true := checkDesubChildren_cons_of d1110_ok d1109_tl_ok
private def d1111 : DesubTree := (DG 0 0)
private theorem d1111_ok : checkDesubTree certSigmaS1Tbl h1102_st ((A0.setP 0 1).setS 1 4) d1111 = true := rfl
private def d1109_l4 : List DesubTree := d1111 :: d1109_l5
private theorem d1109_l4_ok : checkDesubChildren certSigmaS1Tbl h1102_st (A0.setP 0 1) 1 T 4 d1109_l4 = true := checkDesubChildren_cons_of d1111_ok d1109_l5_ok
private def d1112 : DesubTree := (DG 0 0)
private theorem d1112_ok : checkDesubTree certSigmaS1Tbl h1102_st ((A0.setP 0 1).setS 1 3) d1112 = true := rfl
private def d1109_l3 : List DesubTree := d1112 :: d1109_l4
private theorem d1109_l3_ok : checkDesubChildren certSigmaS1Tbl h1102_st (A0.setP 0 1) 1 T 3 d1109_l3 = true := checkDesubChildren_cons_of d1112_ok d1109_l4_ok
private def d1113 : DesubTree := (DG 0 0)
private theorem d1113_ok : checkDesubTree certSigmaS1Tbl h1102_st ((A0.setP 0 1).setS 1 2) d1113 = true := rfl
private def d1109_l2 : List DesubTree := d1113 :: d1109_l3
private theorem d1109_l2_ok : checkDesubChildren certSigmaS1Tbl h1102_st (A0.setP 0 1) 1 T 2 d1109_l2 = true := checkDesubChildren_cons_of d1113_ok d1109_l3_ok
private def d1114 : DesubTree := (DG 0 0)
private theorem d1114_ok : checkDesubTree certSigmaS1Tbl h1102_st ((A0.setP 0 1).setS 1 1) d1114 = true := rfl
private def d1109_l1 : List DesubTree := d1114 :: d1109_l2
private theorem d1109_l1_ok : checkDesubChildren certSigmaS1Tbl h1102_st (A0.setP 0 1) 1 T 1 d1109_l1 = true := checkDesubChildren_cons_of d1114_ok d1109_l2_ok
private def d1115 : DesubTree := (DG 0 0)
private theorem d1115_ok : checkDesubTree certSigmaS1Tbl h1102_st ((A0.setP 0 1).setS 1 0) d1115 = true := rfl
private def d1109_l0 : List DesubTree := d1115 :: d1109_l1
private theorem d1109_l0_ok : checkDesubChildren certSigmaS1Tbl h1102_st (A0.setP 0 1) 1 T 0 d1109_l0 = true := checkDesubChildren_cons_of d1115_ok d1109_l1_ok
private def d1109 : DesubTree := BS 1 d1109_l0
private theorem d1109_ok : checkDesubTree certSigmaS1Tbl h1102_st (A0.setP 0 1) d1109 = true := checkDesubTree_branchS_of rfl d1109_l0_ok
private def d1103_l1 : List DesubTree := d1109 :: d1103_l2
private theorem d1103_l1_ok : checkDesubChildren certSigmaS1Tbl h1102_st A0 0 F 1 d1103_l1 = true := checkDesubChildren_cons_of d1109_ok d1103_l2_ok
private def d1116_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d1116_tl_ok : checkDesubChildren certSigmaS1Tbl h1102_st (A0.setP 0 0) 1 T 4 d1116_tl = true := rfl
private def d1117 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d1117_ok : checkDesubTree certSigmaS1Tbl h1102_st ((A0.setP 0 0).setS 1 3) d1117 = true := rfl
private def d1116_l3 : List DesubTree := d1117 :: d1116_tl
private theorem d1116_l3_ok : checkDesubChildren certSigmaS1Tbl h1102_st (A0.setP 0 0) 1 T 3 d1116_l3 = true := checkDesubChildren_cons_of d1117_ok d1116_tl_ok
private def d1118 : DesubTree := (DG 0 0)
private theorem d1118_ok : checkDesubTree certSigmaS1Tbl h1102_st ((A0.setP 0 0).setS 1 2) d1118 = true := rfl
private def d1116_l2 : List DesubTree := d1118 :: d1116_l3
private theorem d1116_l2_ok : checkDesubChildren certSigmaS1Tbl h1102_st (A0.setP 0 0) 1 T 2 d1116_l2 = true := checkDesubChildren_cons_of d1118_ok d1116_l3_ok
private def d1119 : DesubTree := (DG 0 0)
private theorem d1119_ok : checkDesubTree certSigmaS1Tbl h1102_st ((A0.setP 0 0).setS 1 1) d1119 = true := rfl
private def d1116_l1 : List DesubTree := d1119 :: d1116_l2
private theorem d1116_l1_ok : checkDesubChildren certSigmaS1Tbl h1102_st (A0.setP 0 0) 1 T 1 d1116_l1 = true := checkDesubChildren_cons_of d1119_ok d1116_l2_ok
private def d1120 : DesubTree := (DG 0 0)
private theorem d1120_ok : checkDesubTree certSigmaS1Tbl h1102_st ((A0.setP 0 0).setS 1 0) d1120 = true := rfl
private def d1116_l0 : List DesubTree := d1120 :: d1116_l1
private theorem d1116_l0_ok : checkDesubChildren certSigmaS1Tbl h1102_st (A0.setP 0 0) 1 T 0 d1116_l0 = true := checkDesubChildren_cons_of d1120_ok d1116_l1_ok
private def d1116 : DesubTree := BS 1 d1116_l0
private theorem d1116_ok : checkDesubTree certSigmaS1Tbl h1102_st (A0.setP 0 0) d1116 = true := checkDesubTree_branchS_of rfl d1116_l0_ok
private def d1103_l0 : List DesubTree := d1116 :: d1103_l1
private theorem d1103_l0_ok : checkDesubChildren certSigmaS1Tbl h1102_st A0 0 F 0 d1103_l0 = true := checkDesubChildren_cons_of d1116_ok d1103_l1_ok
private def d1103 : DesubTree := BP 0 d1103_l0
private theorem d1103_ok : checkDesubTree certSigmaS1Tbl h1102_st A0 d1103 = true := checkDesubTree_branchP_of rfl d1103_l0_ok
private def h1102 : HereWit := HD d1103
private theorem h1102_ok : checkHereWit certSigmaS1Tbl st_2067 3 [F,T,T,F,F,T,F,F,T,F,T] h1102 = true := checkHereWit_deadDesub_of (st' := h1102_st) rfl d1103_ok
private def t1121 : ShortTree := (SL (DF 2))
private theorem t1121_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,F,T,T,F,F,T,F,F,T,F,T] t1121 = true := rfl
private def t1122 : ShortTree := PF
private theorem t1122_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,F,T,T,F,F,T,F,F,T,F,T] t1122 = true := rfl
private def t1101 : ShortTree := SN (some h1102) t1121 t1122
private theorem t1101_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,T,T,F,F,T,F,F,T,F,T] t1101 = true := checkShortTree_node_of h1102_ok t1121_ok t1122_ok
private def t1123 : ShortTree := PF
private theorem t1123_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,T,T,F,F,T,F,F,T,F,T] t1123 = true := rfl
private def t1081 : ShortTree := SN (some h1082) t1101 t1123
private theorem t1081_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,T,F,F,T,F,F,T,F,T] t1081 = true := checkShortTree_node_of h1082_ok t1101_ok t1123_ok
private def t1078 : ShortTree := SN (some h1079) t1080 t1081
private theorem t1078_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,F,F,T,F,F,T,F,T] t1078 = true := checkShortTree_node_of h1079_ok t1080_ok t1081_ok
private def t1075 : ShortTree := SN (some h1076) t1077 t1078
private theorem t1075_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,F,T,F,F,T,F,T] t1075 = true := checkShortTree_node_of h1076_ok t1077_ok t1078_ok
private def t1124 : ShortTree := PF
private theorem t1124_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,F,T,F,F,T,F,T] t1124 = true := rfl
private def t1055 : ShortTree := SN (some h1056) t1075 t1124
private theorem t1055_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,T,F,F,T,F,T] t1055 = true := checkShortTree_node_of h1056_ok t1075_ok t1124_ok
private def h1126_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,T,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,T,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,F,T,T]] [] [F])] 7)
private def d1127_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d1127_tl_ok : checkDesubChildren certSigmaS1Tbl h1126_st A0 0 F 7 d1127_tl = true := rfl
private def d1128 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d1128_ok : checkDesubTree certSigmaS1Tbl h1126_st (A0.setP 0 6) d1128 = true := rfl
private def d1127_l6 : List DesubTree := d1128 :: d1127_tl
private theorem d1127_l6_ok : checkDesubChildren certSigmaS1Tbl h1126_st A0 0 F 6 d1127_l6 = true := checkDesubChildren_cons_of d1128_ok d1127_tl_ok
private def d1129 : DesubTree := (DR 0)
private theorem d1129_ok : checkDesubTree certSigmaS1Tbl h1126_st (A0.setP 0 5) d1129 = true := rfl
private def d1127_l5 : List DesubTree := d1129 :: d1127_l6
private theorem d1127_l5_ok : checkDesubChildren certSigmaS1Tbl h1126_st A0 0 F 5 d1127_l5 = true := checkDesubChildren_cons_of d1129_ok d1127_l6_ok
private def d1130 : DesubTree := (DR 0)
private theorem d1130_ok : checkDesubTree certSigmaS1Tbl h1126_st (A0.setP 0 4) d1130 = true := rfl
private def d1127_l4 : List DesubTree := d1130 :: d1127_l5
private theorem d1127_l4_ok : checkDesubChildren certSigmaS1Tbl h1126_st A0 0 F 4 d1127_l4 = true := checkDesubChildren_cons_of d1130_ok d1127_l5_ok
private def d1131 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d1131_ok : checkDesubTree certSigmaS1Tbl h1126_st (A0.setP 0 3) d1131 = true := rfl
private def d1127_l3 : List DesubTree := d1131 :: d1127_l4
private theorem d1127_l3_ok : checkDesubChildren certSigmaS1Tbl h1126_st A0 0 F 3 d1127_l3 = true := checkDesubChildren_cons_of d1131_ok d1127_l4_ok
private def d1132 : DesubTree := (DR 0)
private theorem d1132_ok : checkDesubTree certSigmaS1Tbl h1126_st (A0.setP 0 2) d1132 = true := rfl
private def d1127_l2 : List DesubTree := d1132 :: d1127_l3
private theorem d1127_l2_ok : checkDesubChildren certSigmaS1Tbl h1126_st A0 0 F 2 d1127_l2 = true := checkDesubChildren_cons_of d1132_ok d1127_l3_ok
private def d1133_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d1133_tl_ok : checkDesubChildren certSigmaS1Tbl h1126_st (A0.setP 0 1) 1 T 6 d1133_tl = true := rfl
private def d1134 : DesubTree := (DG 0 0)
private theorem d1134_ok : checkDesubTree certSigmaS1Tbl h1126_st ((A0.setP 0 1).setS 1 5) d1134 = true := rfl
private def d1133_l5 : List DesubTree := d1134 :: d1133_tl
private theorem d1133_l5_ok : checkDesubChildren certSigmaS1Tbl h1126_st (A0.setP 0 1) 1 T 5 d1133_l5 = true := checkDesubChildren_cons_of d1134_ok d1133_tl_ok
private def d1135 : DesubTree := (DG 0 0)
private theorem d1135_ok : checkDesubTree certSigmaS1Tbl h1126_st ((A0.setP 0 1).setS 1 4) d1135 = true := rfl
private def d1133_l4 : List DesubTree := d1135 :: d1133_l5
private theorem d1133_l4_ok : checkDesubChildren certSigmaS1Tbl h1126_st (A0.setP 0 1) 1 T 4 d1133_l4 = true := checkDesubChildren_cons_of d1135_ok d1133_l5_ok
private def d1136 : DesubTree := (DG 0 0)
private theorem d1136_ok : checkDesubTree certSigmaS1Tbl h1126_st ((A0.setP 0 1).setS 1 3) d1136 = true := rfl
private def d1133_l3 : List DesubTree := d1136 :: d1133_l4
private theorem d1133_l3_ok : checkDesubChildren certSigmaS1Tbl h1126_st (A0.setP 0 1) 1 T 3 d1133_l3 = true := checkDesubChildren_cons_of d1136_ok d1133_l4_ok
private def d1137 : DesubTree := (DG 0 0)
private theorem d1137_ok : checkDesubTree certSigmaS1Tbl h1126_st ((A0.setP 0 1).setS 1 2) d1137 = true := rfl
private def d1133_l2 : List DesubTree := d1137 :: d1133_l3
private theorem d1133_l2_ok : checkDesubChildren certSigmaS1Tbl h1126_st (A0.setP 0 1) 1 T 2 d1133_l2 = true := checkDesubChildren_cons_of d1137_ok d1133_l3_ok
private def d1138 : DesubTree := (DG 0 0)
private theorem d1138_ok : checkDesubTree certSigmaS1Tbl h1126_st ((A0.setP 0 1).setS 1 1) d1138 = true := rfl
private def d1133_l1 : List DesubTree := d1138 :: d1133_l2
private theorem d1133_l1_ok : checkDesubChildren certSigmaS1Tbl h1126_st (A0.setP 0 1) 1 T 1 d1133_l1 = true := checkDesubChildren_cons_of d1138_ok d1133_l2_ok
private def d1139 : DesubTree := (DG 0 0)
private theorem d1139_ok : checkDesubTree certSigmaS1Tbl h1126_st ((A0.setP 0 1).setS 1 0) d1139 = true := rfl
private def d1133_l0 : List DesubTree := d1139 :: d1133_l1
private theorem d1133_l0_ok : checkDesubChildren certSigmaS1Tbl h1126_st (A0.setP 0 1) 1 T 0 d1133_l0 = true := checkDesubChildren_cons_of d1139_ok d1133_l1_ok
private def d1133 : DesubTree := BS 1 d1133_l0
private theorem d1133_ok : checkDesubTree certSigmaS1Tbl h1126_st (A0.setP 0 1) d1133 = true := checkDesubTree_branchS_of rfl d1133_l0_ok
private def d1127_l1 : List DesubTree := d1133 :: d1127_l2
private theorem d1127_l1_ok : checkDesubChildren certSigmaS1Tbl h1126_st A0 0 F 1 d1127_l1 = true := checkDesubChildren_cons_of d1133_ok d1127_l2_ok
private def d1140_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d1140_tl_ok : checkDesubChildren certSigmaS1Tbl h1126_st (A0.setP 0 0) 1 T 4 d1140_tl = true := rfl
private def d1141 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d1141_ok : checkDesubTree certSigmaS1Tbl h1126_st ((A0.setP 0 0).setS 1 3) d1141 = true := rfl
private def d1140_l3 : List DesubTree := d1141 :: d1140_tl
private theorem d1140_l3_ok : checkDesubChildren certSigmaS1Tbl h1126_st (A0.setP 0 0) 1 T 3 d1140_l3 = true := checkDesubChildren_cons_of d1141_ok d1140_tl_ok
private def d1142 : DesubTree := (DG 0 0)
private theorem d1142_ok : checkDesubTree certSigmaS1Tbl h1126_st ((A0.setP 0 0).setS 1 2) d1142 = true := rfl
private def d1140_l2 : List DesubTree := d1142 :: d1140_l3
private theorem d1140_l2_ok : checkDesubChildren certSigmaS1Tbl h1126_st (A0.setP 0 0) 1 T 2 d1140_l2 = true := checkDesubChildren_cons_of d1142_ok d1140_l3_ok
private def d1143 : DesubTree := (DG 0 0)
private theorem d1143_ok : checkDesubTree certSigmaS1Tbl h1126_st ((A0.setP 0 0).setS 1 1) d1143 = true := rfl
private def d1140_l1 : List DesubTree := d1143 :: d1140_l2
private theorem d1140_l1_ok : checkDesubChildren certSigmaS1Tbl h1126_st (A0.setP 0 0) 1 T 1 d1140_l1 = true := checkDesubChildren_cons_of d1143_ok d1140_l2_ok
private def d1144 : DesubTree := (DG 0 0)
private theorem d1144_ok : checkDesubTree certSigmaS1Tbl h1126_st ((A0.setP 0 0).setS 1 0) d1144 = true := rfl
private def d1140_l0 : List DesubTree := d1144 :: d1140_l1
private theorem d1140_l0_ok : checkDesubChildren certSigmaS1Tbl h1126_st (A0.setP 0 0) 1 T 0 d1140_l0 = true := checkDesubChildren_cons_of d1144_ok d1140_l1_ok
private def d1140 : DesubTree := BS 1 d1140_l0
private theorem d1140_ok : checkDesubTree certSigmaS1Tbl h1126_st (A0.setP 0 0) d1140 = true := checkDesubTree_branchS_of rfl d1140_l0_ok
private def d1127_l0 : List DesubTree := d1140 :: d1127_l1
private theorem d1127_l0_ok : checkDesubChildren certSigmaS1Tbl h1126_st A0 0 F 0 d1127_l0 = true := checkDesubChildren_cons_of d1140_ok d1127_l1_ok
private def d1127 : DesubTree := BP 0 d1127_l0
private theorem d1127_ok : checkDesubTree certSigmaS1Tbl h1126_st A0 d1127 = true := checkDesubTree_branchP_of rfl d1127_l0_ok
private def h1126 : HereWit := HD d1127
private theorem h1126_ok : checkHereWit certSigmaS1Tbl st_2067 3 [T,T,F,F,T,F,T] h1126 = true := checkHereWit_deadDesub_of (st' := h1126_st) rfl d1127_ok
private def h1146 : HereWit := (DF 2)
private theorem h1146_ok : checkHereWit certSigmaS1Tbl st_2067 3 [F,T,T,F,F,T,F,T] h1146 = true := rfl
private def t1147 : ShortTree := PF
private theorem t1147_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,F,T,T,F,F,T,F,T] t1147 = true := rfl
private def h1149_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,T,T,F,F,T,F,T,T]] [] [F])] 7)
private def d1150_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d1150_tl_ok : checkDesubChildren certSigmaS1Tbl h1149_st A0 0 F 7 d1150_tl = true := rfl
private def d1151 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d1151_ok : checkDesubTree certSigmaS1Tbl h1149_st (A0.setP 0 6) d1151 = true := rfl
private def d1150_l6 : List DesubTree := d1151 :: d1150_tl
private theorem d1150_l6_ok : checkDesubChildren certSigmaS1Tbl h1149_st A0 0 F 6 d1150_l6 = true := checkDesubChildren_cons_of d1151_ok d1150_tl_ok
private def d1152 : DesubTree := (DR 0)
private theorem d1152_ok : checkDesubTree certSigmaS1Tbl h1149_st (A0.setP 0 5) d1152 = true := rfl
private def d1150_l5 : List DesubTree := d1152 :: d1150_l6
private theorem d1150_l5_ok : checkDesubChildren certSigmaS1Tbl h1149_st A0 0 F 5 d1150_l5 = true := checkDesubChildren_cons_of d1152_ok d1150_l6_ok
private def d1153 : DesubTree := (DR 0)
private theorem d1153_ok : checkDesubTree certSigmaS1Tbl h1149_st (A0.setP 0 4) d1153 = true := rfl
private def d1150_l4 : List DesubTree := d1153 :: d1150_l5
private theorem d1150_l4_ok : checkDesubChildren certSigmaS1Tbl h1149_st A0 0 F 4 d1150_l4 = true := checkDesubChildren_cons_of d1153_ok d1150_l5_ok
private def d1154 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d1154_ok : checkDesubTree certSigmaS1Tbl h1149_st (A0.setP 0 3) d1154 = true := rfl
private def d1150_l3 : List DesubTree := d1154 :: d1150_l4
private theorem d1150_l3_ok : checkDesubChildren certSigmaS1Tbl h1149_st A0 0 F 3 d1150_l3 = true := checkDesubChildren_cons_of d1154_ok d1150_l4_ok
private def d1155 : DesubTree := (DR 0)
private theorem d1155_ok : checkDesubTree certSigmaS1Tbl h1149_st (A0.setP 0 2) d1155 = true := rfl
private def d1150_l2 : List DesubTree := d1155 :: d1150_l3
private theorem d1150_l2_ok : checkDesubChildren certSigmaS1Tbl h1149_st A0 0 F 2 d1150_l2 = true := checkDesubChildren_cons_of d1155_ok d1150_l3_ok
private def d1156_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d1156_tl_ok : checkDesubChildren certSigmaS1Tbl h1149_st (A0.setP 0 1) 1 T 6 d1156_tl = true := rfl
private def d1157 : DesubTree := (DG 0 0)
private theorem d1157_ok : checkDesubTree certSigmaS1Tbl h1149_st ((A0.setP 0 1).setS 1 5) d1157 = true := rfl
private def d1156_l5 : List DesubTree := d1157 :: d1156_tl
private theorem d1156_l5_ok : checkDesubChildren certSigmaS1Tbl h1149_st (A0.setP 0 1) 1 T 5 d1156_l5 = true := checkDesubChildren_cons_of d1157_ok d1156_tl_ok
private def d1158 : DesubTree := (DG 0 0)
private theorem d1158_ok : checkDesubTree certSigmaS1Tbl h1149_st ((A0.setP 0 1).setS 1 4) d1158 = true := rfl
private def d1156_l4 : List DesubTree := d1158 :: d1156_l5
private theorem d1156_l4_ok : checkDesubChildren certSigmaS1Tbl h1149_st (A0.setP 0 1) 1 T 4 d1156_l4 = true := checkDesubChildren_cons_of d1158_ok d1156_l5_ok
private def d1159 : DesubTree := (DG 0 0)
private theorem d1159_ok : checkDesubTree certSigmaS1Tbl h1149_st ((A0.setP 0 1).setS 1 3) d1159 = true := rfl
private def d1156_l3 : List DesubTree := d1159 :: d1156_l4
private theorem d1156_l3_ok : checkDesubChildren certSigmaS1Tbl h1149_st (A0.setP 0 1) 1 T 3 d1156_l3 = true := checkDesubChildren_cons_of d1159_ok d1156_l4_ok
private def d1160 : DesubTree := (DG 0 0)
private theorem d1160_ok : checkDesubTree certSigmaS1Tbl h1149_st ((A0.setP 0 1).setS 1 2) d1160 = true := rfl
private def d1156_l2 : List DesubTree := d1160 :: d1156_l3
private theorem d1156_l2_ok : checkDesubChildren certSigmaS1Tbl h1149_st (A0.setP 0 1) 1 T 2 d1156_l2 = true := checkDesubChildren_cons_of d1160_ok d1156_l3_ok
private def d1161 : DesubTree := (DG 0 0)
private theorem d1161_ok : checkDesubTree certSigmaS1Tbl h1149_st ((A0.setP 0 1).setS 1 1) d1161 = true := rfl
private def d1156_l1 : List DesubTree := d1161 :: d1156_l2
private theorem d1156_l1_ok : checkDesubChildren certSigmaS1Tbl h1149_st (A0.setP 0 1) 1 T 1 d1156_l1 = true := checkDesubChildren_cons_of d1161_ok d1156_l2_ok
private def d1162 : DesubTree := (DG 0 0)
private theorem d1162_ok : checkDesubTree certSigmaS1Tbl h1149_st ((A0.setP 0 1).setS 1 0) d1162 = true := rfl
private def d1156_l0 : List DesubTree := d1162 :: d1156_l1
private theorem d1156_l0_ok : checkDesubChildren certSigmaS1Tbl h1149_st (A0.setP 0 1) 1 T 0 d1156_l0 = true := checkDesubChildren_cons_of d1162_ok d1156_l1_ok
private def d1156 : DesubTree := BS 1 d1156_l0
private theorem d1156_ok : checkDesubTree certSigmaS1Tbl h1149_st (A0.setP 0 1) d1156 = true := checkDesubTree_branchS_of rfl d1156_l0_ok
private def d1150_l1 : List DesubTree := d1156 :: d1150_l2
private theorem d1150_l1_ok : checkDesubChildren certSigmaS1Tbl h1149_st A0 0 F 1 d1150_l1 = true := checkDesubChildren_cons_of d1156_ok d1150_l2_ok
private def d1163_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d1163_tl_ok : checkDesubChildren certSigmaS1Tbl h1149_st (A0.setP 0 0) 1 T 4 d1163_tl = true := rfl
private def d1164 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d1164_ok : checkDesubTree certSigmaS1Tbl h1149_st ((A0.setP 0 0).setS 1 3) d1164 = true := rfl
private def d1163_l3 : List DesubTree := d1164 :: d1163_tl
private theorem d1163_l3_ok : checkDesubChildren certSigmaS1Tbl h1149_st (A0.setP 0 0) 1 T 3 d1163_l3 = true := checkDesubChildren_cons_of d1164_ok d1163_tl_ok
private def d1165 : DesubTree := (DG 0 0)
private theorem d1165_ok : checkDesubTree certSigmaS1Tbl h1149_st ((A0.setP 0 0).setS 1 2) d1165 = true := rfl
private def d1163_l2 : List DesubTree := d1165 :: d1163_l3
private theorem d1163_l2_ok : checkDesubChildren certSigmaS1Tbl h1149_st (A0.setP 0 0) 1 T 2 d1163_l2 = true := checkDesubChildren_cons_of d1165_ok d1163_l3_ok
private def d1166 : DesubTree := (DG 0 0)
private theorem d1166_ok : checkDesubTree certSigmaS1Tbl h1149_st ((A0.setP 0 0).setS 1 1) d1166 = true := rfl
private def d1163_l1 : List DesubTree := d1166 :: d1163_l2
private theorem d1163_l1_ok : checkDesubChildren certSigmaS1Tbl h1149_st (A0.setP 0 0) 1 T 1 d1163_l1 = true := checkDesubChildren_cons_of d1166_ok d1163_l2_ok
private def d1167 : DesubTree := (DG 0 0)
private theorem d1167_ok : checkDesubTree certSigmaS1Tbl h1149_st ((A0.setP 0 0).setS 1 0) d1167 = true := rfl
private def d1163_l0 : List DesubTree := d1167 :: d1163_l1
private theorem d1163_l0_ok : checkDesubChildren certSigmaS1Tbl h1149_st (A0.setP 0 0) 1 T 0 d1163_l0 = true := checkDesubChildren_cons_of d1167_ok d1163_l1_ok
private def d1163 : DesubTree := BS 1 d1163_l0
private theorem d1163_ok : checkDesubTree certSigmaS1Tbl h1149_st (A0.setP 0 0) d1163 = true := checkDesubTree_branchS_of rfl d1163_l0_ok
private def d1150_l0 : List DesubTree := d1163 :: d1150_l1
private theorem d1150_l0_ok : checkDesubChildren certSigmaS1Tbl h1149_st A0 0 F 0 d1150_l0 = true := checkDesubChildren_cons_of d1163_ok d1150_l1_ok
private def d1150 : DesubTree := BP 0 d1150_l0
private theorem d1150_ok : checkDesubTree certSigmaS1Tbl h1149_st A0 d1150 = true := checkDesubTree_branchP_of rfl d1150_l0_ok
private def h1149 : HereWit := HD d1150
private theorem h1149_ok : checkHereWit certSigmaS1Tbl st_2067 3 [T,F,T,T,F,F,T,F,T] h1149 = true := checkHereWit_deadDesub_of (st' := h1149_st) rfl d1150_ok
private def h1169_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,T,T,F,F,T,F,T,T]] [] [F])] 7)
private def d1170_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d1170_tl_ok : checkDesubChildren certSigmaS1Tbl h1169_st A0 0 F 7 d1170_tl = true := rfl
private def d1171 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d1171_ok : checkDesubTree certSigmaS1Tbl h1169_st (A0.setP 0 6) d1171 = true := rfl
private def d1170_l6 : List DesubTree := d1171 :: d1170_tl
private theorem d1170_l6_ok : checkDesubChildren certSigmaS1Tbl h1169_st A0 0 F 6 d1170_l6 = true := checkDesubChildren_cons_of d1171_ok d1170_tl_ok
private def d1172 : DesubTree := (DR 0)
private theorem d1172_ok : checkDesubTree certSigmaS1Tbl h1169_st (A0.setP 0 5) d1172 = true := rfl
private def d1170_l5 : List DesubTree := d1172 :: d1170_l6
private theorem d1170_l5_ok : checkDesubChildren certSigmaS1Tbl h1169_st A0 0 F 5 d1170_l5 = true := checkDesubChildren_cons_of d1172_ok d1170_l6_ok
private def d1173 : DesubTree := (DR 0)
private theorem d1173_ok : checkDesubTree certSigmaS1Tbl h1169_st (A0.setP 0 4) d1173 = true := rfl
private def d1170_l4 : List DesubTree := d1173 :: d1170_l5
private theorem d1170_l4_ok : checkDesubChildren certSigmaS1Tbl h1169_st A0 0 F 4 d1170_l4 = true := checkDesubChildren_cons_of d1173_ok d1170_l5_ok
private def d1174 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d1174_ok : checkDesubTree certSigmaS1Tbl h1169_st (A0.setP 0 3) d1174 = true := rfl
private def d1170_l3 : List DesubTree := d1174 :: d1170_l4
private theorem d1170_l3_ok : checkDesubChildren certSigmaS1Tbl h1169_st A0 0 F 3 d1170_l3 = true := checkDesubChildren_cons_of d1174_ok d1170_l4_ok
private def d1175 : DesubTree := (DR 0)
private theorem d1175_ok : checkDesubTree certSigmaS1Tbl h1169_st (A0.setP 0 2) d1175 = true := rfl
private def d1170_l2 : List DesubTree := d1175 :: d1170_l3
private theorem d1170_l2_ok : checkDesubChildren certSigmaS1Tbl h1169_st A0 0 F 2 d1170_l2 = true := checkDesubChildren_cons_of d1175_ok d1170_l3_ok
private def d1176_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d1176_tl_ok : checkDesubChildren certSigmaS1Tbl h1169_st (A0.setP 0 1) 1 T 6 d1176_tl = true := rfl
private def d1177 : DesubTree := (DG 0 0)
private theorem d1177_ok : checkDesubTree certSigmaS1Tbl h1169_st ((A0.setP 0 1).setS 1 5) d1177 = true := rfl
private def d1176_l5 : List DesubTree := d1177 :: d1176_tl
private theorem d1176_l5_ok : checkDesubChildren certSigmaS1Tbl h1169_st (A0.setP 0 1) 1 T 5 d1176_l5 = true := checkDesubChildren_cons_of d1177_ok d1176_tl_ok
private def d1178 : DesubTree := (DG 0 0)
private theorem d1178_ok : checkDesubTree certSigmaS1Tbl h1169_st ((A0.setP 0 1).setS 1 4) d1178 = true := rfl
private def d1176_l4 : List DesubTree := d1178 :: d1176_l5
private theorem d1176_l4_ok : checkDesubChildren certSigmaS1Tbl h1169_st (A0.setP 0 1) 1 T 4 d1176_l4 = true := checkDesubChildren_cons_of d1178_ok d1176_l5_ok
private def d1179 : DesubTree := (DG 0 0)
private theorem d1179_ok : checkDesubTree certSigmaS1Tbl h1169_st ((A0.setP 0 1).setS 1 3) d1179 = true := rfl
private def d1176_l3 : List DesubTree := d1179 :: d1176_l4
private theorem d1176_l3_ok : checkDesubChildren certSigmaS1Tbl h1169_st (A0.setP 0 1) 1 T 3 d1176_l3 = true := checkDesubChildren_cons_of d1179_ok d1176_l4_ok
private def d1180 : DesubTree := (DG 0 0)
private theorem d1180_ok : checkDesubTree certSigmaS1Tbl h1169_st ((A0.setP 0 1).setS 1 2) d1180 = true := rfl
private def d1176_l2 : List DesubTree := d1180 :: d1176_l3
private theorem d1176_l2_ok : checkDesubChildren certSigmaS1Tbl h1169_st (A0.setP 0 1) 1 T 2 d1176_l2 = true := checkDesubChildren_cons_of d1180_ok d1176_l3_ok
private def d1181 : DesubTree := (DG 0 0)
private theorem d1181_ok : checkDesubTree certSigmaS1Tbl h1169_st ((A0.setP 0 1).setS 1 1) d1181 = true := rfl
private def d1176_l1 : List DesubTree := d1181 :: d1176_l2
private theorem d1176_l1_ok : checkDesubChildren certSigmaS1Tbl h1169_st (A0.setP 0 1) 1 T 1 d1176_l1 = true := checkDesubChildren_cons_of d1181_ok d1176_l2_ok
private def d1182 : DesubTree := (DG 0 0)
private theorem d1182_ok : checkDesubTree certSigmaS1Tbl h1169_st ((A0.setP 0 1).setS 1 0) d1182 = true := rfl
private def d1176_l0 : List DesubTree := d1182 :: d1176_l1
private theorem d1176_l0_ok : checkDesubChildren certSigmaS1Tbl h1169_st (A0.setP 0 1) 1 T 0 d1176_l0 = true := checkDesubChildren_cons_of d1182_ok d1176_l1_ok
private def d1176 : DesubTree := BS 1 d1176_l0
private theorem d1176_ok : checkDesubTree certSigmaS1Tbl h1169_st (A0.setP 0 1) d1176 = true := checkDesubTree_branchS_of rfl d1176_l0_ok
private def d1170_l1 : List DesubTree := d1176 :: d1170_l2
private theorem d1170_l1_ok : checkDesubChildren certSigmaS1Tbl h1169_st A0 0 F 1 d1170_l1 = true := checkDesubChildren_cons_of d1176_ok d1170_l2_ok
private def d1183_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d1183_tl_ok : checkDesubChildren certSigmaS1Tbl h1169_st (A0.setP 0 0) 1 T 4 d1183_tl = true := rfl
private def d1184 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d1184_ok : checkDesubTree certSigmaS1Tbl h1169_st ((A0.setP 0 0).setS 1 3) d1184 = true := rfl
private def d1183_l3 : List DesubTree := d1184 :: d1183_tl
private theorem d1183_l3_ok : checkDesubChildren certSigmaS1Tbl h1169_st (A0.setP 0 0) 1 T 3 d1183_l3 = true := checkDesubChildren_cons_of d1184_ok d1183_tl_ok
private def d1185 : DesubTree := (DG 0 0)
private theorem d1185_ok : checkDesubTree certSigmaS1Tbl h1169_st ((A0.setP 0 0).setS 1 2) d1185 = true := rfl
private def d1183_l2 : List DesubTree := d1185 :: d1183_l3
private theorem d1183_l2_ok : checkDesubChildren certSigmaS1Tbl h1169_st (A0.setP 0 0) 1 T 2 d1183_l2 = true := checkDesubChildren_cons_of d1185_ok d1183_l3_ok
private def d1186 : DesubTree := (DG 0 0)
private theorem d1186_ok : checkDesubTree certSigmaS1Tbl h1169_st ((A0.setP 0 0).setS 1 1) d1186 = true := rfl
private def d1183_l1 : List DesubTree := d1186 :: d1183_l2
private theorem d1183_l1_ok : checkDesubChildren certSigmaS1Tbl h1169_st (A0.setP 0 0) 1 T 1 d1183_l1 = true := checkDesubChildren_cons_of d1186_ok d1183_l2_ok
private def d1187 : DesubTree := (DG 0 0)
private theorem d1187_ok : checkDesubTree certSigmaS1Tbl h1169_st ((A0.setP 0 0).setS 1 0) d1187 = true := rfl
private def d1183_l0 : List DesubTree := d1187 :: d1183_l1
private theorem d1183_l0_ok : checkDesubChildren certSigmaS1Tbl h1169_st (A0.setP 0 0) 1 T 0 d1183_l0 = true := checkDesubChildren_cons_of d1187_ok d1183_l1_ok
private def d1183 : DesubTree := BS 1 d1183_l0
private theorem d1183_ok : checkDesubTree certSigmaS1Tbl h1169_st (A0.setP 0 0) d1183 = true := checkDesubTree_branchS_of rfl d1183_l0_ok
private def d1170_l0 : List DesubTree := d1183 :: d1170_l1
private theorem d1170_l0_ok : checkDesubChildren certSigmaS1Tbl h1169_st A0 0 F 0 d1170_l0 = true := checkDesubChildren_cons_of d1183_ok d1170_l1_ok
private def d1170 : DesubTree := BP 0 d1170_l0
private theorem d1170_ok : checkDesubTree certSigmaS1Tbl h1169_st A0 d1170 = true := checkDesubTree_branchP_of rfl d1170_l0_ok
private def h1169 : HereWit := HD d1170
private theorem h1169_ok : checkHereWit certSigmaS1Tbl st_2067 3 [F,T,F,T,T,F,F,T,F,T] h1169 = true := checkHereWit_deadDesub_of (st' := h1169_st) rfl d1170_ok
private def h1189 : HereWit := (DF 2)
private theorem h1189_ok : checkHereWit certSigmaS1Tbl st_2067 3 [F,F,T,F,T,T,F,F,T,F,T] h1189 = true := rfl
private def t1190 : ShortTree := PF
private theorem t1190_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,F,F,T,F,T,T,F,F,T,F,T] t1190 = true := rfl
private def h1192_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,F,T,T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,F,T,T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T,T,F,F,T,F,T,T]] [] [F])] 7)
private def d1193_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d1193_tl_ok : checkDesubChildren certSigmaS1Tbl h1192_st A0 0 F 7 d1193_tl = true := rfl
private def d1194 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d1194_ok : checkDesubTree certSigmaS1Tbl h1192_st (A0.setP 0 6) d1194 = true := rfl
private def d1193_l6 : List DesubTree := d1194 :: d1193_tl
private theorem d1193_l6_ok : checkDesubChildren certSigmaS1Tbl h1192_st A0 0 F 6 d1193_l6 = true := checkDesubChildren_cons_of d1194_ok d1193_tl_ok
private def d1195 : DesubTree := (DR 0)
private theorem d1195_ok : checkDesubTree certSigmaS1Tbl h1192_st (A0.setP 0 5) d1195 = true := rfl
private def d1193_l5 : List DesubTree := d1195 :: d1193_l6
private theorem d1193_l5_ok : checkDesubChildren certSigmaS1Tbl h1192_st A0 0 F 5 d1193_l5 = true := checkDesubChildren_cons_of d1195_ok d1193_l6_ok
private def d1196 : DesubTree := (DR 0)
private theorem d1196_ok : checkDesubTree certSigmaS1Tbl h1192_st (A0.setP 0 4) d1196 = true := rfl
private def d1193_l4 : List DesubTree := d1196 :: d1193_l5
private theorem d1193_l4_ok : checkDesubChildren certSigmaS1Tbl h1192_st A0 0 F 4 d1193_l4 = true := checkDesubChildren_cons_of d1196_ok d1193_l5_ok
private def d1197 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d1197_ok : checkDesubTree certSigmaS1Tbl h1192_st (A0.setP 0 3) d1197 = true := rfl
private def d1193_l3 : List DesubTree := d1197 :: d1193_l4
private theorem d1193_l3_ok : checkDesubChildren certSigmaS1Tbl h1192_st A0 0 F 3 d1193_l3 = true := checkDesubChildren_cons_of d1197_ok d1193_l4_ok
private def d1198 : DesubTree := (DR 0)
private theorem d1198_ok : checkDesubTree certSigmaS1Tbl h1192_st (A0.setP 0 2) d1198 = true := rfl
private def d1193_l2 : List DesubTree := d1198 :: d1193_l3
private theorem d1193_l2_ok : checkDesubChildren certSigmaS1Tbl h1192_st A0 0 F 2 d1193_l2 = true := checkDesubChildren_cons_of d1198_ok d1193_l3_ok
private def d1199_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d1199_tl_ok : checkDesubChildren certSigmaS1Tbl h1192_st (A0.setP 0 1) 1 T 6 d1199_tl = true := rfl
private def d1200 : DesubTree := (DG 0 0)
private theorem d1200_ok : checkDesubTree certSigmaS1Tbl h1192_st ((A0.setP 0 1).setS 1 5) d1200 = true := rfl
private def d1199_l5 : List DesubTree := d1200 :: d1199_tl
private theorem d1199_l5_ok : checkDesubChildren certSigmaS1Tbl h1192_st (A0.setP 0 1) 1 T 5 d1199_l5 = true := checkDesubChildren_cons_of d1200_ok d1199_tl_ok
private def d1201 : DesubTree := (DG 0 0)
private theorem d1201_ok : checkDesubTree certSigmaS1Tbl h1192_st ((A0.setP 0 1).setS 1 4) d1201 = true := rfl
private def d1199_l4 : List DesubTree := d1201 :: d1199_l5
private theorem d1199_l4_ok : checkDesubChildren certSigmaS1Tbl h1192_st (A0.setP 0 1) 1 T 4 d1199_l4 = true := checkDesubChildren_cons_of d1201_ok d1199_l5_ok
private def d1202 : DesubTree := (DG 0 0)
private theorem d1202_ok : checkDesubTree certSigmaS1Tbl h1192_st ((A0.setP 0 1).setS 1 3) d1202 = true := rfl
private def d1199_l3 : List DesubTree := d1202 :: d1199_l4
private theorem d1199_l3_ok : checkDesubChildren certSigmaS1Tbl h1192_st (A0.setP 0 1) 1 T 3 d1199_l3 = true := checkDesubChildren_cons_of d1202_ok d1199_l4_ok
private def d1203 : DesubTree := (DG 0 0)
private theorem d1203_ok : checkDesubTree certSigmaS1Tbl h1192_st ((A0.setP 0 1).setS 1 2) d1203 = true := rfl
private def d1199_l2 : List DesubTree := d1203 :: d1199_l3
private theorem d1199_l2_ok : checkDesubChildren certSigmaS1Tbl h1192_st (A0.setP 0 1) 1 T 2 d1199_l2 = true := checkDesubChildren_cons_of d1203_ok d1199_l3_ok
private def d1204 : DesubTree := (DG 0 0)
private theorem d1204_ok : checkDesubTree certSigmaS1Tbl h1192_st ((A0.setP 0 1).setS 1 1) d1204 = true := rfl
private def d1199_l1 : List DesubTree := d1204 :: d1199_l2
private theorem d1199_l1_ok : checkDesubChildren certSigmaS1Tbl h1192_st (A0.setP 0 1) 1 T 1 d1199_l1 = true := checkDesubChildren_cons_of d1204_ok d1199_l2_ok
private def d1205 : DesubTree := (DG 0 0)
private theorem d1205_ok : checkDesubTree certSigmaS1Tbl h1192_st ((A0.setP 0 1).setS 1 0) d1205 = true := rfl
private def d1199_l0 : List DesubTree := d1205 :: d1199_l1
private theorem d1199_l0_ok : checkDesubChildren certSigmaS1Tbl h1192_st (A0.setP 0 1) 1 T 0 d1199_l0 = true := checkDesubChildren_cons_of d1205_ok d1199_l1_ok
private def d1199 : DesubTree := BS 1 d1199_l0
private theorem d1199_ok : checkDesubTree certSigmaS1Tbl h1192_st (A0.setP 0 1) d1199 = true := checkDesubTree_branchS_of rfl d1199_l0_ok
private def d1193_l1 : List DesubTree := d1199 :: d1193_l2
private theorem d1193_l1_ok : checkDesubChildren certSigmaS1Tbl h1192_st A0 0 F 1 d1193_l1 = true := checkDesubChildren_cons_of d1199_ok d1193_l2_ok
private def d1206_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d1206_tl_ok : checkDesubChildren certSigmaS1Tbl h1192_st (A0.setP 0 0) 1 T 4 d1206_tl = true := rfl
private def d1207 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d1207_ok : checkDesubTree certSigmaS1Tbl h1192_st ((A0.setP 0 0).setS 1 3) d1207 = true := rfl
private def d1206_l3 : List DesubTree := d1207 :: d1206_tl
private theorem d1206_l3_ok : checkDesubChildren certSigmaS1Tbl h1192_st (A0.setP 0 0) 1 T 3 d1206_l3 = true := checkDesubChildren_cons_of d1207_ok d1206_tl_ok
private def d1208 : DesubTree := (DG 0 0)
private theorem d1208_ok : checkDesubTree certSigmaS1Tbl h1192_st ((A0.setP 0 0).setS 1 2) d1208 = true := rfl
private def d1206_l2 : List DesubTree := d1208 :: d1206_l3
private theorem d1206_l2_ok : checkDesubChildren certSigmaS1Tbl h1192_st (A0.setP 0 0) 1 T 2 d1206_l2 = true := checkDesubChildren_cons_of d1208_ok d1206_l3_ok
private def d1209 : DesubTree := (DG 0 0)
private theorem d1209_ok : checkDesubTree certSigmaS1Tbl h1192_st ((A0.setP 0 0).setS 1 1) d1209 = true := rfl
private def d1206_l1 : List DesubTree := d1209 :: d1206_l2
private theorem d1206_l1_ok : checkDesubChildren certSigmaS1Tbl h1192_st (A0.setP 0 0) 1 T 1 d1206_l1 = true := checkDesubChildren_cons_of d1209_ok d1206_l2_ok
private def d1210 : DesubTree := (DG 0 0)
private theorem d1210_ok : checkDesubTree certSigmaS1Tbl h1192_st ((A0.setP 0 0).setS 1 0) d1210 = true := rfl
private def d1206_l0 : List DesubTree := d1210 :: d1206_l1
private theorem d1206_l0_ok : checkDesubChildren certSigmaS1Tbl h1192_st (A0.setP 0 0) 1 T 0 d1206_l0 = true := checkDesubChildren_cons_of d1210_ok d1206_l1_ok
private def d1206 : DesubTree := BS 1 d1206_l0
private theorem d1206_ok : checkDesubTree certSigmaS1Tbl h1192_st (A0.setP 0 0) d1206 = true := checkDesubTree_branchS_of rfl d1206_l0_ok
private def d1193_l0 : List DesubTree := d1206 :: d1193_l1
private theorem d1193_l0_ok : checkDesubChildren certSigmaS1Tbl h1192_st A0 0 F 0 d1193_l0 = true := checkDesubChildren_cons_of d1206_ok d1193_l1_ok
private def d1193 : DesubTree := BP 0 d1193_l0
private theorem d1193_ok : checkDesubTree certSigmaS1Tbl h1192_st A0 d1193 = true := checkDesubTree_branchP_of rfl d1193_l0_ok
private def h1192 : HereWit := HD d1193
private theorem h1192_ok : checkHereWit certSigmaS1Tbl st_2067 3 [T,F,F,T,F,T,T,F,F,T,F,T] h1192 = true := checkHereWit_deadDesub_of (st' := h1192_st) rfl d1193_ok
private def t1191 : ShortTree := SL h1192
private theorem t1191_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,F,F,T,F,T,T,F,F,T,F,T] t1191 = true := checkShortTree_leaf_of rfl h1192_ok
private def t1188 : ShortTree := SN (some h1189) t1190 t1191
private theorem t1188_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,F,T,F,T,T,F,F,T,F,T] t1188 = true := checkShortTree_node_of h1189_ok t1190_ok t1191_ok
private def t1211 : ShortTree := PF
private theorem t1211_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,F,T,F,T,T,F,F,T,F,T] t1211 = true := rfl
private def t1168 : ShortTree := SN (some h1169) t1188 t1211
private theorem t1168_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,T,F,T,T,F,F,T,F,T] t1168 = true := checkShortTree_node_of h1169_ok t1188_ok t1211_ok
private def t1212 : ShortTree := PF
private theorem t1212_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,T,F,T,T,F,F,T,F,T] t1212 = true := rfl
private def t1148 : ShortTree := SN (some h1149) t1168 t1212
private theorem t1148_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,F,T,T,F,F,T,F,T] t1148 = true := checkShortTree_node_of h1149_ok t1168_ok t1212_ok
private def t1145 : ShortTree := SN (some h1146) t1147 t1148
private theorem t1145_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,T,T,F,F,T,F,T] t1145 = true := checkShortTree_node_of h1146_ok t1147_ok t1148_ok
private def t1213 : ShortTree := PF
private theorem t1213_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,T,T,F,F,T,F,T] t1213 = true := rfl
private def t1125 : ShortTree := SN (some h1126) t1145 t1213
private theorem t1125_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,T,F,F,T,F,T] t1125 = true := checkShortTree_node_of h1126_ok t1145_ok t1213_ok
private def t1035 : ShortTree := SN (some h1036) t1055 t1125
private theorem t1035_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,F,F,T,F,T] t1035 = true := checkShortTree_node_of h1036_ok t1055_ok t1125_ok
private def t1032 : ShortTree := SN (some h1033) t1034 t1035
private theorem t1032_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,F,T,F,T] t1032 = true := checkShortTree_node_of h1033_ok t1034_ok t1035_ok
private def t1214 : ShortTree := PF
private theorem t1214_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,F,T,F,T] t1214 = true := rfl
private def t1012 : ShortTree := SN (some h1013) t1032 t1214
private theorem t1012_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,T,F,T] t1012 = true := checkShortTree_node_of h1013_ok t1032_ok t1214_ok
private def t1215 : ShortTree := PF
private theorem t1215_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,T,F,T] t1215 = true := rfl
private def t992 : ShortTree := SN (some h993) t1012 t1215
private theorem t992_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,F,T] t992 = true := checkShortTree_node_of h993_ok t1012_ok t1215_ok
private def t721 : ShortTree := SN (some h722) t741 t992
private theorem t721_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [F,T] t721 = true := checkShortTree_node_of h722_ok t741_ok t992_ok
private def t1216 : ShortTree := (PR 2 2)
private theorem t1216_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T,T] t1216 = true := rfl
private def t701 : ShortTree := SN (some h702) t721 t1216
private theorem t701_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [T] t701 = true := checkShortTree_node_of h702_ok t721_ok t1216_ok
private def t0 : ShortTree := SN none t1 t701
private theorem t0_ok : checkShortTree certSigmaS1Tbl st_2067 3 F [] t0 = true := checkShortTree_node_of rfl t1_ok t701_ok
private theorem st_2067_ok : ∃ st mv, certSigmaS1Tbl.get 2067 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2067) (mv := MF 3 F (LS (SW 2489 0 1 2 3 [0,1,2,3,4,5,6,7,8])) t0) rfl (checkSigmaMove_freeze_of rfl rfl t0_ok)

theorem sigmaS1P27_ok :
    ∀ i, 2067 ≤ i → i < 2068 →
      ∃ st mv, certSigmaS1Tbl.get i = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true := by
  intro i hlo hhi
  exact (by omega : 2067 = i) ▸ st_2067_ok

end SigmaS1P27

end XYXAvoid
