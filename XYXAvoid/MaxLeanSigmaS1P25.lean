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
# Pure-Kernel `W_sigma` Verification Part 25 for `S1` (states 2037..2037)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS1P25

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

private def st_2037 : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,3,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,3,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,3,2] [[F],[F]] [] [F])] 7)
private def h2 : HereWit := (DF 2)
private theorem h2_ok : checkHereWit certSigmaS1Tbl st_2037 3 [F] h2 = true := rfl
private def t3 : ShortTree := (PR 2 2)
private theorem t3_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,F] t3 = true := rfl
private def h5_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F]] [] [F])] 7)
private def d6_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d6_tl_ok : checkDesubChildren certSigmaS1Tbl h5_st A0 0 F 7 d6_tl = true := rfl
private def d7 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d7_ok : checkDesubTree certSigmaS1Tbl h5_st (A0.setP 0 6) d7 = true := rfl
private def d6_l6 : List DesubTree := d7 :: d6_tl
private theorem d6_l6_ok : checkDesubChildren certSigmaS1Tbl h5_st A0 0 F 6 d6_l6 = true := checkDesubChildren_cons_of d7_ok d6_tl_ok
private def d8 : DesubTree := (DR 0)
private theorem d8_ok : checkDesubTree certSigmaS1Tbl h5_st (A0.setP 0 5) d8 = true := rfl
private def d6_l5 : List DesubTree := d8 :: d6_l6
private theorem d6_l5_ok : checkDesubChildren certSigmaS1Tbl h5_st A0 0 F 5 d6_l5 = true := checkDesubChildren_cons_of d8_ok d6_l6_ok
private def d9 : DesubTree := (DR 0)
private theorem d9_ok : checkDesubTree certSigmaS1Tbl h5_st (A0.setP 0 4) d9 = true := rfl
private def d6_l4 : List DesubTree := d9 :: d6_l5
private theorem d6_l4_ok : checkDesubChildren certSigmaS1Tbl h5_st A0 0 F 4 d6_l4 = true := checkDesubChildren_cons_of d9_ok d6_l5_ok
private def d10 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d10_ok : checkDesubTree certSigmaS1Tbl h5_st (A0.setP 0 3) d10 = true := rfl
private def d6_l3 : List DesubTree := d10 :: d6_l4
private theorem d6_l3_ok : checkDesubChildren certSigmaS1Tbl h5_st A0 0 F 3 d6_l3 = true := checkDesubChildren_cons_of d10_ok d6_l4_ok
private def d11 : DesubTree := (DR 0)
private theorem d11_ok : checkDesubTree certSigmaS1Tbl h5_st (A0.setP 0 2) d11 = true := rfl
private def d6_l2 : List DesubTree := d11 :: d6_l3
private theorem d6_l2_ok : checkDesubChildren certSigmaS1Tbl h5_st A0 0 F 2 d6_l2 = true := checkDesubChildren_cons_of d11_ok d6_l3_ok
private def d12_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d12_tl_ok : checkDesubChildren certSigmaS1Tbl h5_st (A0.setP 0 1) 1 T 6 d12_tl = true := rfl
private def d13 : DesubTree := (DG 0 0)
private theorem d13_ok : checkDesubTree certSigmaS1Tbl h5_st ((A0.setP 0 1).setS 1 5) d13 = true := rfl
private def d12_l5 : List DesubTree := d13 :: d12_tl
private theorem d12_l5_ok : checkDesubChildren certSigmaS1Tbl h5_st (A0.setP 0 1) 1 T 5 d12_l5 = true := checkDesubChildren_cons_of d13_ok d12_tl_ok
private def d14 : DesubTree := (DG 0 0)
private theorem d14_ok : checkDesubTree certSigmaS1Tbl h5_st ((A0.setP 0 1).setS 1 4) d14 = true := rfl
private def d12_l4 : List DesubTree := d14 :: d12_l5
private theorem d12_l4_ok : checkDesubChildren certSigmaS1Tbl h5_st (A0.setP 0 1) 1 T 4 d12_l4 = true := checkDesubChildren_cons_of d14_ok d12_l5_ok
private def d15 : DesubTree := (DG 0 0)
private theorem d15_ok : checkDesubTree certSigmaS1Tbl h5_st ((A0.setP 0 1).setS 1 3) d15 = true := rfl
private def d12_l3 : List DesubTree := d15 :: d12_l4
private theorem d12_l3_ok : checkDesubChildren certSigmaS1Tbl h5_st (A0.setP 0 1) 1 T 3 d12_l3 = true := checkDesubChildren_cons_of d15_ok d12_l4_ok
private def d16 : DesubTree := (DG 0 0)
private theorem d16_ok : checkDesubTree certSigmaS1Tbl h5_st ((A0.setP 0 1).setS 1 2) d16 = true := rfl
private def d12_l2 : List DesubTree := d16 :: d12_l3
private theorem d12_l2_ok : checkDesubChildren certSigmaS1Tbl h5_st (A0.setP 0 1) 1 T 2 d12_l2 = true := checkDesubChildren_cons_of d16_ok d12_l3_ok
private def d17 : DesubTree := (DG 0 0)
private theorem d17_ok : checkDesubTree certSigmaS1Tbl h5_st ((A0.setP 0 1).setS 1 1) d17 = true := rfl
private def d12_l1 : List DesubTree := d17 :: d12_l2
private theorem d12_l1_ok : checkDesubChildren certSigmaS1Tbl h5_st (A0.setP 0 1) 1 T 1 d12_l1 = true := checkDesubChildren_cons_of d17_ok d12_l2_ok
private def d18 : DesubTree := (DG 0 0)
private theorem d18_ok : checkDesubTree certSigmaS1Tbl h5_st ((A0.setP 0 1).setS 1 0) d18 = true := rfl
private def d12_l0 : List DesubTree := d18 :: d12_l1
private theorem d12_l0_ok : checkDesubChildren certSigmaS1Tbl h5_st (A0.setP 0 1) 1 T 0 d12_l0 = true := checkDesubChildren_cons_of d18_ok d12_l1_ok
private def d12 : DesubTree := BS 1 d12_l0
private theorem d12_ok : checkDesubTree certSigmaS1Tbl h5_st (A0.setP 0 1) d12 = true := checkDesubTree_branchS_of rfl d12_l0_ok
private def d6_l1 : List DesubTree := d12 :: d6_l2
private theorem d6_l1_ok : checkDesubChildren certSigmaS1Tbl h5_st A0 0 F 1 d6_l1 = true := checkDesubChildren_cons_of d12_ok d6_l2_ok
private def d19_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d19_tl_ok : checkDesubChildren certSigmaS1Tbl h5_st (A0.setP 0 0) 1 T 4 d19_tl = true := rfl
private def d20 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d20_ok : checkDesubTree certSigmaS1Tbl h5_st ((A0.setP 0 0).setS 1 3) d20 = true := rfl
private def d19_l3 : List DesubTree := d20 :: d19_tl
private theorem d19_l3_ok : checkDesubChildren certSigmaS1Tbl h5_st (A0.setP 0 0) 1 T 3 d19_l3 = true := checkDesubChildren_cons_of d20_ok d19_tl_ok
private def d21 : DesubTree := (DG 0 0)
private theorem d21_ok : checkDesubTree certSigmaS1Tbl h5_st ((A0.setP 0 0).setS 1 2) d21 = true := rfl
private def d19_l2 : List DesubTree := d21 :: d19_l3
private theorem d19_l2_ok : checkDesubChildren certSigmaS1Tbl h5_st (A0.setP 0 0) 1 T 2 d19_l2 = true := checkDesubChildren_cons_of d21_ok d19_l3_ok
private def d22 : DesubTree := (DG 0 0)
private theorem d22_ok : checkDesubTree certSigmaS1Tbl h5_st ((A0.setP 0 0).setS 1 1) d22 = true := rfl
private def d19_l1 : List DesubTree := d22 :: d19_l2
private theorem d19_l1_ok : checkDesubChildren certSigmaS1Tbl h5_st (A0.setP 0 0) 1 T 1 d19_l1 = true := checkDesubChildren_cons_of d22_ok d19_l2_ok
private def d23 : DesubTree := (DG 0 0)
private theorem d23_ok : checkDesubTree certSigmaS1Tbl h5_st ((A0.setP 0 0).setS 1 0) d23 = true := rfl
private def d19_l0 : List DesubTree := d23 :: d19_l1
private theorem d19_l0_ok : checkDesubChildren certSigmaS1Tbl h5_st (A0.setP 0 0) 1 T 0 d19_l0 = true := checkDesubChildren_cons_of d23_ok d19_l1_ok
private def d19 : DesubTree := BS 1 d19_l0
private theorem d19_ok : checkDesubTree certSigmaS1Tbl h5_st (A0.setP 0 0) d19 = true := checkDesubTree_branchS_of rfl d19_l0_ok
private def d6_l0 : List DesubTree := d19 :: d6_l1
private theorem d6_l0_ok : checkDesubChildren certSigmaS1Tbl h5_st A0 0 F 0 d6_l0 = true := checkDesubChildren_cons_of d19_ok d6_l1_ok
private def d6 : DesubTree := BP 0 d6_l0
private theorem d6_ok : checkDesubTree certSigmaS1Tbl h5_st A0 d6 = true := checkDesubTree_branchP_of rfl d6_l0_ok
private def h5 : HereWit := HD d6
private theorem h5_ok : checkHereWit certSigmaS1Tbl st_2037 3 [T,F] h5 = true := checkHereWit_deadDesub_of (st' := h5_st) rfl d6_ok
private def h25_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,F,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,F]] [] [F])] 7)
private def d26_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d26_tl_ok : checkDesubChildren certSigmaS1Tbl h25_st A0 0 F 7 d26_tl = true := rfl
private def d27 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d27_ok : checkDesubTree certSigmaS1Tbl h25_st (A0.setP 0 6) d27 = true := rfl
private def d26_l6 : List DesubTree := d27 :: d26_tl
private theorem d26_l6_ok : checkDesubChildren certSigmaS1Tbl h25_st A0 0 F 6 d26_l6 = true := checkDesubChildren_cons_of d27_ok d26_tl_ok
private def d28 : DesubTree := (DR 0)
private theorem d28_ok : checkDesubTree certSigmaS1Tbl h25_st (A0.setP 0 5) d28 = true := rfl
private def d26_l5 : List DesubTree := d28 :: d26_l6
private theorem d26_l5_ok : checkDesubChildren certSigmaS1Tbl h25_st A0 0 F 5 d26_l5 = true := checkDesubChildren_cons_of d28_ok d26_l6_ok
private def d29 : DesubTree := (DR 0)
private theorem d29_ok : checkDesubTree certSigmaS1Tbl h25_st (A0.setP 0 4) d29 = true := rfl
private def d26_l4 : List DesubTree := d29 :: d26_l5
private theorem d26_l4_ok : checkDesubChildren certSigmaS1Tbl h25_st A0 0 F 4 d26_l4 = true := checkDesubChildren_cons_of d29_ok d26_l5_ok
private def d30 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d30_ok : checkDesubTree certSigmaS1Tbl h25_st (A0.setP 0 3) d30 = true := rfl
private def d26_l3 : List DesubTree := d30 :: d26_l4
private theorem d26_l3_ok : checkDesubChildren certSigmaS1Tbl h25_st A0 0 F 3 d26_l3 = true := checkDesubChildren_cons_of d30_ok d26_l4_ok
private def d31 : DesubTree := (DR 0)
private theorem d31_ok : checkDesubTree certSigmaS1Tbl h25_st (A0.setP 0 2) d31 = true := rfl
private def d26_l2 : List DesubTree := d31 :: d26_l3
private theorem d26_l2_ok : checkDesubChildren certSigmaS1Tbl h25_st A0 0 F 2 d26_l2 = true := checkDesubChildren_cons_of d31_ok d26_l3_ok
private def d32_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d32_tl_ok : checkDesubChildren certSigmaS1Tbl h25_st (A0.setP 0 1) 1 T 6 d32_tl = true := rfl
private def d33 : DesubTree := (DG 0 0)
private theorem d33_ok : checkDesubTree certSigmaS1Tbl h25_st ((A0.setP 0 1).setS 1 5) d33 = true := rfl
private def d32_l5 : List DesubTree := d33 :: d32_tl
private theorem d32_l5_ok : checkDesubChildren certSigmaS1Tbl h25_st (A0.setP 0 1) 1 T 5 d32_l5 = true := checkDesubChildren_cons_of d33_ok d32_tl_ok
private def d34 : DesubTree := (DG 0 0)
private theorem d34_ok : checkDesubTree certSigmaS1Tbl h25_st ((A0.setP 0 1).setS 1 4) d34 = true := rfl
private def d32_l4 : List DesubTree := d34 :: d32_l5
private theorem d32_l4_ok : checkDesubChildren certSigmaS1Tbl h25_st (A0.setP 0 1) 1 T 4 d32_l4 = true := checkDesubChildren_cons_of d34_ok d32_l5_ok
private def d35 : DesubTree := (DG 0 0)
private theorem d35_ok : checkDesubTree certSigmaS1Tbl h25_st ((A0.setP 0 1).setS 1 3) d35 = true := rfl
private def d32_l3 : List DesubTree := d35 :: d32_l4
private theorem d32_l3_ok : checkDesubChildren certSigmaS1Tbl h25_st (A0.setP 0 1) 1 T 3 d32_l3 = true := checkDesubChildren_cons_of d35_ok d32_l4_ok
private def d36 : DesubTree := (DG 0 0)
private theorem d36_ok : checkDesubTree certSigmaS1Tbl h25_st ((A0.setP 0 1).setS 1 2) d36 = true := rfl
private def d32_l2 : List DesubTree := d36 :: d32_l3
private theorem d32_l2_ok : checkDesubChildren certSigmaS1Tbl h25_st (A0.setP 0 1) 1 T 2 d32_l2 = true := checkDesubChildren_cons_of d36_ok d32_l3_ok
private def d37 : DesubTree := (DG 0 0)
private theorem d37_ok : checkDesubTree certSigmaS1Tbl h25_st ((A0.setP 0 1).setS 1 1) d37 = true := rfl
private def d32_l1 : List DesubTree := d37 :: d32_l2
private theorem d32_l1_ok : checkDesubChildren certSigmaS1Tbl h25_st (A0.setP 0 1) 1 T 1 d32_l1 = true := checkDesubChildren_cons_of d37_ok d32_l2_ok
private def d38 : DesubTree := (DG 0 0)
private theorem d38_ok : checkDesubTree certSigmaS1Tbl h25_st ((A0.setP 0 1).setS 1 0) d38 = true := rfl
private def d32_l0 : List DesubTree := d38 :: d32_l1
private theorem d32_l0_ok : checkDesubChildren certSigmaS1Tbl h25_st (A0.setP 0 1) 1 T 0 d32_l0 = true := checkDesubChildren_cons_of d38_ok d32_l1_ok
private def d32 : DesubTree := BS 1 d32_l0
private theorem d32_ok : checkDesubTree certSigmaS1Tbl h25_st (A0.setP 0 1) d32 = true := checkDesubTree_branchS_of rfl d32_l0_ok
private def d26_l1 : List DesubTree := d32 :: d26_l2
private theorem d26_l1_ok : checkDesubChildren certSigmaS1Tbl h25_st A0 0 F 1 d26_l1 = true := checkDesubChildren_cons_of d32_ok d26_l2_ok
private def d39_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d39_tl_ok : checkDesubChildren certSigmaS1Tbl h25_st (A0.setP 0 0) 1 T 4 d39_tl = true := rfl
private def d40 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d40_ok : checkDesubTree certSigmaS1Tbl h25_st ((A0.setP 0 0).setS 1 3) d40 = true := rfl
private def d39_l3 : List DesubTree := d40 :: d39_tl
private theorem d39_l3_ok : checkDesubChildren certSigmaS1Tbl h25_st (A0.setP 0 0) 1 T 3 d39_l3 = true := checkDesubChildren_cons_of d40_ok d39_tl_ok
private def d41 : DesubTree := (DG 0 0)
private theorem d41_ok : checkDesubTree certSigmaS1Tbl h25_st ((A0.setP 0 0).setS 1 2) d41 = true := rfl
private def d39_l2 : List DesubTree := d41 :: d39_l3
private theorem d39_l2_ok : checkDesubChildren certSigmaS1Tbl h25_st (A0.setP 0 0) 1 T 2 d39_l2 = true := checkDesubChildren_cons_of d41_ok d39_l3_ok
private def d42 : DesubTree := (DG 0 0)
private theorem d42_ok : checkDesubTree certSigmaS1Tbl h25_st ((A0.setP 0 0).setS 1 1) d42 = true := rfl
private def d39_l1 : List DesubTree := d42 :: d39_l2
private theorem d39_l1_ok : checkDesubChildren certSigmaS1Tbl h25_st (A0.setP 0 0) 1 T 1 d39_l1 = true := checkDesubChildren_cons_of d42_ok d39_l2_ok
private def d43 : DesubTree := (DG 0 0)
private theorem d43_ok : checkDesubTree certSigmaS1Tbl h25_st ((A0.setP 0 0).setS 1 0) d43 = true := rfl
private def d39_l0 : List DesubTree := d43 :: d39_l1
private theorem d39_l0_ok : checkDesubChildren certSigmaS1Tbl h25_st (A0.setP 0 0) 1 T 0 d39_l0 = true := checkDesubChildren_cons_of d43_ok d39_l1_ok
private def d39 : DesubTree := BS 1 d39_l0
private theorem d39_ok : checkDesubTree certSigmaS1Tbl h25_st (A0.setP 0 0) d39 = true := checkDesubTree_branchS_of rfl d39_l0_ok
private def d26_l0 : List DesubTree := d39 :: d26_l1
private theorem d26_l0_ok : checkDesubChildren certSigmaS1Tbl h25_st A0 0 F 0 d26_l0 = true := checkDesubChildren_cons_of d39_ok d26_l1_ok
private def d26 : DesubTree := BP 0 d26_l0
private theorem d26_ok : checkDesubTree certSigmaS1Tbl h25_st A0 d26 = true := checkDesubTree_branchP_of rfl d26_l0_ok
private def h25 : HereWit := HD d26
private theorem h25_ok : checkHereWit certSigmaS1Tbl st_2037 3 [F,T,F] h25 = true := checkHereWit_deadDesub_of (st' := h25_st) rfl d26_ok
private def h45 : HereWit := (DF 2)
private theorem h45_ok : checkHereWit certSigmaS1Tbl st_2037 3 [F,F,T,F] h45 = true := rfl
private def t46 : ShortTree := PF
private theorem t46_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,F,F,T,F] t46 = true := rfl
private def h48 : HereWit := (DF 2)
private theorem h48_ok : checkHereWit certSigmaS1Tbl st_2037 3 [T,F,F,T,F] h48 = true := rfl
private def t49 : ShortTree := (PR 2 2)
private theorem t49_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,T,F,F,T,F] t49 = true := rfl
private def h51 : HereWit := (HS (SW 2407 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h51_ok : checkHereWit certSigmaS1Tbl st_2037 3 [T,T,F,F,T,F] h51 = true := rfl
private def h53_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,T,F,F,T,F,F]] [] [F])] 7)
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
private theorem h53_ok : checkHereWit certSigmaS1Tbl st_2037 3 [F,T,T,F,F,T,F] h53 = true := checkHereWit_deadDesub_of (st' := h53_st) rfl d54_ok
private def h73 : HereWit := (DF 2)
private theorem h73_ok : checkHereWit certSigmaS1Tbl st_2037 3 [F,F,T,T,F,F,T,F] h73 = true := rfl
private def t74 : ShortTree := PF
private theorem t74_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,F,F,T,T,F,F,T,F] t74 = true := rfl
private def h76_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,T,F,F,T,F,F]] [] [F])] 7)
private def d77_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d77_tl_ok : checkDesubChildren certSigmaS1Tbl h76_st A0 0 F 7 d77_tl = true := rfl
private def d78 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d78_ok : checkDesubTree certSigmaS1Tbl h76_st (A0.setP 0 6) d78 = true := rfl
private def d77_l6 : List DesubTree := d78 :: d77_tl
private theorem d77_l6_ok : checkDesubChildren certSigmaS1Tbl h76_st A0 0 F 6 d77_l6 = true := checkDesubChildren_cons_of d78_ok d77_tl_ok
private def d79 : DesubTree := (DR 0)
private theorem d79_ok : checkDesubTree certSigmaS1Tbl h76_st (A0.setP 0 5) d79 = true := rfl
private def d77_l5 : List DesubTree := d79 :: d77_l6
private theorem d77_l5_ok : checkDesubChildren certSigmaS1Tbl h76_st A0 0 F 5 d77_l5 = true := checkDesubChildren_cons_of d79_ok d77_l6_ok
private def d80 : DesubTree := (DR 0)
private theorem d80_ok : checkDesubTree certSigmaS1Tbl h76_st (A0.setP 0 4) d80 = true := rfl
private def d77_l4 : List DesubTree := d80 :: d77_l5
private theorem d77_l4_ok : checkDesubChildren certSigmaS1Tbl h76_st A0 0 F 4 d77_l4 = true := checkDesubChildren_cons_of d80_ok d77_l5_ok
private def d81 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d81_ok : checkDesubTree certSigmaS1Tbl h76_st (A0.setP 0 3) d81 = true := rfl
private def d77_l3 : List DesubTree := d81 :: d77_l4
private theorem d77_l3_ok : checkDesubChildren certSigmaS1Tbl h76_st A0 0 F 3 d77_l3 = true := checkDesubChildren_cons_of d81_ok d77_l4_ok
private def d82 : DesubTree := (DR 0)
private theorem d82_ok : checkDesubTree certSigmaS1Tbl h76_st (A0.setP 0 2) d82 = true := rfl
private def d77_l2 : List DesubTree := d82 :: d77_l3
private theorem d77_l2_ok : checkDesubChildren certSigmaS1Tbl h76_st A0 0 F 2 d77_l2 = true := checkDesubChildren_cons_of d82_ok d77_l3_ok
private def d83_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d83_tl_ok : checkDesubChildren certSigmaS1Tbl h76_st (A0.setP 0 1) 1 T 6 d83_tl = true := rfl
private def d84 : DesubTree := (DG 0 0)
private theorem d84_ok : checkDesubTree certSigmaS1Tbl h76_st ((A0.setP 0 1).setS 1 5) d84 = true := rfl
private def d83_l5 : List DesubTree := d84 :: d83_tl
private theorem d83_l5_ok : checkDesubChildren certSigmaS1Tbl h76_st (A0.setP 0 1) 1 T 5 d83_l5 = true := checkDesubChildren_cons_of d84_ok d83_tl_ok
private def d85 : DesubTree := (DG 0 0)
private theorem d85_ok : checkDesubTree certSigmaS1Tbl h76_st ((A0.setP 0 1).setS 1 4) d85 = true := rfl
private def d83_l4 : List DesubTree := d85 :: d83_l5
private theorem d83_l4_ok : checkDesubChildren certSigmaS1Tbl h76_st (A0.setP 0 1) 1 T 4 d83_l4 = true := checkDesubChildren_cons_of d85_ok d83_l5_ok
private def d86 : DesubTree := (DG 0 0)
private theorem d86_ok : checkDesubTree certSigmaS1Tbl h76_st ((A0.setP 0 1).setS 1 3) d86 = true := rfl
private def d83_l3 : List DesubTree := d86 :: d83_l4
private theorem d83_l3_ok : checkDesubChildren certSigmaS1Tbl h76_st (A0.setP 0 1) 1 T 3 d83_l3 = true := checkDesubChildren_cons_of d86_ok d83_l4_ok
private def d87 : DesubTree := (DG 0 0)
private theorem d87_ok : checkDesubTree certSigmaS1Tbl h76_st ((A0.setP 0 1).setS 1 2) d87 = true := rfl
private def d83_l2 : List DesubTree := d87 :: d83_l3
private theorem d83_l2_ok : checkDesubChildren certSigmaS1Tbl h76_st (A0.setP 0 1) 1 T 2 d83_l2 = true := checkDesubChildren_cons_of d87_ok d83_l3_ok
private def d88 : DesubTree := (DG 0 0)
private theorem d88_ok : checkDesubTree certSigmaS1Tbl h76_st ((A0.setP 0 1).setS 1 1) d88 = true := rfl
private def d83_l1 : List DesubTree := d88 :: d83_l2
private theorem d83_l1_ok : checkDesubChildren certSigmaS1Tbl h76_st (A0.setP 0 1) 1 T 1 d83_l1 = true := checkDesubChildren_cons_of d88_ok d83_l2_ok
private def d89 : DesubTree := (DG 0 0)
private theorem d89_ok : checkDesubTree certSigmaS1Tbl h76_st ((A0.setP 0 1).setS 1 0) d89 = true := rfl
private def d83_l0 : List DesubTree := d89 :: d83_l1
private theorem d83_l0_ok : checkDesubChildren certSigmaS1Tbl h76_st (A0.setP 0 1) 1 T 0 d83_l0 = true := checkDesubChildren_cons_of d89_ok d83_l1_ok
private def d83 : DesubTree := BS 1 d83_l0
private theorem d83_ok : checkDesubTree certSigmaS1Tbl h76_st (A0.setP 0 1) d83 = true := checkDesubTree_branchS_of rfl d83_l0_ok
private def d77_l1 : List DesubTree := d83 :: d77_l2
private theorem d77_l1_ok : checkDesubChildren certSigmaS1Tbl h76_st A0 0 F 1 d77_l1 = true := checkDesubChildren_cons_of d83_ok d77_l2_ok
private def d90_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d90_tl_ok : checkDesubChildren certSigmaS1Tbl h76_st (A0.setP 0 0) 1 T 4 d90_tl = true := rfl
private def d91 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d91_ok : checkDesubTree certSigmaS1Tbl h76_st ((A0.setP 0 0).setS 1 3) d91 = true := rfl
private def d90_l3 : List DesubTree := d91 :: d90_tl
private theorem d90_l3_ok : checkDesubChildren certSigmaS1Tbl h76_st (A0.setP 0 0) 1 T 3 d90_l3 = true := checkDesubChildren_cons_of d91_ok d90_tl_ok
private def d92 : DesubTree := (DG 0 0)
private theorem d92_ok : checkDesubTree certSigmaS1Tbl h76_st ((A0.setP 0 0).setS 1 2) d92 = true := rfl
private def d90_l2 : List DesubTree := d92 :: d90_l3
private theorem d90_l2_ok : checkDesubChildren certSigmaS1Tbl h76_st (A0.setP 0 0) 1 T 2 d90_l2 = true := checkDesubChildren_cons_of d92_ok d90_l3_ok
private def d93 : DesubTree := (DG 0 0)
private theorem d93_ok : checkDesubTree certSigmaS1Tbl h76_st ((A0.setP 0 0).setS 1 1) d93 = true := rfl
private def d90_l1 : List DesubTree := d93 :: d90_l2
private theorem d90_l1_ok : checkDesubChildren certSigmaS1Tbl h76_st (A0.setP 0 0) 1 T 1 d90_l1 = true := checkDesubChildren_cons_of d93_ok d90_l2_ok
private def d94 : DesubTree := (DG 0 0)
private theorem d94_ok : checkDesubTree certSigmaS1Tbl h76_st ((A0.setP 0 0).setS 1 0) d94 = true := rfl
private def d90_l0 : List DesubTree := d94 :: d90_l1
private theorem d90_l0_ok : checkDesubChildren certSigmaS1Tbl h76_st (A0.setP 0 0) 1 T 0 d90_l0 = true := checkDesubChildren_cons_of d94_ok d90_l1_ok
private def d90 : DesubTree := BS 1 d90_l0
private theorem d90_ok : checkDesubTree certSigmaS1Tbl h76_st (A0.setP 0 0) d90 = true := checkDesubTree_branchS_of rfl d90_l0_ok
private def d77_l0 : List DesubTree := d90 :: d77_l1
private theorem d77_l0_ok : checkDesubChildren certSigmaS1Tbl h76_st A0 0 F 0 d77_l0 = true := checkDesubChildren_cons_of d90_ok d77_l1_ok
private def d77 : DesubTree := BP 0 d77_l0
private theorem d77_ok : checkDesubTree certSigmaS1Tbl h76_st A0 d77 = true := checkDesubTree_branchP_of rfl d77_l0_ok
private def h76 : HereWit := HD d77
private theorem h76_ok : checkHereWit certSigmaS1Tbl st_2037 3 [T,F,F,T,T,F,F,T,F] h76 = true := checkHereWit_deadDesub_of (st' := h76_st) rfl d77_ok
private def h96_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,F,T,T,F,F,T,F,F]] [] [F])] 7)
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
private theorem h96_ok : checkHereWit certSigmaS1Tbl st_2037 3 [F,T,F,F,T,T,F,F,T,F] h96 = true := checkHereWit_deadDesub_of (st' := h96_st) rfl d97_ok
private def t115 : ShortTree := (SN (some (DF 2)) PF (SL (DF 2)))
private theorem t115_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,F,T,F,F,T,T,F,F,T,F] t115 = true := rfl
private def t116 : ShortTree := PF
private theorem t116_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,F,T,F,F,T,T,F,F,T,F] t116 = true := rfl
private def t95 : ShortTree := SN (some h96) t115 t116
private theorem t95_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,T,F,F,T,T,F,F,T,F] t95 = true := checkShortTree_node_of h96_ok t115_ok t116_ok
private def h118_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F]] [] [F])] 7)
private def d119_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d119_tl_ok : checkDesubChildren certSigmaS1Tbl h118_st A0 0 F 7 d119_tl = true := rfl
private def d120 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d120_ok : checkDesubTree certSigmaS1Tbl h118_st (A0.setP 0 6) d120 = true := rfl
private def d119_l6 : List DesubTree := d120 :: d119_tl
private theorem d119_l6_ok : checkDesubChildren certSigmaS1Tbl h118_st A0 0 F 6 d119_l6 = true := checkDesubChildren_cons_of d120_ok d119_tl_ok
private def d121 : DesubTree := (DR 0)
private theorem d121_ok : checkDesubTree certSigmaS1Tbl h118_st (A0.setP 0 5) d121 = true := rfl
private def d119_l5 : List DesubTree := d121 :: d119_l6
private theorem d119_l5_ok : checkDesubChildren certSigmaS1Tbl h118_st A0 0 F 5 d119_l5 = true := checkDesubChildren_cons_of d121_ok d119_l6_ok
private def d122 : DesubTree := (DR 0)
private theorem d122_ok : checkDesubTree certSigmaS1Tbl h118_st (A0.setP 0 4) d122 = true := rfl
private def d119_l4 : List DesubTree := d122 :: d119_l5
private theorem d119_l4_ok : checkDesubChildren certSigmaS1Tbl h118_st A0 0 F 4 d119_l4 = true := checkDesubChildren_cons_of d122_ok d119_l5_ok
private def d123 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d123_ok : checkDesubTree certSigmaS1Tbl h118_st (A0.setP 0 3) d123 = true := rfl
private def d119_l3 : List DesubTree := d123 :: d119_l4
private theorem d119_l3_ok : checkDesubChildren certSigmaS1Tbl h118_st A0 0 F 3 d119_l3 = true := checkDesubChildren_cons_of d123_ok d119_l4_ok
private def d124 : DesubTree := (DR 0)
private theorem d124_ok : checkDesubTree certSigmaS1Tbl h118_st (A0.setP 0 2) d124 = true := rfl
private def d119_l2 : List DesubTree := d124 :: d119_l3
private theorem d119_l2_ok : checkDesubChildren certSigmaS1Tbl h118_st A0 0 F 2 d119_l2 = true := checkDesubChildren_cons_of d124_ok d119_l3_ok
private def d125_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d125_tl_ok : checkDesubChildren certSigmaS1Tbl h118_st (A0.setP 0 1) 1 T 6 d125_tl = true := rfl
private def d126 : DesubTree := (DG 0 0)
private theorem d126_ok : checkDesubTree certSigmaS1Tbl h118_st ((A0.setP 0 1).setS 1 5) d126 = true := rfl
private def d125_l5 : List DesubTree := d126 :: d125_tl
private theorem d125_l5_ok : checkDesubChildren certSigmaS1Tbl h118_st (A0.setP 0 1) 1 T 5 d125_l5 = true := checkDesubChildren_cons_of d126_ok d125_tl_ok
private def d127 : DesubTree := (DG 0 0)
private theorem d127_ok : checkDesubTree certSigmaS1Tbl h118_st ((A0.setP 0 1).setS 1 4) d127 = true := rfl
private def d125_l4 : List DesubTree := d127 :: d125_l5
private theorem d125_l4_ok : checkDesubChildren certSigmaS1Tbl h118_st (A0.setP 0 1) 1 T 4 d125_l4 = true := checkDesubChildren_cons_of d127_ok d125_l5_ok
private def d128 : DesubTree := (DG 0 0)
private theorem d128_ok : checkDesubTree certSigmaS1Tbl h118_st ((A0.setP 0 1).setS 1 3) d128 = true := rfl
private def d125_l3 : List DesubTree := d128 :: d125_l4
private theorem d125_l3_ok : checkDesubChildren certSigmaS1Tbl h118_st (A0.setP 0 1) 1 T 3 d125_l3 = true := checkDesubChildren_cons_of d128_ok d125_l4_ok
private def d129 : DesubTree := (DG 0 0)
private theorem d129_ok : checkDesubTree certSigmaS1Tbl h118_st ((A0.setP 0 1).setS 1 2) d129 = true := rfl
private def d125_l2 : List DesubTree := d129 :: d125_l3
private theorem d125_l2_ok : checkDesubChildren certSigmaS1Tbl h118_st (A0.setP 0 1) 1 T 2 d125_l2 = true := checkDesubChildren_cons_of d129_ok d125_l3_ok
private def d130 : DesubTree := (DG 0 0)
private theorem d130_ok : checkDesubTree certSigmaS1Tbl h118_st ((A0.setP 0 1).setS 1 1) d130 = true := rfl
private def d125_l1 : List DesubTree := d130 :: d125_l2
private theorem d125_l1_ok : checkDesubChildren certSigmaS1Tbl h118_st (A0.setP 0 1) 1 T 1 d125_l1 = true := checkDesubChildren_cons_of d130_ok d125_l2_ok
private def d131 : DesubTree := (DG 0 0)
private theorem d131_ok : checkDesubTree certSigmaS1Tbl h118_st ((A0.setP 0 1).setS 1 0) d131 = true := rfl
private def d125_l0 : List DesubTree := d131 :: d125_l1
private theorem d125_l0_ok : checkDesubChildren certSigmaS1Tbl h118_st (A0.setP 0 1) 1 T 0 d125_l0 = true := checkDesubChildren_cons_of d131_ok d125_l1_ok
private def d125 : DesubTree := BS 1 d125_l0
private theorem d125_ok : checkDesubTree certSigmaS1Tbl h118_st (A0.setP 0 1) d125 = true := checkDesubTree_branchS_of rfl d125_l0_ok
private def d119_l1 : List DesubTree := d125 :: d119_l2
private theorem d119_l1_ok : checkDesubChildren certSigmaS1Tbl h118_st A0 0 F 1 d119_l1 = true := checkDesubChildren_cons_of d125_ok d119_l2_ok
private def d132_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d132_tl_ok : checkDesubChildren certSigmaS1Tbl h118_st (A0.setP 0 0) 1 T 4 d132_tl = true := rfl
private def d133 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d133_ok : checkDesubTree certSigmaS1Tbl h118_st ((A0.setP 0 0).setS 1 3) d133 = true := rfl
private def d132_l3 : List DesubTree := d133 :: d132_tl
private theorem d132_l3_ok : checkDesubChildren certSigmaS1Tbl h118_st (A0.setP 0 0) 1 T 3 d132_l3 = true := checkDesubChildren_cons_of d133_ok d132_tl_ok
private def d134 : DesubTree := (DG 0 0)
private theorem d134_ok : checkDesubTree certSigmaS1Tbl h118_st ((A0.setP 0 0).setS 1 2) d134 = true := rfl
private def d132_l2 : List DesubTree := d134 :: d132_l3
private theorem d132_l2_ok : checkDesubChildren certSigmaS1Tbl h118_st (A0.setP 0 0) 1 T 2 d132_l2 = true := checkDesubChildren_cons_of d134_ok d132_l3_ok
private def d135 : DesubTree := (DG 0 0)
private theorem d135_ok : checkDesubTree certSigmaS1Tbl h118_st ((A0.setP 0 0).setS 1 1) d135 = true := rfl
private def d132_l1 : List DesubTree := d135 :: d132_l2
private theorem d132_l1_ok : checkDesubChildren certSigmaS1Tbl h118_st (A0.setP 0 0) 1 T 1 d132_l1 = true := checkDesubChildren_cons_of d135_ok d132_l2_ok
private def d136 : DesubTree := (DG 0 0)
private theorem d136_ok : checkDesubTree certSigmaS1Tbl h118_st ((A0.setP 0 0).setS 1 0) d136 = true := rfl
private def d132_l0 : List DesubTree := d136 :: d132_l1
private theorem d132_l0_ok : checkDesubChildren certSigmaS1Tbl h118_st (A0.setP 0 0) 1 T 0 d132_l0 = true := checkDesubChildren_cons_of d136_ok d132_l1_ok
private def d132 : DesubTree := BS 1 d132_l0
private theorem d132_ok : checkDesubTree certSigmaS1Tbl h118_st (A0.setP 0 0) d132 = true := checkDesubTree_branchS_of rfl d132_l0_ok
private def d119_l0 : List DesubTree := d132 :: d119_l1
private theorem d119_l0_ok : checkDesubChildren certSigmaS1Tbl h118_st A0 0 F 0 d119_l0 = true := checkDesubChildren_cons_of d132_ok d119_l1_ok
private def d119 : DesubTree := BP 0 d119_l0
private theorem d119_ok : checkDesubTree certSigmaS1Tbl h118_st A0 d119 = true := checkDesubTree_branchP_of rfl d119_l0_ok
private def h118 : HereWit := HD d119
private theorem h118_ok : checkHereWit certSigmaS1Tbl st_2037 3 [T,T,F,F,T,T,F,F,T,F] h118 = true := checkHereWit_deadDesub_of (st' := h118_st) rfl d119_ok
private def t137 : ShortTree := (SN (some (DF 2)) PF (SL (HS (SW 2408 0 1 2 0 [2,0,1,3,5,4,6,7,8]))))
private theorem t137_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,T,T,F,F,T,T,F,F,T,F] t137 = true := rfl
private def t138 : ShortTree := PF
private theorem t138_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,T,T,F,F,T,T,F,F,T,F] t138 = true := rfl
private def t117 : ShortTree := SN (some h118) t137 t138
private theorem t117_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,T,F,F,T,T,F,F,T,F] t117 = true := checkShortTree_node_of h118_ok t137_ok t138_ok
private def t75 : ShortTree := SN (some h76) t95 t117
private theorem t75_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,F,F,T,T,F,F,T,F] t75 = true := checkShortTree_node_of h76_ok t95_ok t117_ok
private def t72 : ShortTree := SN (some h73) t74 t75
private theorem t72_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,F,T,T,F,F,T,F] t72 = true := checkShortTree_node_of h73_ok t74_ok t75_ok
private def t139 : ShortTree := (PR 2 2)
private theorem t139_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,F,T,T,F,F,T,F] t139 = true := rfl
private def t52 : ShortTree := SN (some h53) t72 t139
private theorem t52_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,T,T,F,F,T,F] t52 = true := checkShortTree_node_of h53_ok t72_ok t139_ok
private def t140 : ShortTree := PF
private theorem t140_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,T,T,F,F,T,F] t140 = true := rfl
private def t50 : ShortTree := SN (some h51) t52 t140
private theorem t50_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,T,F,F,T,F] t50 = true := checkShortTree_node_of h51_ok t52_ok t140_ok
private def t47 : ShortTree := SN (some h48) t49 t50
private theorem t47_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,F,F,T,F] t47 = true := checkShortTree_node_of h48_ok t49_ok t50_ok
private def t44 : ShortTree := SN (some h45) t46 t47
private theorem t44_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,F,T,F] t44 = true := checkShortTree_node_of h45_ok t46_ok t47_ok
private def t141 : ShortTree := PF
private theorem t141_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,F,T,F] t141 = true := rfl
private def t24 : ShortTree := SN (some h25) t44 t141
private theorem t24_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,T,F] t24 = true := checkShortTree_node_of h25_ok t44_ok t141_ok
private def h143_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,T,F,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F]] [] [F])] 7)
private def d144_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d144_tl_ok : checkDesubChildren certSigmaS1Tbl h143_st A0 0 F 7 d144_tl = true := rfl
private def d145 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d145_ok : checkDesubTree certSigmaS1Tbl h143_st (A0.setP 0 6) d145 = true := rfl
private def d144_l6 : List DesubTree := d145 :: d144_tl
private theorem d144_l6_ok : checkDesubChildren certSigmaS1Tbl h143_st A0 0 F 6 d144_l6 = true := checkDesubChildren_cons_of d145_ok d144_tl_ok
private def d146 : DesubTree := (DR 0)
private theorem d146_ok : checkDesubTree certSigmaS1Tbl h143_st (A0.setP 0 5) d146 = true := rfl
private def d144_l5 : List DesubTree := d146 :: d144_l6
private theorem d144_l5_ok : checkDesubChildren certSigmaS1Tbl h143_st A0 0 F 5 d144_l5 = true := checkDesubChildren_cons_of d146_ok d144_l6_ok
private def d147 : DesubTree := (DR 0)
private theorem d147_ok : checkDesubTree certSigmaS1Tbl h143_st (A0.setP 0 4) d147 = true := rfl
private def d144_l4 : List DesubTree := d147 :: d144_l5
private theorem d144_l4_ok : checkDesubChildren certSigmaS1Tbl h143_st A0 0 F 4 d144_l4 = true := checkDesubChildren_cons_of d147_ok d144_l5_ok
private def d148 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d148_ok : checkDesubTree certSigmaS1Tbl h143_st (A0.setP 0 3) d148 = true := rfl
private def d144_l3 : List DesubTree := d148 :: d144_l4
private theorem d144_l3_ok : checkDesubChildren certSigmaS1Tbl h143_st A0 0 F 3 d144_l3 = true := checkDesubChildren_cons_of d148_ok d144_l4_ok
private def d149 : DesubTree := (DR 0)
private theorem d149_ok : checkDesubTree certSigmaS1Tbl h143_st (A0.setP 0 2) d149 = true := rfl
private def d144_l2 : List DesubTree := d149 :: d144_l3
private theorem d144_l2_ok : checkDesubChildren certSigmaS1Tbl h143_st A0 0 F 2 d144_l2 = true := checkDesubChildren_cons_of d149_ok d144_l3_ok
private def d150_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d150_tl_ok : checkDesubChildren certSigmaS1Tbl h143_st (A0.setP 0 1) 1 T 6 d150_tl = true := rfl
private def d151 : DesubTree := (DG 0 0)
private theorem d151_ok : checkDesubTree certSigmaS1Tbl h143_st ((A0.setP 0 1).setS 1 5) d151 = true := rfl
private def d150_l5 : List DesubTree := d151 :: d150_tl
private theorem d150_l5_ok : checkDesubChildren certSigmaS1Tbl h143_st (A0.setP 0 1) 1 T 5 d150_l5 = true := checkDesubChildren_cons_of d151_ok d150_tl_ok
private def d152 : DesubTree := (DG 0 0)
private theorem d152_ok : checkDesubTree certSigmaS1Tbl h143_st ((A0.setP 0 1).setS 1 4) d152 = true := rfl
private def d150_l4 : List DesubTree := d152 :: d150_l5
private theorem d150_l4_ok : checkDesubChildren certSigmaS1Tbl h143_st (A0.setP 0 1) 1 T 4 d150_l4 = true := checkDesubChildren_cons_of d152_ok d150_l5_ok
private def d153 : DesubTree := (DG 0 0)
private theorem d153_ok : checkDesubTree certSigmaS1Tbl h143_st ((A0.setP 0 1).setS 1 3) d153 = true := rfl
private def d150_l3 : List DesubTree := d153 :: d150_l4
private theorem d150_l3_ok : checkDesubChildren certSigmaS1Tbl h143_st (A0.setP 0 1) 1 T 3 d150_l3 = true := checkDesubChildren_cons_of d153_ok d150_l4_ok
private def d154 : DesubTree := (DG 0 0)
private theorem d154_ok : checkDesubTree certSigmaS1Tbl h143_st ((A0.setP 0 1).setS 1 2) d154 = true := rfl
private def d150_l2 : List DesubTree := d154 :: d150_l3
private theorem d150_l2_ok : checkDesubChildren certSigmaS1Tbl h143_st (A0.setP 0 1) 1 T 2 d150_l2 = true := checkDesubChildren_cons_of d154_ok d150_l3_ok
private def d155 : DesubTree := (DG 0 0)
private theorem d155_ok : checkDesubTree certSigmaS1Tbl h143_st ((A0.setP 0 1).setS 1 1) d155 = true := rfl
private def d150_l1 : List DesubTree := d155 :: d150_l2
private theorem d150_l1_ok : checkDesubChildren certSigmaS1Tbl h143_st (A0.setP 0 1) 1 T 1 d150_l1 = true := checkDesubChildren_cons_of d155_ok d150_l2_ok
private def d156 : DesubTree := (DG 0 0)
private theorem d156_ok : checkDesubTree certSigmaS1Tbl h143_st ((A0.setP 0 1).setS 1 0) d156 = true := rfl
private def d150_l0 : List DesubTree := d156 :: d150_l1
private theorem d150_l0_ok : checkDesubChildren certSigmaS1Tbl h143_st (A0.setP 0 1) 1 T 0 d150_l0 = true := checkDesubChildren_cons_of d156_ok d150_l1_ok
private def d150 : DesubTree := BS 1 d150_l0
private theorem d150_ok : checkDesubTree certSigmaS1Tbl h143_st (A0.setP 0 1) d150 = true := checkDesubTree_branchS_of rfl d150_l0_ok
private def d144_l1 : List DesubTree := d150 :: d144_l2
private theorem d144_l1_ok : checkDesubChildren certSigmaS1Tbl h143_st A0 0 F 1 d144_l1 = true := checkDesubChildren_cons_of d150_ok d144_l2_ok
private def d157_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d157_tl_ok : checkDesubChildren certSigmaS1Tbl h143_st (A0.setP 0 0) 1 T 4 d157_tl = true := rfl
private def d158 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d158_ok : checkDesubTree certSigmaS1Tbl h143_st ((A0.setP 0 0).setS 1 3) d158 = true := rfl
private def d157_l3 : List DesubTree := d158 :: d157_tl
private theorem d157_l3_ok : checkDesubChildren certSigmaS1Tbl h143_st (A0.setP 0 0) 1 T 3 d157_l3 = true := checkDesubChildren_cons_of d158_ok d157_tl_ok
private def d159 : DesubTree := (DG 0 0)
private theorem d159_ok : checkDesubTree certSigmaS1Tbl h143_st ((A0.setP 0 0).setS 1 2) d159 = true := rfl
private def d157_l2 : List DesubTree := d159 :: d157_l3
private theorem d157_l2_ok : checkDesubChildren certSigmaS1Tbl h143_st (A0.setP 0 0) 1 T 2 d157_l2 = true := checkDesubChildren_cons_of d159_ok d157_l3_ok
private def d160 : DesubTree := (DG 0 0)
private theorem d160_ok : checkDesubTree certSigmaS1Tbl h143_st ((A0.setP 0 0).setS 1 1) d160 = true := rfl
private def d157_l1 : List DesubTree := d160 :: d157_l2
private theorem d157_l1_ok : checkDesubChildren certSigmaS1Tbl h143_st (A0.setP 0 0) 1 T 1 d157_l1 = true := checkDesubChildren_cons_of d160_ok d157_l2_ok
private def d161 : DesubTree := (DG 0 0)
private theorem d161_ok : checkDesubTree certSigmaS1Tbl h143_st ((A0.setP 0 0).setS 1 0) d161 = true := rfl
private def d157_l0 : List DesubTree := d161 :: d157_l1
private theorem d157_l0_ok : checkDesubChildren certSigmaS1Tbl h143_st (A0.setP 0 0) 1 T 0 d157_l0 = true := checkDesubChildren_cons_of d161_ok d157_l1_ok
private def d157 : DesubTree := BS 1 d157_l0
private theorem d157_ok : checkDesubTree certSigmaS1Tbl h143_st (A0.setP 0 0) d157 = true := checkDesubTree_branchS_of rfl d157_l0_ok
private def d144_l0 : List DesubTree := d157 :: d144_l1
private theorem d144_l0_ok : checkDesubChildren certSigmaS1Tbl h143_st A0 0 F 0 d144_l0 = true := checkDesubChildren_cons_of d157_ok d144_l1_ok
private def d144 : DesubTree := BP 0 d144_l0
private theorem d144_ok : checkDesubTree certSigmaS1Tbl h143_st A0 d144 = true := checkDesubTree_branchP_of rfl d144_l0_ok
private def h143 : HereWit := HD d144
private theorem h143_ok : checkHereWit certSigmaS1Tbl st_2037 3 [T,T,F] h143 = true := checkHereWit_deadDesub_of (st' := h143_st) rfl d144_ok
private def h163_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,T,F,F]] [] [F])] 7)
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
private theorem h163_ok : checkHereWit certSigmaS1Tbl st_2037 3 [F,T,T,F] h163 = true := checkHereWit_deadDesub_of (st' := h163_st) rfl d164_ok
private def h183 : HereWit := (DF 2)
private theorem h183_ok : checkHereWit certSigmaS1Tbl st_2037 3 [F,F,T,T,F] h183 = true := rfl
private def t184 : ShortTree := PF
private theorem t184_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,F,F,T,T,F] t184 = true := rfl
private def h186 : HereWit := (HS (SW 2409 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h186_ok : checkHereWit certSigmaS1Tbl st_2037 3 [T,F,F,T,T,F] h186 = true := rfl
private def h188_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,F,F,T,T,F,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,F,T,T,F,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,F,T,T,F,F]] [] [F])] 7)
private def d189_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d189_tl_ok : checkDesubChildren certSigmaS1Tbl h188_st A0 0 F 7 d189_tl = true := rfl
private def d190 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d190_ok : checkDesubTree certSigmaS1Tbl h188_st (A0.setP 0 6) d190 = true := rfl
private def d189_l6 : List DesubTree := d190 :: d189_tl
private theorem d189_l6_ok : checkDesubChildren certSigmaS1Tbl h188_st A0 0 F 6 d189_l6 = true := checkDesubChildren_cons_of d190_ok d189_tl_ok
private def d191 : DesubTree := (DR 0)
private theorem d191_ok : checkDesubTree certSigmaS1Tbl h188_st (A0.setP 0 5) d191 = true := rfl
private def d189_l5 : List DesubTree := d191 :: d189_l6
private theorem d189_l5_ok : checkDesubChildren certSigmaS1Tbl h188_st A0 0 F 5 d189_l5 = true := checkDesubChildren_cons_of d191_ok d189_l6_ok
private def d192 : DesubTree := (DR 0)
private theorem d192_ok : checkDesubTree certSigmaS1Tbl h188_st (A0.setP 0 4) d192 = true := rfl
private def d189_l4 : List DesubTree := d192 :: d189_l5
private theorem d189_l4_ok : checkDesubChildren certSigmaS1Tbl h188_st A0 0 F 4 d189_l4 = true := checkDesubChildren_cons_of d192_ok d189_l5_ok
private def d193 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d193_ok : checkDesubTree certSigmaS1Tbl h188_st (A0.setP 0 3) d193 = true := rfl
private def d189_l3 : List DesubTree := d193 :: d189_l4
private theorem d189_l3_ok : checkDesubChildren certSigmaS1Tbl h188_st A0 0 F 3 d189_l3 = true := checkDesubChildren_cons_of d193_ok d189_l4_ok
private def d194 : DesubTree := (DR 0)
private theorem d194_ok : checkDesubTree certSigmaS1Tbl h188_st (A0.setP 0 2) d194 = true := rfl
private def d189_l2 : List DesubTree := d194 :: d189_l3
private theorem d189_l2_ok : checkDesubChildren certSigmaS1Tbl h188_st A0 0 F 2 d189_l2 = true := checkDesubChildren_cons_of d194_ok d189_l3_ok
private def d195_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d195_tl_ok : checkDesubChildren certSigmaS1Tbl h188_st (A0.setP 0 1) 1 T 6 d195_tl = true := rfl
private def d196 : DesubTree := (DG 0 0)
private theorem d196_ok : checkDesubTree certSigmaS1Tbl h188_st ((A0.setP 0 1).setS 1 5) d196 = true := rfl
private def d195_l5 : List DesubTree := d196 :: d195_tl
private theorem d195_l5_ok : checkDesubChildren certSigmaS1Tbl h188_st (A0.setP 0 1) 1 T 5 d195_l5 = true := checkDesubChildren_cons_of d196_ok d195_tl_ok
private def d197 : DesubTree := (DG 0 0)
private theorem d197_ok : checkDesubTree certSigmaS1Tbl h188_st ((A0.setP 0 1).setS 1 4) d197 = true := rfl
private def d195_l4 : List DesubTree := d197 :: d195_l5
private theorem d195_l4_ok : checkDesubChildren certSigmaS1Tbl h188_st (A0.setP 0 1) 1 T 4 d195_l4 = true := checkDesubChildren_cons_of d197_ok d195_l5_ok
private def d198 : DesubTree := (DG 0 0)
private theorem d198_ok : checkDesubTree certSigmaS1Tbl h188_st ((A0.setP 0 1).setS 1 3) d198 = true := rfl
private def d195_l3 : List DesubTree := d198 :: d195_l4
private theorem d195_l3_ok : checkDesubChildren certSigmaS1Tbl h188_st (A0.setP 0 1) 1 T 3 d195_l3 = true := checkDesubChildren_cons_of d198_ok d195_l4_ok
private def d199 : DesubTree := (DG 0 0)
private theorem d199_ok : checkDesubTree certSigmaS1Tbl h188_st ((A0.setP 0 1).setS 1 2) d199 = true := rfl
private def d195_l2 : List DesubTree := d199 :: d195_l3
private theorem d195_l2_ok : checkDesubChildren certSigmaS1Tbl h188_st (A0.setP 0 1) 1 T 2 d195_l2 = true := checkDesubChildren_cons_of d199_ok d195_l3_ok
private def d200 : DesubTree := (DG 0 0)
private theorem d200_ok : checkDesubTree certSigmaS1Tbl h188_st ((A0.setP 0 1).setS 1 1) d200 = true := rfl
private def d195_l1 : List DesubTree := d200 :: d195_l2
private theorem d195_l1_ok : checkDesubChildren certSigmaS1Tbl h188_st (A0.setP 0 1) 1 T 1 d195_l1 = true := checkDesubChildren_cons_of d200_ok d195_l2_ok
private def d201 : DesubTree := (DG 0 0)
private theorem d201_ok : checkDesubTree certSigmaS1Tbl h188_st ((A0.setP 0 1).setS 1 0) d201 = true := rfl
private def d195_l0 : List DesubTree := d201 :: d195_l1
private theorem d195_l0_ok : checkDesubChildren certSigmaS1Tbl h188_st (A0.setP 0 1) 1 T 0 d195_l0 = true := checkDesubChildren_cons_of d201_ok d195_l1_ok
private def d195 : DesubTree := BS 1 d195_l0
private theorem d195_ok : checkDesubTree certSigmaS1Tbl h188_st (A0.setP 0 1) d195 = true := checkDesubTree_branchS_of rfl d195_l0_ok
private def d189_l1 : List DesubTree := d195 :: d189_l2
private theorem d189_l1_ok : checkDesubChildren certSigmaS1Tbl h188_st A0 0 F 1 d189_l1 = true := checkDesubChildren_cons_of d195_ok d189_l2_ok
private def d202_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d202_tl_ok : checkDesubChildren certSigmaS1Tbl h188_st (A0.setP 0 0) 1 T 4 d202_tl = true := rfl
private def d203 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d203_ok : checkDesubTree certSigmaS1Tbl h188_st ((A0.setP 0 0).setS 1 3) d203 = true := rfl
private def d202_l3 : List DesubTree := d203 :: d202_tl
private theorem d202_l3_ok : checkDesubChildren certSigmaS1Tbl h188_st (A0.setP 0 0) 1 T 3 d202_l3 = true := checkDesubChildren_cons_of d203_ok d202_tl_ok
private def d204 : DesubTree := (DG 0 0)
private theorem d204_ok : checkDesubTree certSigmaS1Tbl h188_st ((A0.setP 0 0).setS 1 2) d204 = true := rfl
private def d202_l2 : List DesubTree := d204 :: d202_l3
private theorem d202_l2_ok : checkDesubChildren certSigmaS1Tbl h188_st (A0.setP 0 0) 1 T 2 d202_l2 = true := checkDesubChildren_cons_of d204_ok d202_l3_ok
private def d205 : DesubTree := (DG 0 0)
private theorem d205_ok : checkDesubTree certSigmaS1Tbl h188_st ((A0.setP 0 0).setS 1 1) d205 = true := rfl
private def d202_l1 : List DesubTree := d205 :: d202_l2
private theorem d202_l1_ok : checkDesubChildren certSigmaS1Tbl h188_st (A0.setP 0 0) 1 T 1 d202_l1 = true := checkDesubChildren_cons_of d205_ok d202_l2_ok
private def d206 : DesubTree := (DG 0 0)
private theorem d206_ok : checkDesubTree certSigmaS1Tbl h188_st ((A0.setP 0 0).setS 1 0) d206 = true := rfl
private def d202_l0 : List DesubTree := d206 :: d202_l1
private theorem d202_l0_ok : checkDesubChildren certSigmaS1Tbl h188_st (A0.setP 0 0) 1 T 0 d202_l0 = true := checkDesubChildren_cons_of d206_ok d202_l1_ok
private def d202 : DesubTree := BS 1 d202_l0
private theorem d202_ok : checkDesubTree certSigmaS1Tbl h188_st (A0.setP 0 0) d202 = true := checkDesubTree_branchS_of rfl d202_l0_ok
private def d189_l0 : List DesubTree := d202 :: d189_l1
private theorem d189_l0_ok : checkDesubChildren certSigmaS1Tbl h188_st A0 0 F 0 d189_l0 = true := checkDesubChildren_cons_of d202_ok d189_l1_ok
private def d189 : DesubTree := BP 0 d189_l0
private theorem d189_ok : checkDesubTree certSigmaS1Tbl h188_st A0 d189 = true := checkDesubTree_branchP_of rfl d189_l0_ok
private def h188 : HereWit := HD d189
private theorem h188_ok : checkHereWit certSigmaS1Tbl st_2037 3 [F,T,F,F,T,T,F] h188 = true := checkHereWit_deadDesub_of (st' := h188_st) rfl d189_ok
private def h208 : HereWit := (DF 2)
private theorem h208_ok : checkHereWit certSigmaS1Tbl st_2037 3 [F,F,T,F,F,T,T,F] h208 = true := rfl
private def t209 : ShortTree := PF
private theorem t209_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,F,F,T,F,F,T,T,F] t209 = true := rfl
private def h211 : HereWit := (DF 2)
private theorem h211_ok : checkHereWit certSigmaS1Tbl st_2037 3 [T,F,F,T,F,F,T,T,F] h211 = true := rfl
private def t212 : ShortTree := PF
private theorem t212_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,T,F,F,T,F,F,T,T,F] t212 = true := rfl
private def h214_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,T,F,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,T,F,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,F,F,T,T,F,F]] [] [F])] 7)
private def d215_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d215_tl_ok : checkDesubChildren certSigmaS1Tbl h214_st A0 0 F 7 d215_tl = true := rfl
private def d216 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d216_ok : checkDesubTree certSigmaS1Tbl h214_st (A0.setP 0 6) d216 = true := rfl
private def d215_l6 : List DesubTree := d216 :: d215_tl
private theorem d215_l6_ok : checkDesubChildren certSigmaS1Tbl h214_st A0 0 F 6 d215_l6 = true := checkDesubChildren_cons_of d216_ok d215_tl_ok
private def d217 : DesubTree := (DR 0)
private theorem d217_ok : checkDesubTree certSigmaS1Tbl h214_st (A0.setP 0 5) d217 = true := rfl
private def d215_l5 : List DesubTree := d217 :: d215_l6
private theorem d215_l5_ok : checkDesubChildren certSigmaS1Tbl h214_st A0 0 F 5 d215_l5 = true := checkDesubChildren_cons_of d217_ok d215_l6_ok
private def d218 : DesubTree := (DR 0)
private theorem d218_ok : checkDesubTree certSigmaS1Tbl h214_st (A0.setP 0 4) d218 = true := rfl
private def d215_l4 : List DesubTree := d218 :: d215_l5
private theorem d215_l4_ok : checkDesubChildren certSigmaS1Tbl h214_st A0 0 F 4 d215_l4 = true := checkDesubChildren_cons_of d218_ok d215_l5_ok
private def d219 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d219_ok : checkDesubTree certSigmaS1Tbl h214_st (A0.setP 0 3) d219 = true := rfl
private def d215_l3 : List DesubTree := d219 :: d215_l4
private theorem d215_l3_ok : checkDesubChildren certSigmaS1Tbl h214_st A0 0 F 3 d215_l3 = true := checkDesubChildren_cons_of d219_ok d215_l4_ok
private def d220 : DesubTree := (DR 0)
private theorem d220_ok : checkDesubTree certSigmaS1Tbl h214_st (A0.setP 0 2) d220 = true := rfl
private def d215_l2 : List DesubTree := d220 :: d215_l3
private theorem d215_l2_ok : checkDesubChildren certSigmaS1Tbl h214_st A0 0 F 2 d215_l2 = true := checkDesubChildren_cons_of d220_ok d215_l3_ok
private def d221_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d221_tl_ok : checkDesubChildren certSigmaS1Tbl h214_st (A0.setP 0 1) 1 T 6 d221_tl = true := rfl
private def d222 : DesubTree := (DG 0 0)
private theorem d222_ok : checkDesubTree certSigmaS1Tbl h214_st ((A0.setP 0 1).setS 1 5) d222 = true := rfl
private def d221_l5 : List DesubTree := d222 :: d221_tl
private theorem d221_l5_ok : checkDesubChildren certSigmaS1Tbl h214_st (A0.setP 0 1) 1 T 5 d221_l5 = true := checkDesubChildren_cons_of d222_ok d221_tl_ok
private def d223 : DesubTree := (DG 0 0)
private theorem d223_ok : checkDesubTree certSigmaS1Tbl h214_st ((A0.setP 0 1).setS 1 4) d223 = true := rfl
private def d221_l4 : List DesubTree := d223 :: d221_l5
private theorem d221_l4_ok : checkDesubChildren certSigmaS1Tbl h214_st (A0.setP 0 1) 1 T 4 d221_l4 = true := checkDesubChildren_cons_of d223_ok d221_l5_ok
private def d224 : DesubTree := (DG 0 0)
private theorem d224_ok : checkDesubTree certSigmaS1Tbl h214_st ((A0.setP 0 1).setS 1 3) d224 = true := rfl
private def d221_l3 : List DesubTree := d224 :: d221_l4
private theorem d221_l3_ok : checkDesubChildren certSigmaS1Tbl h214_st (A0.setP 0 1) 1 T 3 d221_l3 = true := checkDesubChildren_cons_of d224_ok d221_l4_ok
private def d225 : DesubTree := (DG 0 0)
private theorem d225_ok : checkDesubTree certSigmaS1Tbl h214_st ((A0.setP 0 1).setS 1 2) d225 = true := rfl
private def d221_l2 : List DesubTree := d225 :: d221_l3
private theorem d221_l2_ok : checkDesubChildren certSigmaS1Tbl h214_st (A0.setP 0 1) 1 T 2 d221_l2 = true := checkDesubChildren_cons_of d225_ok d221_l3_ok
private def d226 : DesubTree := (DG 0 0)
private theorem d226_ok : checkDesubTree certSigmaS1Tbl h214_st ((A0.setP 0 1).setS 1 1) d226 = true := rfl
private def d221_l1 : List DesubTree := d226 :: d221_l2
private theorem d221_l1_ok : checkDesubChildren certSigmaS1Tbl h214_st (A0.setP 0 1) 1 T 1 d221_l1 = true := checkDesubChildren_cons_of d226_ok d221_l2_ok
private def d227 : DesubTree := (DG 0 0)
private theorem d227_ok : checkDesubTree certSigmaS1Tbl h214_st ((A0.setP 0 1).setS 1 0) d227 = true := rfl
private def d221_l0 : List DesubTree := d227 :: d221_l1
private theorem d221_l0_ok : checkDesubChildren certSigmaS1Tbl h214_st (A0.setP 0 1) 1 T 0 d221_l0 = true := checkDesubChildren_cons_of d227_ok d221_l1_ok
private def d221 : DesubTree := BS 1 d221_l0
private theorem d221_ok : checkDesubTree certSigmaS1Tbl h214_st (A0.setP 0 1) d221 = true := checkDesubTree_branchS_of rfl d221_l0_ok
private def d215_l1 : List DesubTree := d221 :: d215_l2
private theorem d215_l1_ok : checkDesubChildren certSigmaS1Tbl h214_st A0 0 F 1 d215_l1 = true := checkDesubChildren_cons_of d221_ok d215_l2_ok
private def d228_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d228_tl_ok : checkDesubChildren certSigmaS1Tbl h214_st (A0.setP 0 0) 1 T 4 d228_tl = true := rfl
private def d229 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d229_ok : checkDesubTree certSigmaS1Tbl h214_st ((A0.setP 0 0).setS 1 3) d229 = true := rfl
private def d228_l3 : List DesubTree := d229 :: d228_tl
private theorem d228_l3_ok : checkDesubChildren certSigmaS1Tbl h214_st (A0.setP 0 0) 1 T 3 d228_l3 = true := checkDesubChildren_cons_of d229_ok d228_tl_ok
private def d230 : DesubTree := (DG 0 0)
private theorem d230_ok : checkDesubTree certSigmaS1Tbl h214_st ((A0.setP 0 0).setS 1 2) d230 = true := rfl
private def d228_l2 : List DesubTree := d230 :: d228_l3
private theorem d228_l2_ok : checkDesubChildren certSigmaS1Tbl h214_st (A0.setP 0 0) 1 T 2 d228_l2 = true := checkDesubChildren_cons_of d230_ok d228_l3_ok
private def d231 : DesubTree := (DG 0 0)
private theorem d231_ok : checkDesubTree certSigmaS1Tbl h214_st ((A0.setP 0 0).setS 1 1) d231 = true := rfl
private def d228_l1 : List DesubTree := d231 :: d228_l2
private theorem d228_l1_ok : checkDesubChildren certSigmaS1Tbl h214_st (A0.setP 0 0) 1 T 1 d228_l1 = true := checkDesubChildren_cons_of d231_ok d228_l2_ok
private def d232 : DesubTree := (DG 0 0)
private theorem d232_ok : checkDesubTree certSigmaS1Tbl h214_st ((A0.setP 0 0).setS 1 0) d232 = true := rfl
private def d228_l0 : List DesubTree := d232 :: d228_l1
private theorem d228_l0_ok : checkDesubChildren certSigmaS1Tbl h214_st (A0.setP 0 0) 1 T 0 d228_l0 = true := checkDesubChildren_cons_of d232_ok d228_l1_ok
private def d228 : DesubTree := BS 1 d228_l0
private theorem d228_ok : checkDesubTree certSigmaS1Tbl h214_st (A0.setP 0 0) d228 = true := checkDesubTree_branchS_of rfl d228_l0_ok
private def d215_l0 : List DesubTree := d228 :: d215_l1
private theorem d215_l0_ok : checkDesubChildren certSigmaS1Tbl h214_st A0 0 F 0 d215_l0 = true := checkDesubChildren_cons_of d228_ok d215_l1_ok
private def d215 : DesubTree := BP 0 d215_l0
private theorem d215_ok : checkDesubTree certSigmaS1Tbl h214_st A0 d215 = true := checkDesubTree_branchP_of rfl d215_l0_ok
private def h214 : HereWit := HD d215
private theorem h214_ok : checkHereWit certSigmaS1Tbl st_2037 3 [T,T,F,F,T,F,F,T,T,F] h214 = true := checkHereWit_deadDesub_of (st' := h214_st) rfl d215_ok
private def h234_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,T,F,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,T,F,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,T,F,F,T,F,F,T,T,F,F]] [] [F])] 7)
private def d235_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d235_tl_ok : checkDesubChildren certSigmaS1Tbl h234_st A0 0 F 7 d235_tl = true := rfl
private def d236 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d236_ok : checkDesubTree certSigmaS1Tbl h234_st (A0.setP 0 6) d236 = true := rfl
private def d235_l6 : List DesubTree := d236 :: d235_tl
private theorem d235_l6_ok : checkDesubChildren certSigmaS1Tbl h234_st A0 0 F 6 d235_l6 = true := checkDesubChildren_cons_of d236_ok d235_tl_ok
private def d237 : DesubTree := (DR 0)
private theorem d237_ok : checkDesubTree certSigmaS1Tbl h234_st (A0.setP 0 5) d237 = true := rfl
private def d235_l5 : List DesubTree := d237 :: d235_l6
private theorem d235_l5_ok : checkDesubChildren certSigmaS1Tbl h234_st A0 0 F 5 d235_l5 = true := checkDesubChildren_cons_of d237_ok d235_l6_ok
private def d238 : DesubTree := (DR 0)
private theorem d238_ok : checkDesubTree certSigmaS1Tbl h234_st (A0.setP 0 4) d238 = true := rfl
private def d235_l4 : List DesubTree := d238 :: d235_l5
private theorem d235_l4_ok : checkDesubChildren certSigmaS1Tbl h234_st A0 0 F 4 d235_l4 = true := checkDesubChildren_cons_of d238_ok d235_l5_ok
private def d239 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d239_ok : checkDesubTree certSigmaS1Tbl h234_st (A0.setP 0 3) d239 = true := rfl
private def d235_l3 : List DesubTree := d239 :: d235_l4
private theorem d235_l3_ok : checkDesubChildren certSigmaS1Tbl h234_st A0 0 F 3 d235_l3 = true := checkDesubChildren_cons_of d239_ok d235_l4_ok
private def d240 : DesubTree := (DR 0)
private theorem d240_ok : checkDesubTree certSigmaS1Tbl h234_st (A0.setP 0 2) d240 = true := rfl
private def d235_l2 : List DesubTree := d240 :: d235_l3
private theorem d235_l2_ok : checkDesubChildren certSigmaS1Tbl h234_st A0 0 F 2 d235_l2 = true := checkDesubChildren_cons_of d240_ok d235_l3_ok
private def d241_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d241_tl_ok : checkDesubChildren certSigmaS1Tbl h234_st (A0.setP 0 1) 1 T 6 d241_tl = true := rfl
private def d242 : DesubTree := (DG 0 0)
private theorem d242_ok : checkDesubTree certSigmaS1Tbl h234_st ((A0.setP 0 1).setS 1 5) d242 = true := rfl
private def d241_l5 : List DesubTree := d242 :: d241_tl
private theorem d241_l5_ok : checkDesubChildren certSigmaS1Tbl h234_st (A0.setP 0 1) 1 T 5 d241_l5 = true := checkDesubChildren_cons_of d242_ok d241_tl_ok
private def d243 : DesubTree := (DG 0 0)
private theorem d243_ok : checkDesubTree certSigmaS1Tbl h234_st ((A0.setP 0 1).setS 1 4) d243 = true := rfl
private def d241_l4 : List DesubTree := d243 :: d241_l5
private theorem d241_l4_ok : checkDesubChildren certSigmaS1Tbl h234_st (A0.setP 0 1) 1 T 4 d241_l4 = true := checkDesubChildren_cons_of d243_ok d241_l5_ok
private def d244 : DesubTree := (DG 0 0)
private theorem d244_ok : checkDesubTree certSigmaS1Tbl h234_st ((A0.setP 0 1).setS 1 3) d244 = true := rfl
private def d241_l3 : List DesubTree := d244 :: d241_l4
private theorem d241_l3_ok : checkDesubChildren certSigmaS1Tbl h234_st (A0.setP 0 1) 1 T 3 d241_l3 = true := checkDesubChildren_cons_of d244_ok d241_l4_ok
private def d245 : DesubTree := (DG 0 0)
private theorem d245_ok : checkDesubTree certSigmaS1Tbl h234_st ((A0.setP 0 1).setS 1 2) d245 = true := rfl
private def d241_l2 : List DesubTree := d245 :: d241_l3
private theorem d241_l2_ok : checkDesubChildren certSigmaS1Tbl h234_st (A0.setP 0 1) 1 T 2 d241_l2 = true := checkDesubChildren_cons_of d245_ok d241_l3_ok
private def d246 : DesubTree := (DG 0 0)
private theorem d246_ok : checkDesubTree certSigmaS1Tbl h234_st ((A0.setP 0 1).setS 1 1) d246 = true := rfl
private def d241_l1 : List DesubTree := d246 :: d241_l2
private theorem d241_l1_ok : checkDesubChildren certSigmaS1Tbl h234_st (A0.setP 0 1) 1 T 1 d241_l1 = true := checkDesubChildren_cons_of d246_ok d241_l2_ok
private def d247 : DesubTree := (DG 0 0)
private theorem d247_ok : checkDesubTree certSigmaS1Tbl h234_st ((A0.setP 0 1).setS 1 0) d247 = true := rfl
private def d241_l0 : List DesubTree := d247 :: d241_l1
private theorem d241_l0_ok : checkDesubChildren certSigmaS1Tbl h234_st (A0.setP 0 1) 1 T 0 d241_l0 = true := checkDesubChildren_cons_of d247_ok d241_l1_ok
private def d241 : DesubTree := BS 1 d241_l0
private theorem d241_ok : checkDesubTree certSigmaS1Tbl h234_st (A0.setP 0 1) d241 = true := checkDesubTree_branchS_of rfl d241_l0_ok
private def d235_l1 : List DesubTree := d241 :: d235_l2
private theorem d235_l1_ok : checkDesubChildren certSigmaS1Tbl h234_st A0 0 F 1 d235_l1 = true := checkDesubChildren_cons_of d241_ok d235_l2_ok
private def d248_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d248_tl_ok : checkDesubChildren certSigmaS1Tbl h234_st (A0.setP 0 0) 1 T 4 d248_tl = true := rfl
private def d249 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d249_ok : checkDesubTree certSigmaS1Tbl h234_st ((A0.setP 0 0).setS 1 3) d249 = true := rfl
private def d248_l3 : List DesubTree := d249 :: d248_tl
private theorem d248_l3_ok : checkDesubChildren certSigmaS1Tbl h234_st (A0.setP 0 0) 1 T 3 d248_l3 = true := checkDesubChildren_cons_of d249_ok d248_tl_ok
private def d250 : DesubTree := (DG 0 0)
private theorem d250_ok : checkDesubTree certSigmaS1Tbl h234_st ((A0.setP 0 0).setS 1 2) d250 = true := rfl
private def d248_l2 : List DesubTree := d250 :: d248_l3
private theorem d248_l2_ok : checkDesubChildren certSigmaS1Tbl h234_st (A0.setP 0 0) 1 T 2 d248_l2 = true := checkDesubChildren_cons_of d250_ok d248_l3_ok
private def d251 : DesubTree := (DG 0 0)
private theorem d251_ok : checkDesubTree certSigmaS1Tbl h234_st ((A0.setP 0 0).setS 1 1) d251 = true := rfl
private def d248_l1 : List DesubTree := d251 :: d248_l2
private theorem d248_l1_ok : checkDesubChildren certSigmaS1Tbl h234_st (A0.setP 0 0) 1 T 1 d248_l1 = true := checkDesubChildren_cons_of d251_ok d248_l2_ok
private def d252 : DesubTree := (DG 0 0)
private theorem d252_ok : checkDesubTree certSigmaS1Tbl h234_st ((A0.setP 0 0).setS 1 0) d252 = true := rfl
private def d248_l0 : List DesubTree := d252 :: d248_l1
private theorem d248_l0_ok : checkDesubChildren certSigmaS1Tbl h234_st (A0.setP 0 0) 1 T 0 d248_l0 = true := checkDesubChildren_cons_of d252_ok d248_l1_ok
private def d248 : DesubTree := BS 1 d248_l0
private theorem d248_ok : checkDesubTree certSigmaS1Tbl h234_st (A0.setP 0 0) d248 = true := checkDesubTree_branchS_of rfl d248_l0_ok
private def d235_l0 : List DesubTree := d248 :: d235_l1
private theorem d235_l0_ok : checkDesubChildren certSigmaS1Tbl h234_st A0 0 F 0 d235_l0 = true := checkDesubChildren_cons_of d248_ok d235_l1_ok
private def d235 : DesubTree := BP 0 d235_l0
private theorem d235_ok : checkDesubTree certSigmaS1Tbl h234_st A0 d235 = true := checkDesubTree_branchP_of rfl d235_l0_ok
private def h234 : HereWit := HD d235
private theorem h234_ok : checkHereWit certSigmaS1Tbl st_2037 3 [F,T,T,F,F,T,F,F,T,T,F] h234 = true := checkHereWit_deadDesub_of (st' := h234_st) rfl d235_ok
private def t253 : ShortTree := (SL (DF 2))
private theorem t253_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,F,T,T,F,F,T,F,F,T,T,F] t253 = true := rfl
private def t254 : ShortTree := PF
private theorem t254_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,F,T,T,F,F,T,F,F,T,T,F] t254 = true := rfl
private def t233 : ShortTree := SN (some h234) t253 t254
private theorem t233_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,T,T,F,F,T,F,F,T,T,F] t233 = true := checkShortTree_node_of h234_ok t253_ok t254_ok
private def t255 : ShortTree := PF
private theorem t255_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,T,T,F,F,T,F,F,T,T,F] t255 = true := rfl
private def t213 : ShortTree := SN (some h214) t233 t255
private theorem t213_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,T,F,F,T,F,F,T,T,F] t213 = true := checkShortTree_node_of h214_ok t233_ok t255_ok
private def t210 : ShortTree := SN (some h211) t212 t213
private theorem t210_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,F,F,T,F,F,T,T,F] t210 = true := checkShortTree_node_of h211_ok t212_ok t213_ok
private def t207 : ShortTree := SN (some h208) t209 t210
private theorem t207_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,F,T,F,F,T,T,F] t207 = true := checkShortTree_node_of h208_ok t209_ok t210_ok
private def t256 : ShortTree := PF
private theorem t256_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,F,T,F,F,T,T,F] t256 = true := rfl
private def t187 : ShortTree := SN (some h188) t207 t256
private theorem t187_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,T,F,F,T,T,F] t187 = true := checkShortTree_node_of h188_ok t207_ok t256_ok
private def h258_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,T,F,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,T,F,F]] [] [F])] 7)
private def d259_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d259_tl_ok : checkDesubChildren certSigmaS1Tbl h258_st A0 0 F 7 d259_tl = true := rfl
private def d260 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d260_ok : checkDesubTree certSigmaS1Tbl h258_st (A0.setP 0 6) d260 = true := rfl
private def d259_l6 : List DesubTree := d260 :: d259_tl
private theorem d259_l6_ok : checkDesubChildren certSigmaS1Tbl h258_st A0 0 F 6 d259_l6 = true := checkDesubChildren_cons_of d260_ok d259_tl_ok
private def d261 : DesubTree := (DR 0)
private theorem d261_ok : checkDesubTree certSigmaS1Tbl h258_st (A0.setP 0 5) d261 = true := rfl
private def d259_l5 : List DesubTree := d261 :: d259_l6
private theorem d259_l5_ok : checkDesubChildren certSigmaS1Tbl h258_st A0 0 F 5 d259_l5 = true := checkDesubChildren_cons_of d261_ok d259_l6_ok
private def d262 : DesubTree := (DR 0)
private theorem d262_ok : checkDesubTree certSigmaS1Tbl h258_st (A0.setP 0 4) d262 = true := rfl
private def d259_l4 : List DesubTree := d262 :: d259_l5
private theorem d259_l4_ok : checkDesubChildren certSigmaS1Tbl h258_st A0 0 F 4 d259_l4 = true := checkDesubChildren_cons_of d262_ok d259_l5_ok
private def d263 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d263_ok : checkDesubTree certSigmaS1Tbl h258_st (A0.setP 0 3) d263 = true := rfl
private def d259_l3 : List DesubTree := d263 :: d259_l4
private theorem d259_l3_ok : checkDesubChildren certSigmaS1Tbl h258_st A0 0 F 3 d259_l3 = true := checkDesubChildren_cons_of d263_ok d259_l4_ok
private def d264 : DesubTree := (DR 0)
private theorem d264_ok : checkDesubTree certSigmaS1Tbl h258_st (A0.setP 0 2) d264 = true := rfl
private def d259_l2 : List DesubTree := d264 :: d259_l3
private theorem d259_l2_ok : checkDesubChildren certSigmaS1Tbl h258_st A0 0 F 2 d259_l2 = true := checkDesubChildren_cons_of d264_ok d259_l3_ok
private def d265_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d265_tl_ok : checkDesubChildren certSigmaS1Tbl h258_st (A0.setP 0 1) 1 T 6 d265_tl = true := rfl
private def d266 : DesubTree := (DG 0 0)
private theorem d266_ok : checkDesubTree certSigmaS1Tbl h258_st ((A0.setP 0 1).setS 1 5) d266 = true := rfl
private def d265_l5 : List DesubTree := d266 :: d265_tl
private theorem d265_l5_ok : checkDesubChildren certSigmaS1Tbl h258_st (A0.setP 0 1) 1 T 5 d265_l5 = true := checkDesubChildren_cons_of d266_ok d265_tl_ok
private def d267 : DesubTree := (DG 0 0)
private theorem d267_ok : checkDesubTree certSigmaS1Tbl h258_st ((A0.setP 0 1).setS 1 4) d267 = true := rfl
private def d265_l4 : List DesubTree := d267 :: d265_l5
private theorem d265_l4_ok : checkDesubChildren certSigmaS1Tbl h258_st (A0.setP 0 1) 1 T 4 d265_l4 = true := checkDesubChildren_cons_of d267_ok d265_l5_ok
private def d268 : DesubTree := (DG 0 0)
private theorem d268_ok : checkDesubTree certSigmaS1Tbl h258_st ((A0.setP 0 1).setS 1 3) d268 = true := rfl
private def d265_l3 : List DesubTree := d268 :: d265_l4
private theorem d265_l3_ok : checkDesubChildren certSigmaS1Tbl h258_st (A0.setP 0 1) 1 T 3 d265_l3 = true := checkDesubChildren_cons_of d268_ok d265_l4_ok
private def d269 : DesubTree := (DG 0 0)
private theorem d269_ok : checkDesubTree certSigmaS1Tbl h258_st ((A0.setP 0 1).setS 1 2) d269 = true := rfl
private def d265_l2 : List DesubTree := d269 :: d265_l3
private theorem d265_l2_ok : checkDesubChildren certSigmaS1Tbl h258_st (A0.setP 0 1) 1 T 2 d265_l2 = true := checkDesubChildren_cons_of d269_ok d265_l3_ok
private def d270 : DesubTree := (DG 0 0)
private theorem d270_ok : checkDesubTree certSigmaS1Tbl h258_st ((A0.setP 0 1).setS 1 1) d270 = true := rfl
private def d265_l1 : List DesubTree := d270 :: d265_l2
private theorem d265_l1_ok : checkDesubChildren certSigmaS1Tbl h258_st (A0.setP 0 1) 1 T 1 d265_l1 = true := checkDesubChildren_cons_of d270_ok d265_l2_ok
private def d271 : DesubTree := (DG 0 0)
private theorem d271_ok : checkDesubTree certSigmaS1Tbl h258_st ((A0.setP 0 1).setS 1 0) d271 = true := rfl
private def d265_l0 : List DesubTree := d271 :: d265_l1
private theorem d265_l0_ok : checkDesubChildren certSigmaS1Tbl h258_st (A0.setP 0 1) 1 T 0 d265_l0 = true := checkDesubChildren_cons_of d271_ok d265_l1_ok
private def d265 : DesubTree := BS 1 d265_l0
private theorem d265_ok : checkDesubTree certSigmaS1Tbl h258_st (A0.setP 0 1) d265 = true := checkDesubTree_branchS_of rfl d265_l0_ok
private def d259_l1 : List DesubTree := d265 :: d259_l2
private theorem d259_l1_ok : checkDesubChildren certSigmaS1Tbl h258_st A0 0 F 1 d259_l1 = true := checkDesubChildren_cons_of d265_ok d259_l2_ok
private def d272_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d272_tl_ok : checkDesubChildren certSigmaS1Tbl h258_st (A0.setP 0 0) 1 T 4 d272_tl = true := rfl
private def d273 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d273_ok : checkDesubTree certSigmaS1Tbl h258_st ((A0.setP 0 0).setS 1 3) d273 = true := rfl
private def d272_l3 : List DesubTree := d273 :: d272_tl
private theorem d272_l3_ok : checkDesubChildren certSigmaS1Tbl h258_st (A0.setP 0 0) 1 T 3 d272_l3 = true := checkDesubChildren_cons_of d273_ok d272_tl_ok
private def d274 : DesubTree := (DG 0 0)
private theorem d274_ok : checkDesubTree certSigmaS1Tbl h258_st ((A0.setP 0 0).setS 1 2) d274 = true := rfl
private def d272_l2 : List DesubTree := d274 :: d272_l3
private theorem d272_l2_ok : checkDesubChildren certSigmaS1Tbl h258_st (A0.setP 0 0) 1 T 2 d272_l2 = true := checkDesubChildren_cons_of d274_ok d272_l3_ok
private def d275 : DesubTree := (DG 0 0)
private theorem d275_ok : checkDesubTree certSigmaS1Tbl h258_st ((A0.setP 0 0).setS 1 1) d275 = true := rfl
private def d272_l1 : List DesubTree := d275 :: d272_l2
private theorem d272_l1_ok : checkDesubChildren certSigmaS1Tbl h258_st (A0.setP 0 0) 1 T 1 d272_l1 = true := checkDesubChildren_cons_of d275_ok d272_l2_ok
private def d276 : DesubTree := (DG 0 0)
private theorem d276_ok : checkDesubTree certSigmaS1Tbl h258_st ((A0.setP 0 0).setS 1 0) d276 = true := rfl
private def d272_l0 : List DesubTree := d276 :: d272_l1
private theorem d272_l0_ok : checkDesubChildren certSigmaS1Tbl h258_st (A0.setP 0 0) 1 T 0 d272_l0 = true := checkDesubChildren_cons_of d276_ok d272_l1_ok
private def d272 : DesubTree := BS 1 d272_l0
private theorem d272_ok : checkDesubTree certSigmaS1Tbl h258_st (A0.setP 0 0) d272 = true := checkDesubTree_branchS_of rfl d272_l0_ok
private def d259_l0 : List DesubTree := d272 :: d259_l1
private theorem d259_l0_ok : checkDesubChildren certSigmaS1Tbl h258_st A0 0 F 0 d259_l0 = true := checkDesubChildren_cons_of d272_ok d259_l1_ok
private def d259 : DesubTree := BP 0 d259_l0
private theorem d259_ok : checkDesubTree certSigmaS1Tbl h258_st A0 d259 = true := checkDesubTree_branchP_of rfl d259_l0_ok
private def h258 : HereWit := HD d259
private theorem h258_ok : checkHereWit certSigmaS1Tbl st_2037 3 [T,T,F,F,T,T,F] h258 = true := checkHereWit_deadDesub_of (st' := h258_st) rfl d259_ok
private def h278 : HereWit := (DF 2)
private theorem h278_ok : checkHereWit certSigmaS1Tbl st_2037 3 [F,T,T,F,F,T,T,F] h278 = true := rfl
private def t279 : ShortTree := PF
private theorem t279_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,F,T,T,F,F,T,T,F] t279 = true := rfl
private def h281_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,T,T,F,F,T,T,F,F]] [] [F])] 7)
private def d282_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d282_tl_ok : checkDesubChildren certSigmaS1Tbl h281_st A0 0 F 7 d282_tl = true := rfl
private def d283 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d283_ok : checkDesubTree certSigmaS1Tbl h281_st (A0.setP 0 6) d283 = true := rfl
private def d282_l6 : List DesubTree := d283 :: d282_tl
private theorem d282_l6_ok : checkDesubChildren certSigmaS1Tbl h281_st A0 0 F 6 d282_l6 = true := checkDesubChildren_cons_of d283_ok d282_tl_ok
private def d284 : DesubTree := (DR 0)
private theorem d284_ok : checkDesubTree certSigmaS1Tbl h281_st (A0.setP 0 5) d284 = true := rfl
private def d282_l5 : List DesubTree := d284 :: d282_l6
private theorem d282_l5_ok : checkDesubChildren certSigmaS1Tbl h281_st A0 0 F 5 d282_l5 = true := checkDesubChildren_cons_of d284_ok d282_l6_ok
private def d285 : DesubTree := (DR 0)
private theorem d285_ok : checkDesubTree certSigmaS1Tbl h281_st (A0.setP 0 4) d285 = true := rfl
private def d282_l4 : List DesubTree := d285 :: d282_l5
private theorem d282_l4_ok : checkDesubChildren certSigmaS1Tbl h281_st A0 0 F 4 d282_l4 = true := checkDesubChildren_cons_of d285_ok d282_l5_ok
private def d286 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d286_ok : checkDesubTree certSigmaS1Tbl h281_st (A0.setP 0 3) d286 = true := rfl
private def d282_l3 : List DesubTree := d286 :: d282_l4
private theorem d282_l3_ok : checkDesubChildren certSigmaS1Tbl h281_st A0 0 F 3 d282_l3 = true := checkDesubChildren_cons_of d286_ok d282_l4_ok
private def d287 : DesubTree := (DR 0)
private theorem d287_ok : checkDesubTree certSigmaS1Tbl h281_st (A0.setP 0 2) d287 = true := rfl
private def d282_l2 : List DesubTree := d287 :: d282_l3
private theorem d282_l2_ok : checkDesubChildren certSigmaS1Tbl h281_st A0 0 F 2 d282_l2 = true := checkDesubChildren_cons_of d287_ok d282_l3_ok
private def d288_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d288_tl_ok : checkDesubChildren certSigmaS1Tbl h281_st (A0.setP 0 1) 1 T 6 d288_tl = true := rfl
private def d289 : DesubTree := (DG 0 0)
private theorem d289_ok : checkDesubTree certSigmaS1Tbl h281_st ((A0.setP 0 1).setS 1 5) d289 = true := rfl
private def d288_l5 : List DesubTree := d289 :: d288_tl
private theorem d288_l5_ok : checkDesubChildren certSigmaS1Tbl h281_st (A0.setP 0 1) 1 T 5 d288_l5 = true := checkDesubChildren_cons_of d289_ok d288_tl_ok
private def d290 : DesubTree := (DG 0 0)
private theorem d290_ok : checkDesubTree certSigmaS1Tbl h281_st ((A0.setP 0 1).setS 1 4) d290 = true := rfl
private def d288_l4 : List DesubTree := d290 :: d288_l5
private theorem d288_l4_ok : checkDesubChildren certSigmaS1Tbl h281_st (A0.setP 0 1) 1 T 4 d288_l4 = true := checkDesubChildren_cons_of d290_ok d288_l5_ok
private def d291 : DesubTree := (DG 0 0)
private theorem d291_ok : checkDesubTree certSigmaS1Tbl h281_st ((A0.setP 0 1).setS 1 3) d291 = true := rfl
private def d288_l3 : List DesubTree := d291 :: d288_l4
private theorem d288_l3_ok : checkDesubChildren certSigmaS1Tbl h281_st (A0.setP 0 1) 1 T 3 d288_l3 = true := checkDesubChildren_cons_of d291_ok d288_l4_ok
private def d292 : DesubTree := (DG 0 0)
private theorem d292_ok : checkDesubTree certSigmaS1Tbl h281_st ((A0.setP 0 1).setS 1 2) d292 = true := rfl
private def d288_l2 : List DesubTree := d292 :: d288_l3
private theorem d288_l2_ok : checkDesubChildren certSigmaS1Tbl h281_st (A0.setP 0 1) 1 T 2 d288_l2 = true := checkDesubChildren_cons_of d292_ok d288_l3_ok
private def d293 : DesubTree := (DG 0 0)
private theorem d293_ok : checkDesubTree certSigmaS1Tbl h281_st ((A0.setP 0 1).setS 1 1) d293 = true := rfl
private def d288_l1 : List DesubTree := d293 :: d288_l2
private theorem d288_l1_ok : checkDesubChildren certSigmaS1Tbl h281_st (A0.setP 0 1) 1 T 1 d288_l1 = true := checkDesubChildren_cons_of d293_ok d288_l2_ok
private def d294 : DesubTree := (DG 0 0)
private theorem d294_ok : checkDesubTree certSigmaS1Tbl h281_st ((A0.setP 0 1).setS 1 0) d294 = true := rfl
private def d288_l0 : List DesubTree := d294 :: d288_l1
private theorem d288_l0_ok : checkDesubChildren certSigmaS1Tbl h281_st (A0.setP 0 1) 1 T 0 d288_l0 = true := checkDesubChildren_cons_of d294_ok d288_l1_ok
private def d288 : DesubTree := BS 1 d288_l0
private theorem d288_ok : checkDesubTree certSigmaS1Tbl h281_st (A0.setP 0 1) d288 = true := checkDesubTree_branchS_of rfl d288_l0_ok
private def d282_l1 : List DesubTree := d288 :: d282_l2
private theorem d282_l1_ok : checkDesubChildren certSigmaS1Tbl h281_st A0 0 F 1 d282_l1 = true := checkDesubChildren_cons_of d288_ok d282_l2_ok
private def d295_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d295_tl_ok : checkDesubChildren certSigmaS1Tbl h281_st (A0.setP 0 0) 1 T 4 d295_tl = true := rfl
private def d296 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d296_ok : checkDesubTree certSigmaS1Tbl h281_st ((A0.setP 0 0).setS 1 3) d296 = true := rfl
private def d295_l3 : List DesubTree := d296 :: d295_tl
private theorem d295_l3_ok : checkDesubChildren certSigmaS1Tbl h281_st (A0.setP 0 0) 1 T 3 d295_l3 = true := checkDesubChildren_cons_of d296_ok d295_tl_ok
private def d297 : DesubTree := (DG 0 0)
private theorem d297_ok : checkDesubTree certSigmaS1Tbl h281_st ((A0.setP 0 0).setS 1 2) d297 = true := rfl
private def d295_l2 : List DesubTree := d297 :: d295_l3
private theorem d295_l2_ok : checkDesubChildren certSigmaS1Tbl h281_st (A0.setP 0 0) 1 T 2 d295_l2 = true := checkDesubChildren_cons_of d297_ok d295_l3_ok
private def d298 : DesubTree := (DG 0 0)
private theorem d298_ok : checkDesubTree certSigmaS1Tbl h281_st ((A0.setP 0 0).setS 1 1) d298 = true := rfl
private def d295_l1 : List DesubTree := d298 :: d295_l2
private theorem d295_l1_ok : checkDesubChildren certSigmaS1Tbl h281_st (A0.setP 0 0) 1 T 1 d295_l1 = true := checkDesubChildren_cons_of d298_ok d295_l2_ok
private def d299 : DesubTree := (DG 0 0)
private theorem d299_ok : checkDesubTree certSigmaS1Tbl h281_st ((A0.setP 0 0).setS 1 0) d299 = true := rfl
private def d295_l0 : List DesubTree := d299 :: d295_l1
private theorem d295_l0_ok : checkDesubChildren certSigmaS1Tbl h281_st (A0.setP 0 0) 1 T 0 d295_l0 = true := checkDesubChildren_cons_of d299_ok d295_l1_ok
private def d295 : DesubTree := BS 1 d295_l0
private theorem d295_ok : checkDesubTree certSigmaS1Tbl h281_st (A0.setP 0 0) d295 = true := checkDesubTree_branchS_of rfl d295_l0_ok
private def d282_l0 : List DesubTree := d295 :: d282_l1
private theorem d282_l0_ok : checkDesubChildren certSigmaS1Tbl h281_st A0 0 F 0 d282_l0 = true := checkDesubChildren_cons_of d295_ok d282_l1_ok
private def d282 : DesubTree := BP 0 d282_l0
private theorem d282_ok : checkDesubTree certSigmaS1Tbl h281_st A0 d282 = true := checkDesubTree_branchP_of rfl d282_l0_ok
private def h281 : HereWit := HD d282
private theorem h281_ok : checkHereWit certSigmaS1Tbl st_2037 3 [T,F,T,T,F,F,T,T,F] h281 = true := checkHereWit_deadDesub_of (st' := h281_st) rfl d282_ok
private def h301_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,T,T,F,F,T,T,F,F]] [] [F])] 7)
private def d302_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d302_tl_ok : checkDesubChildren certSigmaS1Tbl h301_st A0 0 F 7 d302_tl = true := rfl
private def d303 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d303_ok : checkDesubTree certSigmaS1Tbl h301_st (A0.setP 0 6) d303 = true := rfl
private def d302_l6 : List DesubTree := d303 :: d302_tl
private theorem d302_l6_ok : checkDesubChildren certSigmaS1Tbl h301_st A0 0 F 6 d302_l6 = true := checkDesubChildren_cons_of d303_ok d302_tl_ok
private def d304 : DesubTree := (DR 0)
private theorem d304_ok : checkDesubTree certSigmaS1Tbl h301_st (A0.setP 0 5) d304 = true := rfl
private def d302_l5 : List DesubTree := d304 :: d302_l6
private theorem d302_l5_ok : checkDesubChildren certSigmaS1Tbl h301_st A0 0 F 5 d302_l5 = true := checkDesubChildren_cons_of d304_ok d302_l6_ok
private def d305 : DesubTree := (DR 0)
private theorem d305_ok : checkDesubTree certSigmaS1Tbl h301_st (A0.setP 0 4) d305 = true := rfl
private def d302_l4 : List DesubTree := d305 :: d302_l5
private theorem d302_l4_ok : checkDesubChildren certSigmaS1Tbl h301_st A0 0 F 4 d302_l4 = true := checkDesubChildren_cons_of d305_ok d302_l5_ok
private def d306 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d306_ok : checkDesubTree certSigmaS1Tbl h301_st (A0.setP 0 3) d306 = true := rfl
private def d302_l3 : List DesubTree := d306 :: d302_l4
private theorem d302_l3_ok : checkDesubChildren certSigmaS1Tbl h301_st A0 0 F 3 d302_l3 = true := checkDesubChildren_cons_of d306_ok d302_l4_ok
private def d307 : DesubTree := (DR 0)
private theorem d307_ok : checkDesubTree certSigmaS1Tbl h301_st (A0.setP 0 2) d307 = true := rfl
private def d302_l2 : List DesubTree := d307 :: d302_l3
private theorem d302_l2_ok : checkDesubChildren certSigmaS1Tbl h301_st A0 0 F 2 d302_l2 = true := checkDesubChildren_cons_of d307_ok d302_l3_ok
private def d308_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d308_tl_ok : checkDesubChildren certSigmaS1Tbl h301_st (A0.setP 0 1) 1 T 6 d308_tl = true := rfl
private def d309 : DesubTree := (DG 0 0)
private theorem d309_ok : checkDesubTree certSigmaS1Tbl h301_st ((A0.setP 0 1).setS 1 5) d309 = true := rfl
private def d308_l5 : List DesubTree := d309 :: d308_tl
private theorem d308_l5_ok : checkDesubChildren certSigmaS1Tbl h301_st (A0.setP 0 1) 1 T 5 d308_l5 = true := checkDesubChildren_cons_of d309_ok d308_tl_ok
private def d310 : DesubTree := (DG 0 0)
private theorem d310_ok : checkDesubTree certSigmaS1Tbl h301_st ((A0.setP 0 1).setS 1 4) d310 = true := rfl
private def d308_l4 : List DesubTree := d310 :: d308_l5
private theorem d308_l4_ok : checkDesubChildren certSigmaS1Tbl h301_st (A0.setP 0 1) 1 T 4 d308_l4 = true := checkDesubChildren_cons_of d310_ok d308_l5_ok
private def d311 : DesubTree := (DG 0 0)
private theorem d311_ok : checkDesubTree certSigmaS1Tbl h301_st ((A0.setP 0 1).setS 1 3) d311 = true := rfl
private def d308_l3 : List DesubTree := d311 :: d308_l4
private theorem d308_l3_ok : checkDesubChildren certSigmaS1Tbl h301_st (A0.setP 0 1) 1 T 3 d308_l3 = true := checkDesubChildren_cons_of d311_ok d308_l4_ok
private def d312 : DesubTree := (DG 0 0)
private theorem d312_ok : checkDesubTree certSigmaS1Tbl h301_st ((A0.setP 0 1).setS 1 2) d312 = true := rfl
private def d308_l2 : List DesubTree := d312 :: d308_l3
private theorem d308_l2_ok : checkDesubChildren certSigmaS1Tbl h301_st (A0.setP 0 1) 1 T 2 d308_l2 = true := checkDesubChildren_cons_of d312_ok d308_l3_ok
private def d313 : DesubTree := (DG 0 0)
private theorem d313_ok : checkDesubTree certSigmaS1Tbl h301_st ((A0.setP 0 1).setS 1 1) d313 = true := rfl
private def d308_l1 : List DesubTree := d313 :: d308_l2
private theorem d308_l1_ok : checkDesubChildren certSigmaS1Tbl h301_st (A0.setP 0 1) 1 T 1 d308_l1 = true := checkDesubChildren_cons_of d313_ok d308_l2_ok
private def d314 : DesubTree := (DG 0 0)
private theorem d314_ok : checkDesubTree certSigmaS1Tbl h301_st ((A0.setP 0 1).setS 1 0) d314 = true := rfl
private def d308_l0 : List DesubTree := d314 :: d308_l1
private theorem d308_l0_ok : checkDesubChildren certSigmaS1Tbl h301_st (A0.setP 0 1) 1 T 0 d308_l0 = true := checkDesubChildren_cons_of d314_ok d308_l1_ok
private def d308 : DesubTree := BS 1 d308_l0
private theorem d308_ok : checkDesubTree certSigmaS1Tbl h301_st (A0.setP 0 1) d308 = true := checkDesubTree_branchS_of rfl d308_l0_ok
private def d302_l1 : List DesubTree := d308 :: d302_l2
private theorem d302_l1_ok : checkDesubChildren certSigmaS1Tbl h301_st A0 0 F 1 d302_l1 = true := checkDesubChildren_cons_of d308_ok d302_l2_ok
private def d315_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d315_tl_ok : checkDesubChildren certSigmaS1Tbl h301_st (A0.setP 0 0) 1 T 4 d315_tl = true := rfl
private def d316 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d316_ok : checkDesubTree certSigmaS1Tbl h301_st ((A0.setP 0 0).setS 1 3) d316 = true := rfl
private def d315_l3 : List DesubTree := d316 :: d315_tl
private theorem d315_l3_ok : checkDesubChildren certSigmaS1Tbl h301_st (A0.setP 0 0) 1 T 3 d315_l3 = true := checkDesubChildren_cons_of d316_ok d315_tl_ok
private def d317 : DesubTree := (DG 0 0)
private theorem d317_ok : checkDesubTree certSigmaS1Tbl h301_st ((A0.setP 0 0).setS 1 2) d317 = true := rfl
private def d315_l2 : List DesubTree := d317 :: d315_l3
private theorem d315_l2_ok : checkDesubChildren certSigmaS1Tbl h301_st (A0.setP 0 0) 1 T 2 d315_l2 = true := checkDesubChildren_cons_of d317_ok d315_l3_ok
private def d318 : DesubTree := (DG 0 0)
private theorem d318_ok : checkDesubTree certSigmaS1Tbl h301_st ((A0.setP 0 0).setS 1 1) d318 = true := rfl
private def d315_l1 : List DesubTree := d318 :: d315_l2
private theorem d315_l1_ok : checkDesubChildren certSigmaS1Tbl h301_st (A0.setP 0 0) 1 T 1 d315_l1 = true := checkDesubChildren_cons_of d318_ok d315_l2_ok
private def d319 : DesubTree := (DG 0 0)
private theorem d319_ok : checkDesubTree certSigmaS1Tbl h301_st ((A0.setP 0 0).setS 1 0) d319 = true := rfl
private def d315_l0 : List DesubTree := d319 :: d315_l1
private theorem d315_l0_ok : checkDesubChildren certSigmaS1Tbl h301_st (A0.setP 0 0) 1 T 0 d315_l0 = true := checkDesubChildren_cons_of d319_ok d315_l1_ok
private def d315 : DesubTree := BS 1 d315_l0
private theorem d315_ok : checkDesubTree certSigmaS1Tbl h301_st (A0.setP 0 0) d315 = true := checkDesubTree_branchS_of rfl d315_l0_ok
private def d302_l0 : List DesubTree := d315 :: d302_l1
private theorem d302_l0_ok : checkDesubChildren certSigmaS1Tbl h301_st A0 0 F 0 d302_l0 = true := checkDesubChildren_cons_of d315_ok d302_l1_ok
private def d302 : DesubTree := BP 0 d302_l0
private theorem d302_ok : checkDesubTree certSigmaS1Tbl h301_st A0 d302 = true := checkDesubTree_branchP_of rfl d302_l0_ok
private def h301 : HereWit := HD d302
private theorem h301_ok : checkHereWit certSigmaS1Tbl st_2037 3 [F,T,F,T,T,F,F,T,T,F] h301 = true := checkHereWit_deadDesub_of (st' := h301_st) rfl d302_ok
private def t320 : ShortTree := (SN (some (DF 2)) PF (SL (HS (SW 2410 0 1 2 0 [2,0,1,3,5,4,6,7,8]))))
private theorem t320_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,F,T,F,T,T,F,F,T,T,F] t320 = true := rfl
private def t321 : ShortTree := PF
private theorem t321_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,F,T,F,T,T,F,F,T,T,F] t321 = true := rfl
private def t300 : ShortTree := SN (some h301) t320 t321
private theorem t300_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,T,F,T,T,F,F,T,T,F] t300 = true := checkShortTree_node_of h301_ok t320_ok t321_ok
private def t322 : ShortTree := PF
private theorem t322_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,T,F,T,T,F,F,T,T,F] t322 = true := rfl
private def t280 : ShortTree := SN (some h281) t300 t322
private theorem t280_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,F,T,T,F,F,T,T,F] t280 = true := checkShortTree_node_of h281_ok t300_ok t322_ok
private def t277 : ShortTree := SN (some h278) t279 t280
private theorem t277_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,T,T,F,F,T,T,F] t277 = true := checkShortTree_node_of h278_ok t279_ok t280_ok
private def t323 : ShortTree := PF
private theorem t323_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,T,T,F,F,T,T,F] t323 = true := rfl
private def t257 : ShortTree := SN (some h258) t277 t323
private theorem t257_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,T,F,F,T,T,F] t257 = true := checkShortTree_node_of h258_ok t277_ok t323_ok
private def t185 : ShortTree := SN (some h186) t187 t257
private theorem t185_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,F,F,T,T,F] t185 = true := checkShortTree_node_of h186_ok t187_ok t257_ok
private def t182 : ShortTree := SN (some h183) t184 t185
private theorem t182_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,F,T,T,F] t182 = true := checkShortTree_node_of h183_ok t184_ok t185_ok
private def h325 : HereWit := (HS (SW 2411 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h325_ok : checkHereWit certSigmaS1Tbl st_2037 3 [T,F,T,T,F] h325 = true := rfl
private def h327_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,F,T,T,F,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,T,T,F,F]] [] [F])] 7)
private def d328_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d328_tl_ok : checkDesubChildren certSigmaS1Tbl h327_st A0 0 F 7 d328_tl = true := rfl
private def d329 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d329_ok : checkDesubTree certSigmaS1Tbl h327_st (A0.setP 0 6) d329 = true := rfl
private def d328_l6 : List DesubTree := d329 :: d328_tl
private theorem d328_l6_ok : checkDesubChildren certSigmaS1Tbl h327_st A0 0 F 6 d328_l6 = true := checkDesubChildren_cons_of d329_ok d328_tl_ok
private def d330 : DesubTree := (DR 0)
private theorem d330_ok : checkDesubTree certSigmaS1Tbl h327_st (A0.setP 0 5) d330 = true := rfl
private def d328_l5 : List DesubTree := d330 :: d328_l6
private theorem d328_l5_ok : checkDesubChildren certSigmaS1Tbl h327_st A0 0 F 5 d328_l5 = true := checkDesubChildren_cons_of d330_ok d328_l6_ok
private def d331 : DesubTree := (DR 0)
private theorem d331_ok : checkDesubTree certSigmaS1Tbl h327_st (A0.setP 0 4) d331 = true := rfl
private def d328_l4 : List DesubTree := d331 :: d328_l5
private theorem d328_l4_ok : checkDesubChildren certSigmaS1Tbl h327_st A0 0 F 4 d328_l4 = true := checkDesubChildren_cons_of d331_ok d328_l5_ok
private def d332 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d332_ok : checkDesubTree certSigmaS1Tbl h327_st (A0.setP 0 3) d332 = true := rfl
private def d328_l3 : List DesubTree := d332 :: d328_l4
private theorem d328_l3_ok : checkDesubChildren certSigmaS1Tbl h327_st A0 0 F 3 d328_l3 = true := checkDesubChildren_cons_of d332_ok d328_l4_ok
private def d333 : DesubTree := (DR 0)
private theorem d333_ok : checkDesubTree certSigmaS1Tbl h327_st (A0.setP 0 2) d333 = true := rfl
private def d328_l2 : List DesubTree := d333 :: d328_l3
private theorem d328_l2_ok : checkDesubChildren certSigmaS1Tbl h327_st A0 0 F 2 d328_l2 = true := checkDesubChildren_cons_of d333_ok d328_l3_ok
private def d334_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d334_tl_ok : checkDesubChildren certSigmaS1Tbl h327_st (A0.setP 0 1) 1 T 6 d334_tl = true := rfl
private def d335 : DesubTree := (DG 0 0)
private theorem d335_ok : checkDesubTree certSigmaS1Tbl h327_st ((A0.setP 0 1).setS 1 5) d335 = true := rfl
private def d334_l5 : List DesubTree := d335 :: d334_tl
private theorem d334_l5_ok : checkDesubChildren certSigmaS1Tbl h327_st (A0.setP 0 1) 1 T 5 d334_l5 = true := checkDesubChildren_cons_of d335_ok d334_tl_ok
private def d336 : DesubTree := (DG 0 0)
private theorem d336_ok : checkDesubTree certSigmaS1Tbl h327_st ((A0.setP 0 1).setS 1 4) d336 = true := rfl
private def d334_l4 : List DesubTree := d336 :: d334_l5
private theorem d334_l4_ok : checkDesubChildren certSigmaS1Tbl h327_st (A0.setP 0 1) 1 T 4 d334_l4 = true := checkDesubChildren_cons_of d336_ok d334_l5_ok
private def d337 : DesubTree := (DG 0 0)
private theorem d337_ok : checkDesubTree certSigmaS1Tbl h327_st ((A0.setP 0 1).setS 1 3) d337 = true := rfl
private def d334_l3 : List DesubTree := d337 :: d334_l4
private theorem d334_l3_ok : checkDesubChildren certSigmaS1Tbl h327_st (A0.setP 0 1) 1 T 3 d334_l3 = true := checkDesubChildren_cons_of d337_ok d334_l4_ok
private def d338 : DesubTree := (DG 0 0)
private theorem d338_ok : checkDesubTree certSigmaS1Tbl h327_st ((A0.setP 0 1).setS 1 2) d338 = true := rfl
private def d334_l2 : List DesubTree := d338 :: d334_l3
private theorem d334_l2_ok : checkDesubChildren certSigmaS1Tbl h327_st (A0.setP 0 1) 1 T 2 d334_l2 = true := checkDesubChildren_cons_of d338_ok d334_l3_ok
private def d339 : DesubTree := (DG 0 0)
private theorem d339_ok : checkDesubTree certSigmaS1Tbl h327_st ((A0.setP 0 1).setS 1 1) d339 = true := rfl
private def d334_l1 : List DesubTree := d339 :: d334_l2
private theorem d334_l1_ok : checkDesubChildren certSigmaS1Tbl h327_st (A0.setP 0 1) 1 T 1 d334_l1 = true := checkDesubChildren_cons_of d339_ok d334_l2_ok
private def d340 : DesubTree := (DG 0 0)
private theorem d340_ok : checkDesubTree certSigmaS1Tbl h327_st ((A0.setP 0 1).setS 1 0) d340 = true := rfl
private def d334_l0 : List DesubTree := d340 :: d334_l1
private theorem d334_l0_ok : checkDesubChildren certSigmaS1Tbl h327_st (A0.setP 0 1) 1 T 0 d334_l0 = true := checkDesubChildren_cons_of d340_ok d334_l1_ok
private def d334 : DesubTree := BS 1 d334_l0
private theorem d334_ok : checkDesubTree certSigmaS1Tbl h327_st (A0.setP 0 1) d334 = true := checkDesubTree_branchS_of rfl d334_l0_ok
private def d328_l1 : List DesubTree := d334 :: d328_l2
private theorem d328_l1_ok : checkDesubChildren certSigmaS1Tbl h327_st A0 0 F 1 d328_l1 = true := checkDesubChildren_cons_of d334_ok d328_l2_ok
private def d341_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d341_tl_ok : checkDesubChildren certSigmaS1Tbl h327_st (A0.setP 0 0) 1 T 4 d341_tl = true := rfl
private def d342 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d342_ok : checkDesubTree certSigmaS1Tbl h327_st ((A0.setP 0 0).setS 1 3) d342 = true := rfl
private def d341_l3 : List DesubTree := d342 :: d341_tl
private theorem d341_l3_ok : checkDesubChildren certSigmaS1Tbl h327_st (A0.setP 0 0) 1 T 3 d341_l3 = true := checkDesubChildren_cons_of d342_ok d341_tl_ok
private def d343 : DesubTree := (DG 0 0)
private theorem d343_ok : checkDesubTree certSigmaS1Tbl h327_st ((A0.setP 0 0).setS 1 2) d343 = true := rfl
private def d341_l2 : List DesubTree := d343 :: d341_l3
private theorem d341_l2_ok : checkDesubChildren certSigmaS1Tbl h327_st (A0.setP 0 0) 1 T 2 d341_l2 = true := checkDesubChildren_cons_of d343_ok d341_l3_ok
private def d344 : DesubTree := (DG 0 0)
private theorem d344_ok : checkDesubTree certSigmaS1Tbl h327_st ((A0.setP 0 0).setS 1 1) d344 = true := rfl
private def d341_l1 : List DesubTree := d344 :: d341_l2
private theorem d341_l1_ok : checkDesubChildren certSigmaS1Tbl h327_st (A0.setP 0 0) 1 T 1 d341_l1 = true := checkDesubChildren_cons_of d344_ok d341_l2_ok
private def d345 : DesubTree := (DG 0 0)
private theorem d345_ok : checkDesubTree certSigmaS1Tbl h327_st ((A0.setP 0 0).setS 1 0) d345 = true := rfl
private def d341_l0 : List DesubTree := d345 :: d341_l1
private theorem d341_l0_ok : checkDesubChildren certSigmaS1Tbl h327_st (A0.setP 0 0) 1 T 0 d341_l0 = true := checkDesubChildren_cons_of d345_ok d341_l1_ok
private def d341 : DesubTree := BS 1 d341_l0
private theorem d341_ok : checkDesubTree certSigmaS1Tbl h327_st (A0.setP 0 0) d341 = true := checkDesubTree_branchS_of rfl d341_l0_ok
private def d328_l0 : List DesubTree := d341 :: d328_l1
private theorem d328_l0_ok : checkDesubChildren certSigmaS1Tbl h327_st A0 0 F 0 d328_l0 = true := checkDesubChildren_cons_of d341_ok d328_l1_ok
private def d328 : DesubTree := BP 0 d328_l0
private theorem d328_ok : checkDesubTree certSigmaS1Tbl h327_st A0 d328 = true := checkDesubTree_branchP_of rfl d328_l0_ok
private def h327 : HereWit := HD d328
private theorem h327_ok : checkHereWit certSigmaS1Tbl st_2037 3 [F,T,F,T,T,F] h327 = true := checkHereWit_deadDesub_of (st' := h327_st) rfl d328_ok
private def h347 : HereWit := (DF 2)
private theorem h347_ok : checkHereWit certSigmaS1Tbl st_2037 3 [F,F,T,F,T,T,F] h347 = true := rfl
private def t348 : ShortTree := PF
private theorem t348_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,F,F,T,F,T,T,F] t348 = true := rfl
private def h350_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T,T,F,F]] [] [F])] 7)
private def d351_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d351_tl_ok : checkDesubChildren certSigmaS1Tbl h350_st A0 0 F 7 d351_tl = true := rfl
private def d352 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d352_ok : checkDesubTree certSigmaS1Tbl h350_st (A0.setP 0 6) d352 = true := rfl
private def d351_l6 : List DesubTree := d352 :: d351_tl
private theorem d351_l6_ok : checkDesubChildren certSigmaS1Tbl h350_st A0 0 F 6 d351_l6 = true := checkDesubChildren_cons_of d352_ok d351_tl_ok
private def d353 : DesubTree := (DR 0)
private theorem d353_ok : checkDesubTree certSigmaS1Tbl h350_st (A0.setP 0 5) d353 = true := rfl
private def d351_l5 : List DesubTree := d353 :: d351_l6
private theorem d351_l5_ok : checkDesubChildren certSigmaS1Tbl h350_st A0 0 F 5 d351_l5 = true := checkDesubChildren_cons_of d353_ok d351_l6_ok
private def d354 : DesubTree := (DR 0)
private theorem d354_ok : checkDesubTree certSigmaS1Tbl h350_st (A0.setP 0 4) d354 = true := rfl
private def d351_l4 : List DesubTree := d354 :: d351_l5
private theorem d351_l4_ok : checkDesubChildren certSigmaS1Tbl h350_st A0 0 F 4 d351_l4 = true := checkDesubChildren_cons_of d354_ok d351_l5_ok
private def d355 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d355_ok : checkDesubTree certSigmaS1Tbl h350_st (A0.setP 0 3) d355 = true := rfl
private def d351_l3 : List DesubTree := d355 :: d351_l4
private theorem d351_l3_ok : checkDesubChildren certSigmaS1Tbl h350_st A0 0 F 3 d351_l3 = true := checkDesubChildren_cons_of d355_ok d351_l4_ok
private def d356 : DesubTree := (DR 0)
private theorem d356_ok : checkDesubTree certSigmaS1Tbl h350_st (A0.setP 0 2) d356 = true := rfl
private def d351_l2 : List DesubTree := d356 :: d351_l3
private theorem d351_l2_ok : checkDesubChildren certSigmaS1Tbl h350_st A0 0 F 2 d351_l2 = true := checkDesubChildren_cons_of d356_ok d351_l3_ok
private def d357_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d357_tl_ok : checkDesubChildren certSigmaS1Tbl h350_st (A0.setP 0 1) 1 T 6 d357_tl = true := rfl
private def d358 : DesubTree := (DG 0 0)
private theorem d358_ok : checkDesubTree certSigmaS1Tbl h350_st ((A0.setP 0 1).setS 1 5) d358 = true := rfl
private def d357_l5 : List DesubTree := d358 :: d357_tl
private theorem d357_l5_ok : checkDesubChildren certSigmaS1Tbl h350_st (A0.setP 0 1) 1 T 5 d357_l5 = true := checkDesubChildren_cons_of d358_ok d357_tl_ok
private def d359 : DesubTree := (DG 0 0)
private theorem d359_ok : checkDesubTree certSigmaS1Tbl h350_st ((A0.setP 0 1).setS 1 4) d359 = true := rfl
private def d357_l4 : List DesubTree := d359 :: d357_l5
private theorem d357_l4_ok : checkDesubChildren certSigmaS1Tbl h350_st (A0.setP 0 1) 1 T 4 d357_l4 = true := checkDesubChildren_cons_of d359_ok d357_l5_ok
private def d360 : DesubTree := (DG 0 0)
private theorem d360_ok : checkDesubTree certSigmaS1Tbl h350_st ((A0.setP 0 1).setS 1 3) d360 = true := rfl
private def d357_l3 : List DesubTree := d360 :: d357_l4
private theorem d357_l3_ok : checkDesubChildren certSigmaS1Tbl h350_st (A0.setP 0 1) 1 T 3 d357_l3 = true := checkDesubChildren_cons_of d360_ok d357_l4_ok
private def d361 : DesubTree := (DG 0 0)
private theorem d361_ok : checkDesubTree certSigmaS1Tbl h350_st ((A0.setP 0 1).setS 1 2) d361 = true := rfl
private def d357_l2 : List DesubTree := d361 :: d357_l3
private theorem d357_l2_ok : checkDesubChildren certSigmaS1Tbl h350_st (A0.setP 0 1) 1 T 2 d357_l2 = true := checkDesubChildren_cons_of d361_ok d357_l3_ok
private def d362 : DesubTree := (DG 0 0)
private theorem d362_ok : checkDesubTree certSigmaS1Tbl h350_st ((A0.setP 0 1).setS 1 1) d362 = true := rfl
private def d357_l1 : List DesubTree := d362 :: d357_l2
private theorem d357_l1_ok : checkDesubChildren certSigmaS1Tbl h350_st (A0.setP 0 1) 1 T 1 d357_l1 = true := checkDesubChildren_cons_of d362_ok d357_l2_ok
private def d363 : DesubTree := (DG 0 0)
private theorem d363_ok : checkDesubTree certSigmaS1Tbl h350_st ((A0.setP 0 1).setS 1 0) d363 = true := rfl
private def d357_l0 : List DesubTree := d363 :: d357_l1
private theorem d357_l0_ok : checkDesubChildren certSigmaS1Tbl h350_st (A0.setP 0 1) 1 T 0 d357_l0 = true := checkDesubChildren_cons_of d363_ok d357_l1_ok
private def d357 : DesubTree := BS 1 d357_l0
private theorem d357_ok : checkDesubTree certSigmaS1Tbl h350_st (A0.setP 0 1) d357 = true := checkDesubTree_branchS_of rfl d357_l0_ok
private def d351_l1 : List DesubTree := d357 :: d351_l2
private theorem d351_l1_ok : checkDesubChildren certSigmaS1Tbl h350_st A0 0 F 1 d351_l1 = true := checkDesubChildren_cons_of d357_ok d351_l2_ok
private def d364_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d364_tl_ok : checkDesubChildren certSigmaS1Tbl h350_st (A0.setP 0 0) 1 T 4 d364_tl = true := rfl
private def d365 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d365_ok : checkDesubTree certSigmaS1Tbl h350_st ((A0.setP 0 0).setS 1 3) d365 = true := rfl
private def d364_l3 : List DesubTree := d365 :: d364_tl
private theorem d364_l3_ok : checkDesubChildren certSigmaS1Tbl h350_st (A0.setP 0 0) 1 T 3 d364_l3 = true := checkDesubChildren_cons_of d365_ok d364_tl_ok
private def d366 : DesubTree := (DG 0 0)
private theorem d366_ok : checkDesubTree certSigmaS1Tbl h350_st ((A0.setP 0 0).setS 1 2) d366 = true := rfl
private def d364_l2 : List DesubTree := d366 :: d364_l3
private theorem d364_l2_ok : checkDesubChildren certSigmaS1Tbl h350_st (A0.setP 0 0) 1 T 2 d364_l2 = true := checkDesubChildren_cons_of d366_ok d364_l3_ok
private def d367 : DesubTree := (DG 0 0)
private theorem d367_ok : checkDesubTree certSigmaS1Tbl h350_st ((A0.setP 0 0).setS 1 1) d367 = true := rfl
private def d364_l1 : List DesubTree := d367 :: d364_l2
private theorem d364_l1_ok : checkDesubChildren certSigmaS1Tbl h350_st (A0.setP 0 0) 1 T 1 d364_l1 = true := checkDesubChildren_cons_of d367_ok d364_l2_ok
private def d368 : DesubTree := (DG 0 0)
private theorem d368_ok : checkDesubTree certSigmaS1Tbl h350_st ((A0.setP 0 0).setS 1 0) d368 = true := rfl
private def d364_l0 : List DesubTree := d368 :: d364_l1
private theorem d364_l0_ok : checkDesubChildren certSigmaS1Tbl h350_st (A0.setP 0 0) 1 T 0 d364_l0 = true := checkDesubChildren_cons_of d368_ok d364_l1_ok
private def d364 : DesubTree := BS 1 d364_l0
private theorem d364_ok : checkDesubTree certSigmaS1Tbl h350_st (A0.setP 0 0) d364 = true := checkDesubTree_branchS_of rfl d364_l0_ok
private def d351_l0 : List DesubTree := d364 :: d351_l1
private theorem d351_l0_ok : checkDesubChildren certSigmaS1Tbl h350_st A0 0 F 0 d351_l0 = true := checkDesubChildren_cons_of d364_ok d351_l1_ok
private def d351 : DesubTree := BP 0 d351_l0
private theorem d351_ok : checkDesubTree certSigmaS1Tbl h350_st A0 d351 = true := checkDesubTree_branchP_of rfl d351_l0_ok
private def h350 : HereWit := HD d351
private theorem h350_ok : checkHereWit certSigmaS1Tbl st_2037 3 [T,F,F,T,F,T,T,F] h350 = true := checkHereWit_deadDesub_of (st' := h350_st) rfl d351_ok
private def h370_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,F,T,F,T,T,F,F]] [] [F])] 7)
private def d371_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d371_tl_ok : checkDesubChildren certSigmaS1Tbl h370_st A0 0 F 7 d371_tl = true := rfl
private def d372 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d372_ok : checkDesubTree certSigmaS1Tbl h370_st (A0.setP 0 6) d372 = true := rfl
private def d371_l6 : List DesubTree := d372 :: d371_tl
private theorem d371_l6_ok : checkDesubChildren certSigmaS1Tbl h370_st A0 0 F 6 d371_l6 = true := checkDesubChildren_cons_of d372_ok d371_tl_ok
private def d373 : DesubTree := (DR 0)
private theorem d373_ok : checkDesubTree certSigmaS1Tbl h370_st (A0.setP 0 5) d373 = true := rfl
private def d371_l5 : List DesubTree := d373 :: d371_l6
private theorem d371_l5_ok : checkDesubChildren certSigmaS1Tbl h370_st A0 0 F 5 d371_l5 = true := checkDesubChildren_cons_of d373_ok d371_l6_ok
private def d374 : DesubTree := (DR 0)
private theorem d374_ok : checkDesubTree certSigmaS1Tbl h370_st (A0.setP 0 4) d374 = true := rfl
private def d371_l4 : List DesubTree := d374 :: d371_l5
private theorem d371_l4_ok : checkDesubChildren certSigmaS1Tbl h370_st A0 0 F 4 d371_l4 = true := checkDesubChildren_cons_of d374_ok d371_l5_ok
private def d375 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d375_ok : checkDesubTree certSigmaS1Tbl h370_st (A0.setP 0 3) d375 = true := rfl
private def d371_l3 : List DesubTree := d375 :: d371_l4
private theorem d371_l3_ok : checkDesubChildren certSigmaS1Tbl h370_st A0 0 F 3 d371_l3 = true := checkDesubChildren_cons_of d375_ok d371_l4_ok
private def d376 : DesubTree := (DR 0)
private theorem d376_ok : checkDesubTree certSigmaS1Tbl h370_st (A0.setP 0 2) d376 = true := rfl
private def d371_l2 : List DesubTree := d376 :: d371_l3
private theorem d371_l2_ok : checkDesubChildren certSigmaS1Tbl h370_st A0 0 F 2 d371_l2 = true := checkDesubChildren_cons_of d376_ok d371_l3_ok
private def d377_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d377_tl_ok : checkDesubChildren certSigmaS1Tbl h370_st (A0.setP 0 1) 1 T 6 d377_tl = true := rfl
private def d378 : DesubTree := (DG 0 0)
private theorem d378_ok : checkDesubTree certSigmaS1Tbl h370_st ((A0.setP 0 1).setS 1 5) d378 = true := rfl
private def d377_l5 : List DesubTree := d378 :: d377_tl
private theorem d377_l5_ok : checkDesubChildren certSigmaS1Tbl h370_st (A0.setP 0 1) 1 T 5 d377_l5 = true := checkDesubChildren_cons_of d378_ok d377_tl_ok
private def d379 : DesubTree := (DG 0 0)
private theorem d379_ok : checkDesubTree certSigmaS1Tbl h370_st ((A0.setP 0 1).setS 1 4) d379 = true := rfl
private def d377_l4 : List DesubTree := d379 :: d377_l5
private theorem d377_l4_ok : checkDesubChildren certSigmaS1Tbl h370_st (A0.setP 0 1) 1 T 4 d377_l4 = true := checkDesubChildren_cons_of d379_ok d377_l5_ok
private def d380 : DesubTree := (DG 0 0)
private theorem d380_ok : checkDesubTree certSigmaS1Tbl h370_st ((A0.setP 0 1).setS 1 3) d380 = true := rfl
private def d377_l3 : List DesubTree := d380 :: d377_l4
private theorem d377_l3_ok : checkDesubChildren certSigmaS1Tbl h370_st (A0.setP 0 1) 1 T 3 d377_l3 = true := checkDesubChildren_cons_of d380_ok d377_l4_ok
private def d381 : DesubTree := (DG 0 0)
private theorem d381_ok : checkDesubTree certSigmaS1Tbl h370_st ((A0.setP 0 1).setS 1 2) d381 = true := rfl
private def d377_l2 : List DesubTree := d381 :: d377_l3
private theorem d377_l2_ok : checkDesubChildren certSigmaS1Tbl h370_st (A0.setP 0 1) 1 T 2 d377_l2 = true := checkDesubChildren_cons_of d381_ok d377_l3_ok
private def d382 : DesubTree := (DG 0 0)
private theorem d382_ok : checkDesubTree certSigmaS1Tbl h370_st ((A0.setP 0 1).setS 1 1) d382 = true := rfl
private def d377_l1 : List DesubTree := d382 :: d377_l2
private theorem d377_l1_ok : checkDesubChildren certSigmaS1Tbl h370_st (A0.setP 0 1) 1 T 1 d377_l1 = true := checkDesubChildren_cons_of d382_ok d377_l2_ok
private def d383 : DesubTree := (DG 0 0)
private theorem d383_ok : checkDesubTree certSigmaS1Tbl h370_st ((A0.setP 0 1).setS 1 0) d383 = true := rfl
private def d377_l0 : List DesubTree := d383 :: d377_l1
private theorem d377_l0_ok : checkDesubChildren certSigmaS1Tbl h370_st (A0.setP 0 1) 1 T 0 d377_l0 = true := checkDesubChildren_cons_of d383_ok d377_l1_ok
private def d377 : DesubTree := BS 1 d377_l0
private theorem d377_ok : checkDesubTree certSigmaS1Tbl h370_st (A0.setP 0 1) d377 = true := checkDesubTree_branchS_of rfl d377_l0_ok
private def d371_l1 : List DesubTree := d377 :: d371_l2
private theorem d371_l1_ok : checkDesubChildren certSigmaS1Tbl h370_st A0 0 F 1 d371_l1 = true := checkDesubChildren_cons_of d377_ok d371_l2_ok
private def d384_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d384_tl_ok : checkDesubChildren certSigmaS1Tbl h370_st (A0.setP 0 0) 1 T 4 d384_tl = true := rfl
private def d385 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d385_ok : checkDesubTree certSigmaS1Tbl h370_st ((A0.setP 0 0).setS 1 3) d385 = true := rfl
private def d384_l3 : List DesubTree := d385 :: d384_tl
private theorem d384_l3_ok : checkDesubChildren certSigmaS1Tbl h370_st (A0.setP 0 0) 1 T 3 d384_l3 = true := checkDesubChildren_cons_of d385_ok d384_tl_ok
private def d386 : DesubTree := (DG 0 0)
private theorem d386_ok : checkDesubTree certSigmaS1Tbl h370_st ((A0.setP 0 0).setS 1 2) d386 = true := rfl
private def d384_l2 : List DesubTree := d386 :: d384_l3
private theorem d384_l2_ok : checkDesubChildren certSigmaS1Tbl h370_st (A0.setP 0 0) 1 T 2 d384_l2 = true := checkDesubChildren_cons_of d386_ok d384_l3_ok
private def d387 : DesubTree := (DG 0 0)
private theorem d387_ok : checkDesubTree certSigmaS1Tbl h370_st ((A0.setP 0 0).setS 1 1) d387 = true := rfl
private def d384_l1 : List DesubTree := d387 :: d384_l2
private theorem d384_l1_ok : checkDesubChildren certSigmaS1Tbl h370_st (A0.setP 0 0) 1 T 1 d384_l1 = true := checkDesubChildren_cons_of d387_ok d384_l2_ok
private def d388 : DesubTree := (DG 0 0)
private theorem d388_ok : checkDesubTree certSigmaS1Tbl h370_st ((A0.setP 0 0).setS 1 0) d388 = true := rfl
private def d384_l0 : List DesubTree := d388 :: d384_l1
private theorem d384_l0_ok : checkDesubChildren certSigmaS1Tbl h370_st (A0.setP 0 0) 1 T 0 d384_l0 = true := checkDesubChildren_cons_of d388_ok d384_l1_ok
private def d384 : DesubTree := BS 1 d384_l0
private theorem d384_ok : checkDesubTree certSigmaS1Tbl h370_st (A0.setP 0 0) d384 = true := checkDesubTree_branchS_of rfl d384_l0_ok
private def d371_l0 : List DesubTree := d384 :: d371_l1
private theorem d371_l0_ok : checkDesubChildren certSigmaS1Tbl h370_st A0 0 F 0 d371_l0 = true := checkDesubChildren_cons_of d384_ok d371_l1_ok
private def d371 : DesubTree := BP 0 d371_l0
private theorem d371_ok : checkDesubTree certSigmaS1Tbl h370_st A0 d371 = true := checkDesubTree_branchP_of rfl d371_l0_ok
private def h370 : HereWit := HD d371
private theorem h370_ok : checkHereWit certSigmaS1Tbl st_2037 3 [F,T,F,F,T,F,T,T,F] h370 = true := checkHereWit_deadDesub_of (st' := h370_st) rfl d371_ok
private def t389 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (HS (SW 2412 0 1 2 0 [2,0,1,3,5,4,6,7,8])))))
private theorem t389_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,F,T,F,F,T,F,T,T,F] t389 = true := rfl
private def t390 : ShortTree := PF
private theorem t390_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,F,T,F,F,T,F,T,T,F] t390 = true := rfl
private def t369 : ShortTree := SN (some h370) t389 t390
private theorem t369_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,T,F,F,T,F,T,T,F] t369 = true := checkShortTree_node_of h370_ok t389_ok t390_ok
private def h392_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,F,T,T,F,F]] [] [F])] 7)
private def d393_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d393_tl_ok : checkDesubChildren certSigmaS1Tbl h392_st A0 0 F 7 d393_tl = true := rfl
private def d394 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d394_ok : checkDesubTree certSigmaS1Tbl h392_st (A0.setP 0 6) d394 = true := rfl
private def d393_l6 : List DesubTree := d394 :: d393_tl
private theorem d393_l6_ok : checkDesubChildren certSigmaS1Tbl h392_st A0 0 F 6 d393_l6 = true := checkDesubChildren_cons_of d394_ok d393_tl_ok
private def d395 : DesubTree := (DR 0)
private theorem d395_ok : checkDesubTree certSigmaS1Tbl h392_st (A0.setP 0 5) d395 = true := rfl
private def d393_l5 : List DesubTree := d395 :: d393_l6
private theorem d393_l5_ok : checkDesubChildren certSigmaS1Tbl h392_st A0 0 F 5 d393_l5 = true := checkDesubChildren_cons_of d395_ok d393_l6_ok
private def d396 : DesubTree := (DR 0)
private theorem d396_ok : checkDesubTree certSigmaS1Tbl h392_st (A0.setP 0 4) d396 = true := rfl
private def d393_l4 : List DesubTree := d396 :: d393_l5
private theorem d393_l4_ok : checkDesubChildren certSigmaS1Tbl h392_st A0 0 F 4 d393_l4 = true := checkDesubChildren_cons_of d396_ok d393_l5_ok
private def d397 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d397_ok : checkDesubTree certSigmaS1Tbl h392_st (A0.setP 0 3) d397 = true := rfl
private def d393_l3 : List DesubTree := d397 :: d393_l4
private theorem d393_l3_ok : checkDesubChildren certSigmaS1Tbl h392_st A0 0 F 3 d393_l3 = true := checkDesubChildren_cons_of d397_ok d393_l4_ok
private def d398 : DesubTree := (DR 0)
private theorem d398_ok : checkDesubTree certSigmaS1Tbl h392_st (A0.setP 0 2) d398 = true := rfl
private def d393_l2 : List DesubTree := d398 :: d393_l3
private theorem d393_l2_ok : checkDesubChildren certSigmaS1Tbl h392_st A0 0 F 2 d393_l2 = true := checkDesubChildren_cons_of d398_ok d393_l3_ok
private def d399_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d399_tl_ok : checkDesubChildren certSigmaS1Tbl h392_st (A0.setP 0 1) 1 T 6 d399_tl = true := rfl
private def d400 : DesubTree := (DG 0 0)
private theorem d400_ok : checkDesubTree certSigmaS1Tbl h392_st ((A0.setP 0 1).setS 1 5) d400 = true := rfl
private def d399_l5 : List DesubTree := d400 :: d399_tl
private theorem d399_l5_ok : checkDesubChildren certSigmaS1Tbl h392_st (A0.setP 0 1) 1 T 5 d399_l5 = true := checkDesubChildren_cons_of d400_ok d399_tl_ok
private def d401 : DesubTree := (DG 0 0)
private theorem d401_ok : checkDesubTree certSigmaS1Tbl h392_st ((A0.setP 0 1).setS 1 4) d401 = true := rfl
private def d399_l4 : List DesubTree := d401 :: d399_l5
private theorem d399_l4_ok : checkDesubChildren certSigmaS1Tbl h392_st (A0.setP 0 1) 1 T 4 d399_l4 = true := checkDesubChildren_cons_of d401_ok d399_l5_ok
private def d402 : DesubTree := (DG 0 0)
private theorem d402_ok : checkDesubTree certSigmaS1Tbl h392_st ((A0.setP 0 1).setS 1 3) d402 = true := rfl
private def d399_l3 : List DesubTree := d402 :: d399_l4
private theorem d399_l3_ok : checkDesubChildren certSigmaS1Tbl h392_st (A0.setP 0 1) 1 T 3 d399_l3 = true := checkDesubChildren_cons_of d402_ok d399_l4_ok
private def d403 : DesubTree := (DG 0 0)
private theorem d403_ok : checkDesubTree certSigmaS1Tbl h392_st ((A0.setP 0 1).setS 1 2) d403 = true := rfl
private def d399_l2 : List DesubTree := d403 :: d399_l3
private theorem d399_l2_ok : checkDesubChildren certSigmaS1Tbl h392_st (A0.setP 0 1) 1 T 2 d399_l2 = true := checkDesubChildren_cons_of d403_ok d399_l3_ok
private def d404 : DesubTree := (DG 0 0)
private theorem d404_ok : checkDesubTree certSigmaS1Tbl h392_st ((A0.setP 0 1).setS 1 1) d404 = true := rfl
private def d399_l1 : List DesubTree := d404 :: d399_l2
private theorem d399_l1_ok : checkDesubChildren certSigmaS1Tbl h392_st (A0.setP 0 1) 1 T 1 d399_l1 = true := checkDesubChildren_cons_of d404_ok d399_l2_ok
private def d405 : DesubTree := (DG 0 0)
private theorem d405_ok : checkDesubTree certSigmaS1Tbl h392_st ((A0.setP 0 1).setS 1 0) d405 = true := rfl
private def d399_l0 : List DesubTree := d405 :: d399_l1
private theorem d399_l0_ok : checkDesubChildren certSigmaS1Tbl h392_st (A0.setP 0 1) 1 T 0 d399_l0 = true := checkDesubChildren_cons_of d405_ok d399_l1_ok
private def d399 : DesubTree := BS 1 d399_l0
private theorem d399_ok : checkDesubTree certSigmaS1Tbl h392_st (A0.setP 0 1) d399 = true := checkDesubTree_branchS_of rfl d399_l0_ok
private def d393_l1 : List DesubTree := d399 :: d393_l2
private theorem d393_l1_ok : checkDesubChildren certSigmaS1Tbl h392_st A0 0 F 1 d393_l1 = true := checkDesubChildren_cons_of d399_ok d393_l2_ok
private def d406_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d406_tl_ok : checkDesubChildren certSigmaS1Tbl h392_st (A0.setP 0 0) 1 T 4 d406_tl = true := rfl
private def d407 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d407_ok : checkDesubTree certSigmaS1Tbl h392_st ((A0.setP 0 0).setS 1 3) d407 = true := rfl
private def d406_l3 : List DesubTree := d407 :: d406_tl
private theorem d406_l3_ok : checkDesubChildren certSigmaS1Tbl h392_st (A0.setP 0 0) 1 T 3 d406_l3 = true := checkDesubChildren_cons_of d407_ok d406_tl_ok
private def d408 : DesubTree := (DG 0 0)
private theorem d408_ok : checkDesubTree certSigmaS1Tbl h392_st ((A0.setP 0 0).setS 1 2) d408 = true := rfl
private def d406_l2 : List DesubTree := d408 :: d406_l3
private theorem d406_l2_ok : checkDesubChildren certSigmaS1Tbl h392_st (A0.setP 0 0) 1 T 2 d406_l2 = true := checkDesubChildren_cons_of d408_ok d406_l3_ok
private def d409 : DesubTree := (DG 0 0)
private theorem d409_ok : checkDesubTree certSigmaS1Tbl h392_st ((A0.setP 0 0).setS 1 1) d409 = true := rfl
private def d406_l1 : List DesubTree := d409 :: d406_l2
private theorem d406_l1_ok : checkDesubChildren certSigmaS1Tbl h392_st (A0.setP 0 0) 1 T 1 d406_l1 = true := checkDesubChildren_cons_of d409_ok d406_l2_ok
private def d410 : DesubTree := (DG 0 0)
private theorem d410_ok : checkDesubTree certSigmaS1Tbl h392_st ((A0.setP 0 0).setS 1 0) d410 = true := rfl
private def d406_l0 : List DesubTree := d410 :: d406_l1
private theorem d406_l0_ok : checkDesubChildren certSigmaS1Tbl h392_st (A0.setP 0 0) 1 T 0 d406_l0 = true := checkDesubChildren_cons_of d410_ok d406_l1_ok
private def d406 : DesubTree := BS 1 d406_l0
private theorem d406_ok : checkDesubTree certSigmaS1Tbl h392_st (A0.setP 0 0) d406 = true := checkDesubTree_branchS_of rfl d406_l0_ok
private def d393_l0 : List DesubTree := d406 :: d393_l1
private theorem d393_l0_ok : checkDesubChildren certSigmaS1Tbl h392_st A0 0 F 0 d393_l0 = true := checkDesubChildren_cons_of d406_ok d393_l1_ok
private def d393 : DesubTree := BP 0 d393_l0
private theorem d393_ok : checkDesubTree certSigmaS1Tbl h392_st A0 d393 = true := checkDesubTree_branchP_of rfl d393_l0_ok
private def h392 : HereWit := HD d393
private theorem h392_ok : checkHereWit certSigmaS1Tbl st_2037 3 [T,T,F,F,T,F,T,T,F] h392 = true := checkHereWit_deadDesub_of (st' := h392_st) rfl d393_ok
private def h412 : HereWit := (DF 2)
private theorem h412_ok : checkHereWit certSigmaS1Tbl st_2037 3 [F,T,T,F,F,T,F,T,T,F] h412 = true := rfl
private def t413 : ShortTree := PF
private theorem t413_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,F,T,T,F,F,T,F,T,T,F] t413 = true := rfl
private def h415 : HereWit := (HS (SW 2413 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h415_ok : checkHereWit certSigmaS1Tbl st_2037 3 [T,F,T,T,F,F,T,F,T,T,F] h415 = true := rfl
private def h417_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,T,T,F,F,T,F,T,T,F,F]] [] [F])] 7)
private def d418_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d418_tl_ok : checkDesubChildren certSigmaS1Tbl h417_st A0 0 F 7 d418_tl = true := rfl
private def d419 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d419_ok : checkDesubTree certSigmaS1Tbl h417_st (A0.setP 0 6) d419 = true := rfl
private def d418_l6 : List DesubTree := d419 :: d418_tl
private theorem d418_l6_ok : checkDesubChildren certSigmaS1Tbl h417_st A0 0 F 6 d418_l6 = true := checkDesubChildren_cons_of d419_ok d418_tl_ok
private def d420 : DesubTree := (DR 0)
private theorem d420_ok : checkDesubTree certSigmaS1Tbl h417_st (A0.setP 0 5) d420 = true := rfl
private def d418_l5 : List DesubTree := d420 :: d418_l6
private theorem d418_l5_ok : checkDesubChildren certSigmaS1Tbl h417_st A0 0 F 5 d418_l5 = true := checkDesubChildren_cons_of d420_ok d418_l6_ok
private def d421 : DesubTree := (DR 0)
private theorem d421_ok : checkDesubTree certSigmaS1Tbl h417_st (A0.setP 0 4) d421 = true := rfl
private def d418_l4 : List DesubTree := d421 :: d418_l5
private theorem d418_l4_ok : checkDesubChildren certSigmaS1Tbl h417_st A0 0 F 4 d418_l4 = true := checkDesubChildren_cons_of d421_ok d418_l5_ok
private def d422 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d422_ok : checkDesubTree certSigmaS1Tbl h417_st (A0.setP 0 3) d422 = true := rfl
private def d418_l3 : List DesubTree := d422 :: d418_l4
private theorem d418_l3_ok : checkDesubChildren certSigmaS1Tbl h417_st A0 0 F 3 d418_l3 = true := checkDesubChildren_cons_of d422_ok d418_l4_ok
private def d423 : DesubTree := (DR 0)
private theorem d423_ok : checkDesubTree certSigmaS1Tbl h417_st (A0.setP 0 2) d423 = true := rfl
private def d418_l2 : List DesubTree := d423 :: d418_l3
private theorem d418_l2_ok : checkDesubChildren certSigmaS1Tbl h417_st A0 0 F 2 d418_l2 = true := checkDesubChildren_cons_of d423_ok d418_l3_ok
private def d424_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d424_tl_ok : checkDesubChildren certSigmaS1Tbl h417_st (A0.setP 0 1) 1 T 6 d424_tl = true := rfl
private def d425 : DesubTree := (DG 0 0)
private theorem d425_ok : checkDesubTree certSigmaS1Tbl h417_st ((A0.setP 0 1).setS 1 5) d425 = true := rfl
private def d424_l5 : List DesubTree := d425 :: d424_tl
private theorem d424_l5_ok : checkDesubChildren certSigmaS1Tbl h417_st (A0.setP 0 1) 1 T 5 d424_l5 = true := checkDesubChildren_cons_of d425_ok d424_tl_ok
private def d426 : DesubTree := (DG 0 0)
private theorem d426_ok : checkDesubTree certSigmaS1Tbl h417_st ((A0.setP 0 1).setS 1 4) d426 = true := rfl
private def d424_l4 : List DesubTree := d426 :: d424_l5
private theorem d424_l4_ok : checkDesubChildren certSigmaS1Tbl h417_st (A0.setP 0 1) 1 T 4 d424_l4 = true := checkDesubChildren_cons_of d426_ok d424_l5_ok
private def d427 : DesubTree := (DG 0 0)
private theorem d427_ok : checkDesubTree certSigmaS1Tbl h417_st ((A0.setP 0 1).setS 1 3) d427 = true := rfl
private def d424_l3 : List DesubTree := d427 :: d424_l4
private theorem d424_l3_ok : checkDesubChildren certSigmaS1Tbl h417_st (A0.setP 0 1) 1 T 3 d424_l3 = true := checkDesubChildren_cons_of d427_ok d424_l4_ok
private def d428 : DesubTree := (DG 0 0)
private theorem d428_ok : checkDesubTree certSigmaS1Tbl h417_st ((A0.setP 0 1).setS 1 2) d428 = true := rfl
private def d424_l2 : List DesubTree := d428 :: d424_l3
private theorem d424_l2_ok : checkDesubChildren certSigmaS1Tbl h417_st (A0.setP 0 1) 1 T 2 d424_l2 = true := checkDesubChildren_cons_of d428_ok d424_l3_ok
private def d429 : DesubTree := (DG 0 0)
private theorem d429_ok : checkDesubTree certSigmaS1Tbl h417_st ((A0.setP 0 1).setS 1 1) d429 = true := rfl
private def d424_l1 : List DesubTree := d429 :: d424_l2
private theorem d424_l1_ok : checkDesubChildren certSigmaS1Tbl h417_st (A0.setP 0 1) 1 T 1 d424_l1 = true := checkDesubChildren_cons_of d429_ok d424_l2_ok
private def d430 : DesubTree := (DG 0 0)
private theorem d430_ok : checkDesubTree certSigmaS1Tbl h417_st ((A0.setP 0 1).setS 1 0) d430 = true := rfl
private def d424_l0 : List DesubTree := d430 :: d424_l1
private theorem d424_l0_ok : checkDesubChildren certSigmaS1Tbl h417_st (A0.setP 0 1) 1 T 0 d424_l0 = true := checkDesubChildren_cons_of d430_ok d424_l1_ok
private def d424 : DesubTree := BS 1 d424_l0
private theorem d424_ok : checkDesubTree certSigmaS1Tbl h417_st (A0.setP 0 1) d424 = true := checkDesubTree_branchS_of rfl d424_l0_ok
private def d418_l1 : List DesubTree := d424 :: d418_l2
private theorem d418_l1_ok : checkDesubChildren certSigmaS1Tbl h417_st A0 0 F 1 d418_l1 = true := checkDesubChildren_cons_of d424_ok d418_l2_ok
private def d431_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d431_tl_ok : checkDesubChildren certSigmaS1Tbl h417_st (A0.setP 0 0) 1 T 4 d431_tl = true := rfl
private def d432 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d432_ok : checkDesubTree certSigmaS1Tbl h417_st ((A0.setP 0 0).setS 1 3) d432 = true := rfl
private def d431_l3 : List DesubTree := d432 :: d431_tl
private theorem d431_l3_ok : checkDesubChildren certSigmaS1Tbl h417_st (A0.setP 0 0) 1 T 3 d431_l3 = true := checkDesubChildren_cons_of d432_ok d431_tl_ok
private def d433 : DesubTree := (DG 0 0)
private theorem d433_ok : checkDesubTree certSigmaS1Tbl h417_st ((A0.setP 0 0).setS 1 2) d433 = true := rfl
private def d431_l2 : List DesubTree := d433 :: d431_l3
private theorem d431_l2_ok : checkDesubChildren certSigmaS1Tbl h417_st (A0.setP 0 0) 1 T 2 d431_l2 = true := checkDesubChildren_cons_of d433_ok d431_l3_ok
private def d434 : DesubTree := (DG 0 0)
private theorem d434_ok : checkDesubTree certSigmaS1Tbl h417_st ((A0.setP 0 0).setS 1 1) d434 = true := rfl
private def d431_l1 : List DesubTree := d434 :: d431_l2
private theorem d431_l1_ok : checkDesubChildren certSigmaS1Tbl h417_st (A0.setP 0 0) 1 T 1 d431_l1 = true := checkDesubChildren_cons_of d434_ok d431_l2_ok
private def d435 : DesubTree := (DG 0 0)
private theorem d435_ok : checkDesubTree certSigmaS1Tbl h417_st ((A0.setP 0 0).setS 1 0) d435 = true := rfl
private def d431_l0 : List DesubTree := d435 :: d431_l1
private theorem d431_l0_ok : checkDesubChildren certSigmaS1Tbl h417_st (A0.setP 0 0) 1 T 0 d431_l0 = true := checkDesubChildren_cons_of d435_ok d431_l1_ok
private def d431 : DesubTree := BS 1 d431_l0
private theorem d431_ok : checkDesubTree certSigmaS1Tbl h417_st (A0.setP 0 0) d431 = true := checkDesubTree_branchS_of rfl d431_l0_ok
private def d418_l0 : List DesubTree := d431 :: d418_l1
private theorem d418_l0_ok : checkDesubChildren certSigmaS1Tbl h417_st A0 0 F 0 d418_l0 = true := checkDesubChildren_cons_of d431_ok d418_l1_ok
private def d418 : DesubTree := BP 0 d418_l0
private theorem d418_ok : checkDesubTree certSigmaS1Tbl h417_st A0 d418 = true := checkDesubTree_branchP_of rfl d418_l0_ok
private def h417 : HereWit := HD d418
private theorem h417_ok : checkHereWit certSigmaS1Tbl st_2037 3 [F,T,F,T,T,F,F,T,F,T,T,F] h417 = true := checkHereWit_deadDesub_of (st' := h417_st) rfl d418_ok
private def t416 : ShortTree := SL h417
private theorem t416_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,T,F,T,T,F,F,T,F,T,T,F] t416 = true := checkShortTree_leaf_of rfl h417_ok
private def t436 : ShortTree := PF
private theorem t436_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,T,F,T,T,F,F,T,F,T,T,F] t436 = true := rfl
private def t414 : ShortTree := SN (some h415) t416 t436
private theorem t414_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,F,T,T,F,F,T,F,T,T,F] t414 = true := checkShortTree_node_of h415_ok t416_ok t436_ok
private def t411 : ShortTree := SN (some h412) t413 t414
private theorem t411_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,T,T,F,F,T,F,T,T,F] t411 = true := checkShortTree_node_of h412_ok t413_ok t414_ok
private def t437 : ShortTree := PF
private theorem t437_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,T,T,F,F,T,F,T,T,F] t437 = true := rfl
private def t391 : ShortTree := SN (some h392) t411 t437
private theorem t391_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,T,F,F,T,F,T,T,F] t391 = true := checkShortTree_node_of h392_ok t411_ok t437_ok
private def t349 : ShortTree := SN (some h350) t369 t391
private theorem t349_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,F,F,T,F,T,T,F] t349 = true := checkShortTree_node_of h350_ok t369_ok t391_ok
private def t346 : ShortTree := SN (some h347) t348 t349
private theorem t346_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,F,T,F,T,T,F] t346 = true := checkShortTree_node_of h347_ok t348_ok t349_ok
private def t438 : ShortTree := PF
private theorem t438_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,F,T,F,T,T,F] t438 = true := rfl
private def t326 : ShortTree := SN (some h327) t346 t438
private theorem t326_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,T,F,T,T,F] t326 = true := checkShortTree_node_of h327_ok t346_ok t438_ok
private def t439 : ShortTree := PF
private theorem t439_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,T,F,T,T,F] t439 = true := rfl
private def t324 : ShortTree := SN (some h325) t326 t439
private theorem t324_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,F,T,T,F] t324 = true := checkShortTree_node_of h325_ok t326_ok t439_ok
private def t162 : ShortTree := SN (some h163) t182 t324
private theorem t162_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,T,T,F] t162 = true := checkShortTree_node_of h163_ok t182_ok t324_ok
private def t440 : ShortTree := PF
private theorem t440_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,T,T,F] t440 = true := rfl
private def t142 : ShortTree := SN (some h143) t162 t440
private theorem t142_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,T,F] t142 = true := checkShortTree_node_of h143_ok t162_ok t440_ok
private def t4 : ShortTree := SN (some h5) t24 t142
private theorem t4_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,F] t4 = true := checkShortTree_node_of h5_ok t24_ok t142_ok
private def t1 : ShortTree := SN (some h2) t3 t4
private theorem t1_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F] t1 = true := checkShortTree_node_of h2_ok t3_ok t4_ok
private def h442 : HereWit := (HS (SW 2716 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h442_ok : checkHereWit certSigmaS1Tbl st_2037 3 [T] h442 = true := rfl
private def h444_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F]] [] [F])] 7)
private def d445_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d445_tl_ok : checkDesubChildren certSigmaS1Tbl h444_st A0 0 F 7 d445_tl = true := rfl
private def d446 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d446_ok : checkDesubTree certSigmaS1Tbl h444_st (A0.setP 0 6) d446 = true := rfl
private def d445_l6 : List DesubTree := d446 :: d445_tl
private theorem d445_l6_ok : checkDesubChildren certSigmaS1Tbl h444_st A0 0 F 6 d445_l6 = true := checkDesubChildren_cons_of d446_ok d445_tl_ok
private def d447 : DesubTree := (DR 0)
private theorem d447_ok : checkDesubTree certSigmaS1Tbl h444_st (A0.setP 0 5) d447 = true := rfl
private def d445_l5 : List DesubTree := d447 :: d445_l6
private theorem d445_l5_ok : checkDesubChildren certSigmaS1Tbl h444_st A0 0 F 5 d445_l5 = true := checkDesubChildren_cons_of d447_ok d445_l6_ok
private def d448 : DesubTree := (DR 0)
private theorem d448_ok : checkDesubTree certSigmaS1Tbl h444_st (A0.setP 0 4) d448 = true := rfl
private def d445_l4 : List DesubTree := d448 :: d445_l5
private theorem d445_l4_ok : checkDesubChildren certSigmaS1Tbl h444_st A0 0 F 4 d445_l4 = true := checkDesubChildren_cons_of d448_ok d445_l5_ok
private def d449 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d449_ok : checkDesubTree certSigmaS1Tbl h444_st (A0.setP 0 3) d449 = true := rfl
private def d445_l3 : List DesubTree := d449 :: d445_l4
private theorem d445_l3_ok : checkDesubChildren certSigmaS1Tbl h444_st A0 0 F 3 d445_l3 = true := checkDesubChildren_cons_of d449_ok d445_l4_ok
private def d450 : DesubTree := (DR 0)
private theorem d450_ok : checkDesubTree certSigmaS1Tbl h444_st (A0.setP 0 2) d450 = true := rfl
private def d445_l2 : List DesubTree := d450 :: d445_l3
private theorem d445_l2_ok : checkDesubChildren certSigmaS1Tbl h444_st A0 0 F 2 d445_l2 = true := checkDesubChildren_cons_of d450_ok d445_l3_ok
private def d451_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d451_tl_ok : checkDesubChildren certSigmaS1Tbl h444_st (A0.setP 0 1) 1 T 6 d451_tl = true := rfl
private def d452 : DesubTree := (DG 0 0)
private theorem d452_ok : checkDesubTree certSigmaS1Tbl h444_st ((A0.setP 0 1).setS 1 5) d452 = true := rfl
private def d451_l5 : List DesubTree := d452 :: d451_tl
private theorem d451_l5_ok : checkDesubChildren certSigmaS1Tbl h444_st (A0.setP 0 1) 1 T 5 d451_l5 = true := checkDesubChildren_cons_of d452_ok d451_tl_ok
private def d453 : DesubTree := (DG 0 0)
private theorem d453_ok : checkDesubTree certSigmaS1Tbl h444_st ((A0.setP 0 1).setS 1 4) d453 = true := rfl
private def d451_l4 : List DesubTree := d453 :: d451_l5
private theorem d451_l4_ok : checkDesubChildren certSigmaS1Tbl h444_st (A0.setP 0 1) 1 T 4 d451_l4 = true := checkDesubChildren_cons_of d453_ok d451_l5_ok
private def d454 : DesubTree := (DG 0 0)
private theorem d454_ok : checkDesubTree certSigmaS1Tbl h444_st ((A0.setP 0 1).setS 1 3) d454 = true := rfl
private def d451_l3 : List DesubTree := d454 :: d451_l4
private theorem d451_l3_ok : checkDesubChildren certSigmaS1Tbl h444_st (A0.setP 0 1) 1 T 3 d451_l3 = true := checkDesubChildren_cons_of d454_ok d451_l4_ok
private def d455 : DesubTree := (DG 0 0)
private theorem d455_ok : checkDesubTree certSigmaS1Tbl h444_st ((A0.setP 0 1).setS 1 2) d455 = true := rfl
private def d451_l2 : List DesubTree := d455 :: d451_l3
private theorem d451_l2_ok : checkDesubChildren certSigmaS1Tbl h444_st (A0.setP 0 1) 1 T 2 d451_l2 = true := checkDesubChildren_cons_of d455_ok d451_l3_ok
private def d456 : DesubTree := (DG 0 0)
private theorem d456_ok : checkDesubTree certSigmaS1Tbl h444_st ((A0.setP 0 1).setS 1 1) d456 = true := rfl
private def d451_l1 : List DesubTree := d456 :: d451_l2
private theorem d451_l1_ok : checkDesubChildren certSigmaS1Tbl h444_st (A0.setP 0 1) 1 T 1 d451_l1 = true := checkDesubChildren_cons_of d456_ok d451_l2_ok
private def d457 : DesubTree := (DG 0 0)
private theorem d457_ok : checkDesubTree certSigmaS1Tbl h444_st ((A0.setP 0 1).setS 1 0) d457 = true := rfl
private def d451_l0 : List DesubTree := d457 :: d451_l1
private theorem d451_l0_ok : checkDesubChildren certSigmaS1Tbl h444_st (A0.setP 0 1) 1 T 0 d451_l0 = true := checkDesubChildren_cons_of d457_ok d451_l1_ok
private def d451 : DesubTree := BS 1 d451_l0
private theorem d451_ok : checkDesubTree certSigmaS1Tbl h444_st (A0.setP 0 1) d451 = true := checkDesubTree_branchS_of rfl d451_l0_ok
private def d445_l1 : List DesubTree := d451 :: d445_l2
private theorem d445_l1_ok : checkDesubChildren certSigmaS1Tbl h444_st A0 0 F 1 d445_l1 = true := checkDesubChildren_cons_of d451_ok d445_l2_ok
private def d458_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d458_tl_ok : checkDesubChildren certSigmaS1Tbl h444_st (A0.setP 0 0) 1 T 4 d458_tl = true := rfl
private def d459 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d459_ok : checkDesubTree certSigmaS1Tbl h444_st ((A0.setP 0 0).setS 1 3) d459 = true := rfl
private def d458_l3 : List DesubTree := d459 :: d458_tl
private theorem d458_l3_ok : checkDesubChildren certSigmaS1Tbl h444_st (A0.setP 0 0) 1 T 3 d458_l3 = true := checkDesubChildren_cons_of d459_ok d458_tl_ok
private def d460 : DesubTree := (DG 0 0)
private theorem d460_ok : checkDesubTree certSigmaS1Tbl h444_st ((A0.setP 0 0).setS 1 2) d460 = true := rfl
private def d458_l2 : List DesubTree := d460 :: d458_l3
private theorem d458_l2_ok : checkDesubChildren certSigmaS1Tbl h444_st (A0.setP 0 0) 1 T 2 d458_l2 = true := checkDesubChildren_cons_of d460_ok d458_l3_ok
private def d461 : DesubTree := (DG 0 0)
private theorem d461_ok : checkDesubTree certSigmaS1Tbl h444_st ((A0.setP 0 0).setS 1 1) d461 = true := rfl
private def d458_l1 : List DesubTree := d461 :: d458_l2
private theorem d458_l1_ok : checkDesubChildren certSigmaS1Tbl h444_st (A0.setP 0 0) 1 T 1 d458_l1 = true := checkDesubChildren_cons_of d461_ok d458_l2_ok
private def d462 : DesubTree := (DG 0 0)
private theorem d462_ok : checkDesubTree certSigmaS1Tbl h444_st ((A0.setP 0 0).setS 1 0) d462 = true := rfl
private def d458_l0 : List DesubTree := d462 :: d458_l1
private theorem d458_l0_ok : checkDesubChildren certSigmaS1Tbl h444_st (A0.setP 0 0) 1 T 0 d458_l0 = true := checkDesubChildren_cons_of d462_ok d458_l1_ok
private def d458 : DesubTree := BS 1 d458_l0
private theorem d458_ok : checkDesubTree certSigmaS1Tbl h444_st (A0.setP 0 0) d458 = true := checkDesubTree_branchS_of rfl d458_l0_ok
private def d445_l0 : List DesubTree := d458 :: d445_l1
private theorem d445_l0_ok : checkDesubChildren certSigmaS1Tbl h444_st A0 0 F 0 d445_l0 = true := checkDesubChildren_cons_of d458_ok d445_l1_ok
private def d445 : DesubTree := BP 0 d445_l0
private theorem d445_ok : checkDesubTree certSigmaS1Tbl h444_st A0 d445 = true := checkDesubTree_branchP_of rfl d445_l0_ok
private def h444 : HereWit := HD d445
private theorem h444_ok : checkHereWit certSigmaS1Tbl st_2037 3 [F,T] h444 = true := checkHereWit_deadDesub_of (st' := h444_st) rfl d445_ok
private def h464 : HereWit := (DF 2)
private theorem h464_ok : checkHereWit certSigmaS1Tbl st_2037 3 [F,F,T] h464 = true := rfl
private def t465 : ShortTree := PF
private theorem t465_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,F,F,T] t465 = true := rfl
private def h467_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,F,T,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,F]] [] [F])] 7)
private def d468_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d468_tl_ok : checkDesubChildren certSigmaS1Tbl h467_st A0 0 F 7 d468_tl = true := rfl
private def d469 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d469_ok : checkDesubTree certSigmaS1Tbl h467_st (A0.setP 0 6) d469 = true := rfl
private def d468_l6 : List DesubTree := d469 :: d468_tl
private theorem d468_l6_ok : checkDesubChildren certSigmaS1Tbl h467_st A0 0 F 6 d468_l6 = true := checkDesubChildren_cons_of d469_ok d468_tl_ok
private def d470 : DesubTree := (DR 0)
private theorem d470_ok : checkDesubTree certSigmaS1Tbl h467_st (A0.setP 0 5) d470 = true := rfl
private def d468_l5 : List DesubTree := d470 :: d468_l6
private theorem d468_l5_ok : checkDesubChildren certSigmaS1Tbl h467_st A0 0 F 5 d468_l5 = true := checkDesubChildren_cons_of d470_ok d468_l6_ok
private def d471 : DesubTree := (DR 0)
private theorem d471_ok : checkDesubTree certSigmaS1Tbl h467_st (A0.setP 0 4) d471 = true := rfl
private def d468_l4 : List DesubTree := d471 :: d468_l5
private theorem d468_l4_ok : checkDesubChildren certSigmaS1Tbl h467_st A0 0 F 4 d468_l4 = true := checkDesubChildren_cons_of d471_ok d468_l5_ok
private def d472 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d472_ok : checkDesubTree certSigmaS1Tbl h467_st (A0.setP 0 3) d472 = true := rfl
private def d468_l3 : List DesubTree := d472 :: d468_l4
private theorem d468_l3_ok : checkDesubChildren certSigmaS1Tbl h467_st A0 0 F 3 d468_l3 = true := checkDesubChildren_cons_of d472_ok d468_l4_ok
private def d473 : DesubTree := (DR 0)
private theorem d473_ok : checkDesubTree certSigmaS1Tbl h467_st (A0.setP 0 2) d473 = true := rfl
private def d468_l2 : List DesubTree := d473 :: d468_l3
private theorem d468_l2_ok : checkDesubChildren certSigmaS1Tbl h467_st A0 0 F 2 d468_l2 = true := checkDesubChildren_cons_of d473_ok d468_l3_ok
private def d474_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d474_tl_ok : checkDesubChildren certSigmaS1Tbl h467_st (A0.setP 0 1) 1 T 6 d474_tl = true := rfl
private def d475 : DesubTree := (DG 0 0)
private theorem d475_ok : checkDesubTree certSigmaS1Tbl h467_st ((A0.setP 0 1).setS 1 5) d475 = true := rfl
private def d474_l5 : List DesubTree := d475 :: d474_tl
private theorem d474_l5_ok : checkDesubChildren certSigmaS1Tbl h467_st (A0.setP 0 1) 1 T 5 d474_l5 = true := checkDesubChildren_cons_of d475_ok d474_tl_ok
private def d476 : DesubTree := (DG 0 0)
private theorem d476_ok : checkDesubTree certSigmaS1Tbl h467_st ((A0.setP 0 1).setS 1 4) d476 = true := rfl
private def d474_l4 : List DesubTree := d476 :: d474_l5
private theorem d474_l4_ok : checkDesubChildren certSigmaS1Tbl h467_st (A0.setP 0 1) 1 T 4 d474_l4 = true := checkDesubChildren_cons_of d476_ok d474_l5_ok
private def d477 : DesubTree := (DG 0 0)
private theorem d477_ok : checkDesubTree certSigmaS1Tbl h467_st ((A0.setP 0 1).setS 1 3) d477 = true := rfl
private def d474_l3 : List DesubTree := d477 :: d474_l4
private theorem d474_l3_ok : checkDesubChildren certSigmaS1Tbl h467_st (A0.setP 0 1) 1 T 3 d474_l3 = true := checkDesubChildren_cons_of d477_ok d474_l4_ok
private def d478 : DesubTree := (DG 0 0)
private theorem d478_ok : checkDesubTree certSigmaS1Tbl h467_st ((A0.setP 0 1).setS 1 2) d478 = true := rfl
private def d474_l2 : List DesubTree := d478 :: d474_l3
private theorem d474_l2_ok : checkDesubChildren certSigmaS1Tbl h467_st (A0.setP 0 1) 1 T 2 d474_l2 = true := checkDesubChildren_cons_of d478_ok d474_l3_ok
private def d479 : DesubTree := (DG 0 0)
private theorem d479_ok : checkDesubTree certSigmaS1Tbl h467_st ((A0.setP 0 1).setS 1 1) d479 = true := rfl
private def d474_l1 : List DesubTree := d479 :: d474_l2
private theorem d474_l1_ok : checkDesubChildren certSigmaS1Tbl h467_st (A0.setP 0 1) 1 T 1 d474_l1 = true := checkDesubChildren_cons_of d479_ok d474_l2_ok
private def d480 : DesubTree := (DG 0 0)
private theorem d480_ok : checkDesubTree certSigmaS1Tbl h467_st ((A0.setP 0 1).setS 1 0) d480 = true := rfl
private def d474_l0 : List DesubTree := d480 :: d474_l1
private theorem d474_l0_ok : checkDesubChildren certSigmaS1Tbl h467_st (A0.setP 0 1) 1 T 0 d474_l0 = true := checkDesubChildren_cons_of d480_ok d474_l1_ok
private def d474 : DesubTree := BS 1 d474_l0
private theorem d474_ok : checkDesubTree certSigmaS1Tbl h467_st (A0.setP 0 1) d474 = true := checkDesubTree_branchS_of rfl d474_l0_ok
private def d468_l1 : List DesubTree := d474 :: d468_l2
private theorem d468_l1_ok : checkDesubChildren certSigmaS1Tbl h467_st A0 0 F 1 d468_l1 = true := checkDesubChildren_cons_of d474_ok d468_l2_ok
private def d481_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d481_tl_ok : checkDesubChildren certSigmaS1Tbl h467_st (A0.setP 0 0) 1 T 4 d481_tl = true := rfl
private def d482 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d482_ok : checkDesubTree certSigmaS1Tbl h467_st ((A0.setP 0 0).setS 1 3) d482 = true := rfl
private def d481_l3 : List DesubTree := d482 :: d481_tl
private theorem d481_l3_ok : checkDesubChildren certSigmaS1Tbl h467_st (A0.setP 0 0) 1 T 3 d481_l3 = true := checkDesubChildren_cons_of d482_ok d481_tl_ok
private def d483 : DesubTree := (DG 0 0)
private theorem d483_ok : checkDesubTree certSigmaS1Tbl h467_st ((A0.setP 0 0).setS 1 2) d483 = true := rfl
private def d481_l2 : List DesubTree := d483 :: d481_l3
private theorem d481_l2_ok : checkDesubChildren certSigmaS1Tbl h467_st (A0.setP 0 0) 1 T 2 d481_l2 = true := checkDesubChildren_cons_of d483_ok d481_l3_ok
private def d484 : DesubTree := (DG 0 0)
private theorem d484_ok : checkDesubTree certSigmaS1Tbl h467_st ((A0.setP 0 0).setS 1 1) d484 = true := rfl
private def d481_l1 : List DesubTree := d484 :: d481_l2
private theorem d481_l1_ok : checkDesubChildren certSigmaS1Tbl h467_st (A0.setP 0 0) 1 T 1 d481_l1 = true := checkDesubChildren_cons_of d484_ok d481_l2_ok
private def d485 : DesubTree := (DG 0 0)
private theorem d485_ok : checkDesubTree certSigmaS1Tbl h467_st ((A0.setP 0 0).setS 1 0) d485 = true := rfl
private def d481_l0 : List DesubTree := d485 :: d481_l1
private theorem d481_l0_ok : checkDesubChildren certSigmaS1Tbl h467_st (A0.setP 0 0) 1 T 0 d481_l0 = true := checkDesubChildren_cons_of d485_ok d481_l1_ok
private def d481 : DesubTree := BS 1 d481_l0
private theorem d481_ok : checkDesubTree certSigmaS1Tbl h467_st (A0.setP 0 0) d481 = true := checkDesubTree_branchS_of rfl d481_l0_ok
private def d468_l0 : List DesubTree := d481 :: d468_l1
private theorem d468_l0_ok : checkDesubChildren certSigmaS1Tbl h467_st A0 0 F 0 d468_l0 = true := checkDesubChildren_cons_of d481_ok d468_l1_ok
private def d468 : DesubTree := BP 0 d468_l0
private theorem d468_ok : checkDesubTree certSigmaS1Tbl h467_st A0 d468 = true := checkDesubTree_branchP_of rfl d468_l0_ok
private def h467 : HereWit := HD d468
private theorem h467_ok : checkHereWit certSigmaS1Tbl st_2037 3 [T,F,F,T] h467 = true := checkHereWit_deadDesub_of (st' := h467_st) rfl d468_ok
private def h487_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,F,F,T,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,F,T,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,F,T,F]] [] [F])] 7)
private def d488_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d488_tl_ok : checkDesubChildren certSigmaS1Tbl h487_st A0 0 F 7 d488_tl = true := rfl
private def d489 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d489_ok : checkDesubTree certSigmaS1Tbl h487_st (A0.setP 0 6) d489 = true := rfl
private def d488_l6 : List DesubTree := d489 :: d488_tl
private theorem d488_l6_ok : checkDesubChildren certSigmaS1Tbl h487_st A0 0 F 6 d488_l6 = true := checkDesubChildren_cons_of d489_ok d488_tl_ok
private def d490 : DesubTree := (DR 0)
private theorem d490_ok : checkDesubTree certSigmaS1Tbl h487_st (A0.setP 0 5) d490 = true := rfl
private def d488_l5 : List DesubTree := d490 :: d488_l6
private theorem d488_l5_ok : checkDesubChildren certSigmaS1Tbl h487_st A0 0 F 5 d488_l5 = true := checkDesubChildren_cons_of d490_ok d488_l6_ok
private def d491 : DesubTree := (DR 0)
private theorem d491_ok : checkDesubTree certSigmaS1Tbl h487_st (A0.setP 0 4) d491 = true := rfl
private def d488_l4 : List DesubTree := d491 :: d488_l5
private theorem d488_l4_ok : checkDesubChildren certSigmaS1Tbl h487_st A0 0 F 4 d488_l4 = true := checkDesubChildren_cons_of d491_ok d488_l5_ok
private def d492 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d492_ok : checkDesubTree certSigmaS1Tbl h487_st (A0.setP 0 3) d492 = true := rfl
private def d488_l3 : List DesubTree := d492 :: d488_l4
private theorem d488_l3_ok : checkDesubChildren certSigmaS1Tbl h487_st A0 0 F 3 d488_l3 = true := checkDesubChildren_cons_of d492_ok d488_l4_ok
private def d493 : DesubTree := (DR 0)
private theorem d493_ok : checkDesubTree certSigmaS1Tbl h487_st (A0.setP 0 2) d493 = true := rfl
private def d488_l2 : List DesubTree := d493 :: d488_l3
private theorem d488_l2_ok : checkDesubChildren certSigmaS1Tbl h487_st A0 0 F 2 d488_l2 = true := checkDesubChildren_cons_of d493_ok d488_l3_ok
private def d494_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d494_tl_ok : checkDesubChildren certSigmaS1Tbl h487_st (A0.setP 0 1) 1 T 6 d494_tl = true := rfl
private def d495 : DesubTree := (DG 0 0)
private theorem d495_ok : checkDesubTree certSigmaS1Tbl h487_st ((A0.setP 0 1).setS 1 5) d495 = true := rfl
private def d494_l5 : List DesubTree := d495 :: d494_tl
private theorem d494_l5_ok : checkDesubChildren certSigmaS1Tbl h487_st (A0.setP 0 1) 1 T 5 d494_l5 = true := checkDesubChildren_cons_of d495_ok d494_tl_ok
private def d496 : DesubTree := (DG 0 0)
private theorem d496_ok : checkDesubTree certSigmaS1Tbl h487_st ((A0.setP 0 1).setS 1 4) d496 = true := rfl
private def d494_l4 : List DesubTree := d496 :: d494_l5
private theorem d494_l4_ok : checkDesubChildren certSigmaS1Tbl h487_st (A0.setP 0 1) 1 T 4 d494_l4 = true := checkDesubChildren_cons_of d496_ok d494_l5_ok
private def d497 : DesubTree := (DG 0 0)
private theorem d497_ok : checkDesubTree certSigmaS1Tbl h487_st ((A0.setP 0 1).setS 1 3) d497 = true := rfl
private def d494_l3 : List DesubTree := d497 :: d494_l4
private theorem d494_l3_ok : checkDesubChildren certSigmaS1Tbl h487_st (A0.setP 0 1) 1 T 3 d494_l3 = true := checkDesubChildren_cons_of d497_ok d494_l4_ok
private def d498 : DesubTree := (DG 0 0)
private theorem d498_ok : checkDesubTree certSigmaS1Tbl h487_st ((A0.setP 0 1).setS 1 2) d498 = true := rfl
private def d494_l2 : List DesubTree := d498 :: d494_l3
private theorem d494_l2_ok : checkDesubChildren certSigmaS1Tbl h487_st (A0.setP 0 1) 1 T 2 d494_l2 = true := checkDesubChildren_cons_of d498_ok d494_l3_ok
private def d499 : DesubTree := (DG 0 0)
private theorem d499_ok : checkDesubTree certSigmaS1Tbl h487_st ((A0.setP 0 1).setS 1 1) d499 = true := rfl
private def d494_l1 : List DesubTree := d499 :: d494_l2
private theorem d494_l1_ok : checkDesubChildren certSigmaS1Tbl h487_st (A0.setP 0 1) 1 T 1 d494_l1 = true := checkDesubChildren_cons_of d499_ok d494_l2_ok
private def d500 : DesubTree := (DG 0 0)
private theorem d500_ok : checkDesubTree certSigmaS1Tbl h487_st ((A0.setP 0 1).setS 1 0) d500 = true := rfl
private def d494_l0 : List DesubTree := d500 :: d494_l1
private theorem d494_l0_ok : checkDesubChildren certSigmaS1Tbl h487_st (A0.setP 0 1) 1 T 0 d494_l0 = true := checkDesubChildren_cons_of d500_ok d494_l1_ok
private def d494 : DesubTree := BS 1 d494_l0
private theorem d494_ok : checkDesubTree certSigmaS1Tbl h487_st (A0.setP 0 1) d494 = true := checkDesubTree_branchS_of rfl d494_l0_ok
private def d488_l1 : List DesubTree := d494 :: d488_l2
private theorem d488_l1_ok : checkDesubChildren certSigmaS1Tbl h487_st A0 0 F 1 d488_l1 = true := checkDesubChildren_cons_of d494_ok d488_l2_ok
private def d501_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d501_tl_ok : checkDesubChildren certSigmaS1Tbl h487_st (A0.setP 0 0) 1 T 4 d501_tl = true := rfl
private def d502 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d502_ok : checkDesubTree certSigmaS1Tbl h487_st ((A0.setP 0 0).setS 1 3) d502 = true := rfl
private def d501_l3 : List DesubTree := d502 :: d501_tl
private theorem d501_l3_ok : checkDesubChildren certSigmaS1Tbl h487_st (A0.setP 0 0) 1 T 3 d501_l3 = true := checkDesubChildren_cons_of d502_ok d501_tl_ok
private def d503 : DesubTree := (DG 0 0)
private theorem d503_ok : checkDesubTree certSigmaS1Tbl h487_st ((A0.setP 0 0).setS 1 2) d503 = true := rfl
private def d501_l2 : List DesubTree := d503 :: d501_l3
private theorem d501_l2_ok : checkDesubChildren certSigmaS1Tbl h487_st (A0.setP 0 0) 1 T 2 d501_l2 = true := checkDesubChildren_cons_of d503_ok d501_l3_ok
private def d504 : DesubTree := (DG 0 0)
private theorem d504_ok : checkDesubTree certSigmaS1Tbl h487_st ((A0.setP 0 0).setS 1 1) d504 = true := rfl
private def d501_l1 : List DesubTree := d504 :: d501_l2
private theorem d501_l1_ok : checkDesubChildren certSigmaS1Tbl h487_st (A0.setP 0 0) 1 T 1 d501_l1 = true := checkDesubChildren_cons_of d504_ok d501_l2_ok
private def d505 : DesubTree := (DG 0 0)
private theorem d505_ok : checkDesubTree certSigmaS1Tbl h487_st ((A0.setP 0 0).setS 1 0) d505 = true := rfl
private def d501_l0 : List DesubTree := d505 :: d501_l1
private theorem d501_l0_ok : checkDesubChildren certSigmaS1Tbl h487_st (A0.setP 0 0) 1 T 0 d501_l0 = true := checkDesubChildren_cons_of d505_ok d501_l1_ok
private def d501 : DesubTree := BS 1 d501_l0
private theorem d501_ok : checkDesubTree certSigmaS1Tbl h487_st (A0.setP 0 0) d501 = true := checkDesubTree_branchS_of rfl d501_l0_ok
private def d488_l0 : List DesubTree := d501 :: d488_l1
private theorem d488_l0_ok : checkDesubChildren certSigmaS1Tbl h487_st A0 0 F 0 d488_l0 = true := checkDesubChildren_cons_of d501_ok d488_l1_ok
private def d488 : DesubTree := BP 0 d488_l0
private theorem d488_ok : checkDesubTree certSigmaS1Tbl h487_st A0 d488 = true := checkDesubTree_branchP_of rfl d488_l0_ok
private def h487 : HereWit := HD d488
private theorem h487_ok : checkHereWit certSigmaS1Tbl st_2037 3 [F,T,F,F,T] h487 = true := checkHereWit_deadDesub_of (st' := h487_st) rfl d488_ok
private def h507 : HereWit := (DF 2)
private theorem h507_ok : checkHereWit certSigmaS1Tbl st_2037 3 [F,F,T,F,F,T] h507 = true := rfl
private def t508 : ShortTree := PF
private theorem t508_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,F,F,T,F,F,T] t508 = true := rfl
private def h510 : HereWit := (DF 2)
private theorem h510_ok : checkHereWit certSigmaS1Tbl st_2037 3 [T,F,F,T,F,F,T] h510 = true := rfl
private def t511 : ShortTree := PF
private theorem t511_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,T,F,F,T,F,F,T] t511 = true := rfl
private def h513_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,F,F,T,F]] [] [F])] 7)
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
private theorem h513_ok : checkHereWit certSigmaS1Tbl st_2037 3 [T,T,F,F,T,F,F,T] h513 = true := checkHereWit_deadDesub_of (st' := h513_st) rfl d514_ok
private def h533_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,T,F,F,T,F,F,T,F]] [] [F])] 7)
private def d534_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d534_tl_ok : checkDesubChildren certSigmaS1Tbl h533_st A0 0 F 7 d534_tl = true := rfl
private def d535 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d535_ok : checkDesubTree certSigmaS1Tbl h533_st (A0.setP 0 6) d535 = true := rfl
private def d534_l6 : List DesubTree := d535 :: d534_tl
private theorem d534_l6_ok : checkDesubChildren certSigmaS1Tbl h533_st A0 0 F 6 d534_l6 = true := checkDesubChildren_cons_of d535_ok d534_tl_ok
private def d536 : DesubTree := (DR 0)
private theorem d536_ok : checkDesubTree certSigmaS1Tbl h533_st (A0.setP 0 5) d536 = true := rfl
private def d534_l5 : List DesubTree := d536 :: d534_l6
private theorem d534_l5_ok : checkDesubChildren certSigmaS1Tbl h533_st A0 0 F 5 d534_l5 = true := checkDesubChildren_cons_of d536_ok d534_l6_ok
private def d537 : DesubTree := (DR 0)
private theorem d537_ok : checkDesubTree certSigmaS1Tbl h533_st (A0.setP 0 4) d537 = true := rfl
private def d534_l4 : List DesubTree := d537 :: d534_l5
private theorem d534_l4_ok : checkDesubChildren certSigmaS1Tbl h533_st A0 0 F 4 d534_l4 = true := checkDesubChildren_cons_of d537_ok d534_l5_ok
private def d538 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d538_ok : checkDesubTree certSigmaS1Tbl h533_st (A0.setP 0 3) d538 = true := rfl
private def d534_l3 : List DesubTree := d538 :: d534_l4
private theorem d534_l3_ok : checkDesubChildren certSigmaS1Tbl h533_st A0 0 F 3 d534_l3 = true := checkDesubChildren_cons_of d538_ok d534_l4_ok
private def d539 : DesubTree := (DR 0)
private theorem d539_ok : checkDesubTree certSigmaS1Tbl h533_st (A0.setP 0 2) d539 = true := rfl
private def d534_l2 : List DesubTree := d539 :: d534_l3
private theorem d534_l2_ok : checkDesubChildren certSigmaS1Tbl h533_st A0 0 F 2 d534_l2 = true := checkDesubChildren_cons_of d539_ok d534_l3_ok
private def d540_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d540_tl_ok : checkDesubChildren certSigmaS1Tbl h533_st (A0.setP 0 1) 1 T 6 d540_tl = true := rfl
private def d541 : DesubTree := (DG 0 0)
private theorem d541_ok : checkDesubTree certSigmaS1Tbl h533_st ((A0.setP 0 1).setS 1 5) d541 = true := rfl
private def d540_l5 : List DesubTree := d541 :: d540_tl
private theorem d540_l5_ok : checkDesubChildren certSigmaS1Tbl h533_st (A0.setP 0 1) 1 T 5 d540_l5 = true := checkDesubChildren_cons_of d541_ok d540_tl_ok
private def d542 : DesubTree := (DG 0 0)
private theorem d542_ok : checkDesubTree certSigmaS1Tbl h533_st ((A0.setP 0 1).setS 1 4) d542 = true := rfl
private def d540_l4 : List DesubTree := d542 :: d540_l5
private theorem d540_l4_ok : checkDesubChildren certSigmaS1Tbl h533_st (A0.setP 0 1) 1 T 4 d540_l4 = true := checkDesubChildren_cons_of d542_ok d540_l5_ok
private def d543 : DesubTree := (DG 0 0)
private theorem d543_ok : checkDesubTree certSigmaS1Tbl h533_st ((A0.setP 0 1).setS 1 3) d543 = true := rfl
private def d540_l3 : List DesubTree := d543 :: d540_l4
private theorem d540_l3_ok : checkDesubChildren certSigmaS1Tbl h533_st (A0.setP 0 1) 1 T 3 d540_l3 = true := checkDesubChildren_cons_of d543_ok d540_l4_ok
private def d544 : DesubTree := (DG 0 0)
private theorem d544_ok : checkDesubTree certSigmaS1Tbl h533_st ((A0.setP 0 1).setS 1 2) d544 = true := rfl
private def d540_l2 : List DesubTree := d544 :: d540_l3
private theorem d540_l2_ok : checkDesubChildren certSigmaS1Tbl h533_st (A0.setP 0 1) 1 T 2 d540_l2 = true := checkDesubChildren_cons_of d544_ok d540_l3_ok
private def d545 : DesubTree := (DG 0 0)
private theorem d545_ok : checkDesubTree certSigmaS1Tbl h533_st ((A0.setP 0 1).setS 1 1) d545 = true := rfl
private def d540_l1 : List DesubTree := d545 :: d540_l2
private theorem d540_l1_ok : checkDesubChildren certSigmaS1Tbl h533_st (A0.setP 0 1) 1 T 1 d540_l1 = true := checkDesubChildren_cons_of d545_ok d540_l2_ok
private def d546 : DesubTree := (DG 0 0)
private theorem d546_ok : checkDesubTree certSigmaS1Tbl h533_st ((A0.setP 0 1).setS 1 0) d546 = true := rfl
private def d540_l0 : List DesubTree := d546 :: d540_l1
private theorem d540_l0_ok : checkDesubChildren certSigmaS1Tbl h533_st (A0.setP 0 1) 1 T 0 d540_l0 = true := checkDesubChildren_cons_of d546_ok d540_l1_ok
private def d540 : DesubTree := BS 1 d540_l0
private theorem d540_ok : checkDesubTree certSigmaS1Tbl h533_st (A0.setP 0 1) d540 = true := checkDesubTree_branchS_of rfl d540_l0_ok
private def d534_l1 : List DesubTree := d540 :: d534_l2
private theorem d534_l1_ok : checkDesubChildren certSigmaS1Tbl h533_st A0 0 F 1 d534_l1 = true := checkDesubChildren_cons_of d540_ok d534_l2_ok
private def d547_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d547_tl_ok : checkDesubChildren certSigmaS1Tbl h533_st (A0.setP 0 0) 1 T 4 d547_tl = true := rfl
private def d548 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d548_ok : checkDesubTree certSigmaS1Tbl h533_st ((A0.setP 0 0).setS 1 3) d548 = true := rfl
private def d547_l3 : List DesubTree := d548 :: d547_tl
private theorem d547_l3_ok : checkDesubChildren certSigmaS1Tbl h533_st (A0.setP 0 0) 1 T 3 d547_l3 = true := checkDesubChildren_cons_of d548_ok d547_tl_ok
private def d549 : DesubTree := (DG 0 0)
private theorem d549_ok : checkDesubTree certSigmaS1Tbl h533_st ((A0.setP 0 0).setS 1 2) d549 = true := rfl
private def d547_l2 : List DesubTree := d549 :: d547_l3
private theorem d547_l2_ok : checkDesubChildren certSigmaS1Tbl h533_st (A0.setP 0 0) 1 T 2 d547_l2 = true := checkDesubChildren_cons_of d549_ok d547_l3_ok
private def d550 : DesubTree := (DG 0 0)
private theorem d550_ok : checkDesubTree certSigmaS1Tbl h533_st ((A0.setP 0 0).setS 1 1) d550 = true := rfl
private def d547_l1 : List DesubTree := d550 :: d547_l2
private theorem d547_l1_ok : checkDesubChildren certSigmaS1Tbl h533_st (A0.setP 0 0) 1 T 1 d547_l1 = true := checkDesubChildren_cons_of d550_ok d547_l2_ok
private def d551 : DesubTree := (DG 0 0)
private theorem d551_ok : checkDesubTree certSigmaS1Tbl h533_st ((A0.setP 0 0).setS 1 0) d551 = true := rfl
private def d547_l0 : List DesubTree := d551 :: d547_l1
private theorem d547_l0_ok : checkDesubChildren certSigmaS1Tbl h533_st (A0.setP 0 0) 1 T 0 d547_l0 = true := checkDesubChildren_cons_of d551_ok d547_l1_ok
private def d547 : DesubTree := BS 1 d547_l0
private theorem d547_ok : checkDesubTree certSigmaS1Tbl h533_st (A0.setP 0 0) d547 = true := checkDesubTree_branchS_of rfl d547_l0_ok
private def d534_l0 : List DesubTree := d547 :: d534_l1
private theorem d534_l0_ok : checkDesubChildren certSigmaS1Tbl h533_st A0 0 F 0 d534_l0 = true := checkDesubChildren_cons_of d547_ok d534_l1_ok
private def d534 : DesubTree := BP 0 d534_l0
private theorem d534_ok : checkDesubTree certSigmaS1Tbl h533_st A0 d534 = true := checkDesubTree_branchP_of rfl d534_l0_ok
private def h533 : HereWit := HD d534
private theorem h533_ok : checkHereWit certSigmaS1Tbl st_2037 3 [F,T,T,F,F,T,F,F,T] h533 = true := checkHereWit_deadDesub_of (st' := h533_st) rfl d534_ok
private def h553 : HereWit := (DF 2)
private theorem h553_ok : checkHereWit certSigmaS1Tbl st_2037 3 [F,F,T,T,F,F,T,F,F,T] h553 = true := rfl
private def t554 : ShortTree := PF
private theorem t554_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,F,F,T,T,F,F,T,F,F,T] t554 = true := rfl
private def h556_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F])] 7)
private def d557_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d557_tl_ok : checkDesubChildren certSigmaS1Tbl h556_st A0 0 F 7 d557_tl = true := rfl
private def d558 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d558_ok : checkDesubTree certSigmaS1Tbl h556_st (A0.setP 0 6) d558 = true := rfl
private def d557_l6 : List DesubTree := d558 :: d557_tl
private theorem d557_l6_ok : checkDesubChildren certSigmaS1Tbl h556_st A0 0 F 6 d557_l6 = true := checkDesubChildren_cons_of d558_ok d557_tl_ok
private def d559 : DesubTree := (DR 0)
private theorem d559_ok : checkDesubTree certSigmaS1Tbl h556_st (A0.setP 0 5) d559 = true := rfl
private def d557_l5 : List DesubTree := d559 :: d557_l6
private theorem d557_l5_ok : checkDesubChildren certSigmaS1Tbl h556_st A0 0 F 5 d557_l5 = true := checkDesubChildren_cons_of d559_ok d557_l6_ok
private def d560 : DesubTree := (DR 0)
private theorem d560_ok : checkDesubTree certSigmaS1Tbl h556_st (A0.setP 0 4) d560 = true := rfl
private def d557_l4 : List DesubTree := d560 :: d557_l5
private theorem d557_l4_ok : checkDesubChildren certSigmaS1Tbl h556_st A0 0 F 4 d557_l4 = true := checkDesubChildren_cons_of d560_ok d557_l5_ok
private def d561 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d561_ok : checkDesubTree certSigmaS1Tbl h556_st (A0.setP 0 3) d561 = true := rfl
private def d557_l3 : List DesubTree := d561 :: d557_l4
private theorem d557_l3_ok : checkDesubChildren certSigmaS1Tbl h556_st A0 0 F 3 d557_l3 = true := checkDesubChildren_cons_of d561_ok d557_l4_ok
private def d562 : DesubTree := (DR 0)
private theorem d562_ok : checkDesubTree certSigmaS1Tbl h556_st (A0.setP 0 2) d562 = true := rfl
private def d557_l2 : List DesubTree := d562 :: d557_l3
private theorem d557_l2_ok : checkDesubChildren certSigmaS1Tbl h556_st A0 0 F 2 d557_l2 = true := checkDesubChildren_cons_of d562_ok d557_l3_ok
private def d563_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d563_tl_ok : checkDesubChildren certSigmaS1Tbl h556_st (A0.setP 0 1) 1 T 6 d563_tl = true := rfl
private def d564 : DesubTree := (DG 0 0)
private theorem d564_ok : checkDesubTree certSigmaS1Tbl h556_st ((A0.setP 0 1).setS 1 5) d564 = true := rfl
private def d563_l5 : List DesubTree := d564 :: d563_tl
private theorem d563_l5_ok : checkDesubChildren certSigmaS1Tbl h556_st (A0.setP 0 1) 1 T 5 d563_l5 = true := checkDesubChildren_cons_of d564_ok d563_tl_ok
private def d565 : DesubTree := (DG 0 0)
private theorem d565_ok : checkDesubTree certSigmaS1Tbl h556_st ((A0.setP 0 1).setS 1 4) d565 = true := rfl
private def d563_l4 : List DesubTree := d565 :: d563_l5
private theorem d563_l4_ok : checkDesubChildren certSigmaS1Tbl h556_st (A0.setP 0 1) 1 T 4 d563_l4 = true := checkDesubChildren_cons_of d565_ok d563_l5_ok
private def d566 : DesubTree := (DG 0 0)
private theorem d566_ok : checkDesubTree certSigmaS1Tbl h556_st ((A0.setP 0 1).setS 1 3) d566 = true := rfl
private def d563_l3 : List DesubTree := d566 :: d563_l4
private theorem d563_l3_ok : checkDesubChildren certSigmaS1Tbl h556_st (A0.setP 0 1) 1 T 3 d563_l3 = true := checkDesubChildren_cons_of d566_ok d563_l4_ok
private def d567 : DesubTree := (DG 0 0)
private theorem d567_ok : checkDesubTree certSigmaS1Tbl h556_st ((A0.setP 0 1).setS 1 2) d567 = true := rfl
private def d563_l2 : List DesubTree := d567 :: d563_l3
private theorem d563_l2_ok : checkDesubChildren certSigmaS1Tbl h556_st (A0.setP 0 1) 1 T 2 d563_l2 = true := checkDesubChildren_cons_of d567_ok d563_l3_ok
private def d568 : DesubTree := (DG 0 0)
private theorem d568_ok : checkDesubTree certSigmaS1Tbl h556_st ((A0.setP 0 1).setS 1 1) d568 = true := rfl
private def d563_l1 : List DesubTree := d568 :: d563_l2
private theorem d563_l1_ok : checkDesubChildren certSigmaS1Tbl h556_st (A0.setP 0 1) 1 T 1 d563_l1 = true := checkDesubChildren_cons_of d568_ok d563_l2_ok
private def d569 : DesubTree := (DG 0 0)
private theorem d569_ok : checkDesubTree certSigmaS1Tbl h556_st ((A0.setP 0 1).setS 1 0) d569 = true := rfl
private def d563_l0 : List DesubTree := d569 :: d563_l1
private theorem d563_l0_ok : checkDesubChildren certSigmaS1Tbl h556_st (A0.setP 0 1) 1 T 0 d563_l0 = true := checkDesubChildren_cons_of d569_ok d563_l1_ok
private def d563 : DesubTree := BS 1 d563_l0
private theorem d563_ok : checkDesubTree certSigmaS1Tbl h556_st (A0.setP 0 1) d563 = true := checkDesubTree_branchS_of rfl d563_l0_ok
private def d557_l1 : List DesubTree := d563 :: d557_l2
private theorem d557_l1_ok : checkDesubChildren certSigmaS1Tbl h556_st A0 0 F 1 d557_l1 = true := checkDesubChildren_cons_of d563_ok d557_l2_ok
private def d570_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d570_tl_ok : checkDesubChildren certSigmaS1Tbl h556_st (A0.setP 0 0) 1 T 4 d570_tl = true := rfl
private def d571 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d571_ok : checkDesubTree certSigmaS1Tbl h556_st ((A0.setP 0 0).setS 1 3) d571 = true := rfl
private def d570_l3 : List DesubTree := d571 :: d570_tl
private theorem d570_l3_ok : checkDesubChildren certSigmaS1Tbl h556_st (A0.setP 0 0) 1 T 3 d570_l3 = true := checkDesubChildren_cons_of d571_ok d570_tl_ok
private def d572 : DesubTree := (DG 0 0)
private theorem d572_ok : checkDesubTree certSigmaS1Tbl h556_st ((A0.setP 0 0).setS 1 2) d572 = true := rfl
private def d570_l2 : List DesubTree := d572 :: d570_l3
private theorem d570_l2_ok : checkDesubChildren certSigmaS1Tbl h556_st (A0.setP 0 0) 1 T 2 d570_l2 = true := checkDesubChildren_cons_of d572_ok d570_l3_ok
private def d573 : DesubTree := (DG 0 0)
private theorem d573_ok : checkDesubTree certSigmaS1Tbl h556_st ((A0.setP 0 0).setS 1 1) d573 = true := rfl
private def d570_l1 : List DesubTree := d573 :: d570_l2
private theorem d570_l1_ok : checkDesubChildren certSigmaS1Tbl h556_st (A0.setP 0 0) 1 T 1 d570_l1 = true := checkDesubChildren_cons_of d573_ok d570_l2_ok
private def d574 : DesubTree := (DG 0 0)
private theorem d574_ok : checkDesubTree certSigmaS1Tbl h556_st ((A0.setP 0 0).setS 1 0) d574 = true := rfl
private def d570_l0 : List DesubTree := d574 :: d570_l1
private theorem d570_l0_ok : checkDesubChildren certSigmaS1Tbl h556_st (A0.setP 0 0) 1 T 0 d570_l0 = true := checkDesubChildren_cons_of d574_ok d570_l1_ok
private def d570 : DesubTree := BS 1 d570_l0
private theorem d570_ok : checkDesubTree certSigmaS1Tbl h556_st (A0.setP 0 0) d570 = true := checkDesubTree_branchS_of rfl d570_l0_ok
private def d557_l0 : List DesubTree := d570 :: d557_l1
private theorem d557_l0_ok : checkDesubChildren certSigmaS1Tbl h556_st A0 0 F 0 d557_l0 = true := checkDesubChildren_cons_of d570_ok d557_l1_ok
private def d557 : DesubTree := BP 0 d557_l0
private theorem d557_ok : checkDesubTree certSigmaS1Tbl h556_st A0 d557 = true := checkDesubTree_branchP_of rfl d557_l0_ok
private def h556 : HereWit := HD d557
private theorem h556_ok : checkHereWit certSigmaS1Tbl st_2037 3 [T,F,F,T,T,F,F,T,F,F,T] h556 = true := checkHereWit_deadDesub_of (st' := h556_st) rfl d557_ok
private def h576_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F])] 7)
private def d577_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d577_tl_ok : checkDesubChildren certSigmaS1Tbl h576_st A0 0 F 7 d577_tl = true := rfl
private def d578 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d578_ok : checkDesubTree certSigmaS1Tbl h576_st (A0.setP 0 6) d578 = true := rfl
private def d577_l6 : List DesubTree := d578 :: d577_tl
private theorem d577_l6_ok : checkDesubChildren certSigmaS1Tbl h576_st A0 0 F 6 d577_l6 = true := checkDesubChildren_cons_of d578_ok d577_tl_ok
private def d579 : DesubTree := (DR 0)
private theorem d579_ok : checkDesubTree certSigmaS1Tbl h576_st (A0.setP 0 5) d579 = true := rfl
private def d577_l5 : List DesubTree := d579 :: d577_l6
private theorem d577_l5_ok : checkDesubChildren certSigmaS1Tbl h576_st A0 0 F 5 d577_l5 = true := checkDesubChildren_cons_of d579_ok d577_l6_ok
private def d580 : DesubTree := (DR 0)
private theorem d580_ok : checkDesubTree certSigmaS1Tbl h576_st (A0.setP 0 4) d580 = true := rfl
private def d577_l4 : List DesubTree := d580 :: d577_l5
private theorem d577_l4_ok : checkDesubChildren certSigmaS1Tbl h576_st A0 0 F 4 d577_l4 = true := checkDesubChildren_cons_of d580_ok d577_l5_ok
private def d581 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d581_ok : checkDesubTree certSigmaS1Tbl h576_st (A0.setP 0 3) d581 = true := rfl
private def d577_l3 : List DesubTree := d581 :: d577_l4
private theorem d577_l3_ok : checkDesubChildren certSigmaS1Tbl h576_st A0 0 F 3 d577_l3 = true := checkDesubChildren_cons_of d581_ok d577_l4_ok
private def d582 : DesubTree := (DR 0)
private theorem d582_ok : checkDesubTree certSigmaS1Tbl h576_st (A0.setP 0 2) d582 = true := rfl
private def d577_l2 : List DesubTree := d582 :: d577_l3
private theorem d577_l2_ok : checkDesubChildren certSigmaS1Tbl h576_st A0 0 F 2 d577_l2 = true := checkDesubChildren_cons_of d582_ok d577_l3_ok
private def d583_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d583_tl_ok : checkDesubChildren certSigmaS1Tbl h576_st (A0.setP 0 1) 1 T 6 d583_tl = true := rfl
private def d584 : DesubTree := (DG 0 0)
private theorem d584_ok : checkDesubTree certSigmaS1Tbl h576_st ((A0.setP 0 1).setS 1 5) d584 = true := rfl
private def d583_l5 : List DesubTree := d584 :: d583_tl
private theorem d583_l5_ok : checkDesubChildren certSigmaS1Tbl h576_st (A0.setP 0 1) 1 T 5 d583_l5 = true := checkDesubChildren_cons_of d584_ok d583_tl_ok
private def d585 : DesubTree := (DG 0 0)
private theorem d585_ok : checkDesubTree certSigmaS1Tbl h576_st ((A0.setP 0 1).setS 1 4) d585 = true := rfl
private def d583_l4 : List DesubTree := d585 :: d583_l5
private theorem d583_l4_ok : checkDesubChildren certSigmaS1Tbl h576_st (A0.setP 0 1) 1 T 4 d583_l4 = true := checkDesubChildren_cons_of d585_ok d583_l5_ok
private def d586 : DesubTree := (DG 0 0)
private theorem d586_ok : checkDesubTree certSigmaS1Tbl h576_st ((A0.setP 0 1).setS 1 3) d586 = true := rfl
private def d583_l3 : List DesubTree := d586 :: d583_l4
private theorem d583_l3_ok : checkDesubChildren certSigmaS1Tbl h576_st (A0.setP 0 1) 1 T 3 d583_l3 = true := checkDesubChildren_cons_of d586_ok d583_l4_ok
private def d587 : DesubTree := (DG 0 0)
private theorem d587_ok : checkDesubTree certSigmaS1Tbl h576_st ((A0.setP 0 1).setS 1 2) d587 = true := rfl
private def d583_l2 : List DesubTree := d587 :: d583_l3
private theorem d583_l2_ok : checkDesubChildren certSigmaS1Tbl h576_st (A0.setP 0 1) 1 T 2 d583_l2 = true := checkDesubChildren_cons_of d587_ok d583_l3_ok
private def d588 : DesubTree := (DG 0 0)
private theorem d588_ok : checkDesubTree certSigmaS1Tbl h576_st ((A0.setP 0 1).setS 1 1) d588 = true := rfl
private def d583_l1 : List DesubTree := d588 :: d583_l2
private theorem d583_l1_ok : checkDesubChildren certSigmaS1Tbl h576_st (A0.setP 0 1) 1 T 1 d583_l1 = true := checkDesubChildren_cons_of d588_ok d583_l2_ok
private def d589 : DesubTree := (DG 0 0)
private theorem d589_ok : checkDesubTree certSigmaS1Tbl h576_st ((A0.setP 0 1).setS 1 0) d589 = true := rfl
private def d583_l0 : List DesubTree := d589 :: d583_l1
private theorem d583_l0_ok : checkDesubChildren certSigmaS1Tbl h576_st (A0.setP 0 1) 1 T 0 d583_l0 = true := checkDesubChildren_cons_of d589_ok d583_l1_ok
private def d583 : DesubTree := BS 1 d583_l0
private theorem d583_ok : checkDesubTree certSigmaS1Tbl h576_st (A0.setP 0 1) d583 = true := checkDesubTree_branchS_of rfl d583_l0_ok
private def d577_l1 : List DesubTree := d583 :: d577_l2
private theorem d577_l1_ok : checkDesubChildren certSigmaS1Tbl h576_st A0 0 F 1 d577_l1 = true := checkDesubChildren_cons_of d583_ok d577_l2_ok
private def d590_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d590_tl_ok : checkDesubChildren certSigmaS1Tbl h576_st (A0.setP 0 0) 1 T 4 d590_tl = true := rfl
private def d591 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d591_ok : checkDesubTree certSigmaS1Tbl h576_st ((A0.setP 0 0).setS 1 3) d591 = true := rfl
private def d590_l3 : List DesubTree := d591 :: d590_tl
private theorem d590_l3_ok : checkDesubChildren certSigmaS1Tbl h576_st (A0.setP 0 0) 1 T 3 d590_l3 = true := checkDesubChildren_cons_of d591_ok d590_tl_ok
private def d592 : DesubTree := (DG 0 0)
private theorem d592_ok : checkDesubTree certSigmaS1Tbl h576_st ((A0.setP 0 0).setS 1 2) d592 = true := rfl
private def d590_l2 : List DesubTree := d592 :: d590_l3
private theorem d590_l2_ok : checkDesubChildren certSigmaS1Tbl h576_st (A0.setP 0 0) 1 T 2 d590_l2 = true := checkDesubChildren_cons_of d592_ok d590_l3_ok
private def d593 : DesubTree := (DG 0 0)
private theorem d593_ok : checkDesubTree certSigmaS1Tbl h576_st ((A0.setP 0 0).setS 1 1) d593 = true := rfl
private def d590_l1 : List DesubTree := d593 :: d590_l2
private theorem d590_l1_ok : checkDesubChildren certSigmaS1Tbl h576_st (A0.setP 0 0) 1 T 1 d590_l1 = true := checkDesubChildren_cons_of d593_ok d590_l2_ok
private def d594 : DesubTree := (DG 0 0)
private theorem d594_ok : checkDesubTree certSigmaS1Tbl h576_st ((A0.setP 0 0).setS 1 0) d594 = true := rfl
private def d590_l0 : List DesubTree := d594 :: d590_l1
private theorem d590_l0_ok : checkDesubChildren certSigmaS1Tbl h576_st (A0.setP 0 0) 1 T 0 d590_l0 = true := checkDesubChildren_cons_of d594_ok d590_l1_ok
private def d590 : DesubTree := BS 1 d590_l0
private theorem d590_ok : checkDesubTree certSigmaS1Tbl h576_st (A0.setP 0 0) d590 = true := checkDesubTree_branchS_of rfl d590_l0_ok
private def d577_l0 : List DesubTree := d590 :: d577_l1
private theorem d577_l0_ok : checkDesubChildren certSigmaS1Tbl h576_st A0 0 F 0 d577_l0 = true := checkDesubChildren_cons_of d590_ok d577_l1_ok
private def d577 : DesubTree := BP 0 d577_l0
private theorem d577_ok : checkDesubTree certSigmaS1Tbl h576_st A0 d577 = true := checkDesubTree_branchP_of rfl d577_l0_ok
private def h576 : HereWit := HD d577
private theorem h576_ok : checkHereWit certSigmaS1Tbl st_2037 3 [F,T,F,F,T,T,F,F,T,F,F,T] h576 = true := checkHereWit_deadDesub_of (st' := h576_st) rfl d577_ok
private def t575 : ShortTree := SL h576
private theorem t575_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,T,F,F,T,T,F,F,T,F,F,T] t575 = true := checkShortTree_leaf_of rfl h576_ok
private def t595 : ShortTree := (SL (HS (SW 2414 0 1 2 0 [2,0,1,3,5,4,6,7,8])))
private theorem t595_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,T,F,F,T,T,F,F,T,F,F,T] t595 = true := rfl
private def t555 : ShortTree := SN (some h556) t575 t595
private theorem t555_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,F,F,T,T,F,F,T,F,F,T] t555 = true := checkShortTree_node_of h556_ok t575_ok t595_ok
private def t552 : ShortTree := SN (some h553) t554 t555
private theorem t552_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,F,T,T,F,F,T,F,F,T] t552 = true := checkShortTree_node_of h553_ok t554_ok t555_ok
private def t596 : ShortTree := PF
private theorem t596_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,F,T,T,F,F,T,F,F,T] t596 = true := rfl
private def t532 : ShortTree := SN (some h533) t552 t596
private theorem t532_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,T,T,F,F,T,F,F,T] t532 = true := checkShortTree_node_of h533_ok t552_ok t596_ok
private def t597 : ShortTree := PF
private theorem t597_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,T,T,F,F,T,F,F,T] t597 = true := rfl
private def t512 : ShortTree := SN (some h513) t532 t597
private theorem t512_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,T,F,F,T,F,F,T] t512 = true := checkShortTree_node_of h513_ok t532_ok t597_ok
private def t509 : ShortTree := SN (some h510) t511 t512
private theorem t509_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,F,F,T,F,F,T] t509 = true := checkShortTree_node_of h510_ok t511_ok t512_ok
private def t506 : ShortTree := SN (some h507) t508 t509
private theorem t506_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,F,T,F,F,T] t506 = true := checkShortTree_node_of h507_ok t508_ok t509_ok
private def t598 : ShortTree := PF
private theorem t598_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,F,T,F,F,T] t598 = true := rfl
private def t486 : ShortTree := SN (some h487) t506 t598
private theorem t486_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,T,F,F,T] t486 = true := checkShortTree_node_of h487_ok t506_ok t598_ok
private def h600 : HereWit := (HS (SW 2415 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h600_ok : checkHereWit certSigmaS1Tbl st_2037 3 [T,T,F,F,T] h600 = true := rfl
private def h602 : HereWit := (HS (SW 2416 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h602_ok : checkHereWit certSigmaS1Tbl st_2037 3 [F,T,T,F,F,T] h602 = true := rfl
private def h604 : HereWit := (DF 2)
private theorem h604_ok : checkHereWit certSigmaS1Tbl st_2037 3 [F,F,T,T,F,F,T] h604 = true := rfl
private def t605 : ShortTree := PF
private theorem t605_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,F,F,T,T,F,F,T] t605 = true := rfl
private def h607_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,T,F,F,T,F]] [] [F])] 7)
private def d608_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d608_tl_ok : checkDesubChildren certSigmaS1Tbl h607_st A0 0 F 7 d608_tl = true := rfl
private def d609 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d609_ok : checkDesubTree certSigmaS1Tbl h607_st (A0.setP 0 6) d609 = true := rfl
private def d608_l6 : List DesubTree := d609 :: d608_tl
private theorem d608_l6_ok : checkDesubChildren certSigmaS1Tbl h607_st A0 0 F 6 d608_l6 = true := checkDesubChildren_cons_of d609_ok d608_tl_ok
private def d610 : DesubTree := (DR 0)
private theorem d610_ok : checkDesubTree certSigmaS1Tbl h607_st (A0.setP 0 5) d610 = true := rfl
private def d608_l5 : List DesubTree := d610 :: d608_l6
private theorem d608_l5_ok : checkDesubChildren certSigmaS1Tbl h607_st A0 0 F 5 d608_l5 = true := checkDesubChildren_cons_of d610_ok d608_l6_ok
private def d611 : DesubTree := (DR 0)
private theorem d611_ok : checkDesubTree certSigmaS1Tbl h607_st (A0.setP 0 4) d611 = true := rfl
private def d608_l4 : List DesubTree := d611 :: d608_l5
private theorem d608_l4_ok : checkDesubChildren certSigmaS1Tbl h607_st A0 0 F 4 d608_l4 = true := checkDesubChildren_cons_of d611_ok d608_l5_ok
private def d612 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d612_ok : checkDesubTree certSigmaS1Tbl h607_st (A0.setP 0 3) d612 = true := rfl
private def d608_l3 : List DesubTree := d612 :: d608_l4
private theorem d608_l3_ok : checkDesubChildren certSigmaS1Tbl h607_st A0 0 F 3 d608_l3 = true := checkDesubChildren_cons_of d612_ok d608_l4_ok
private def d613 : DesubTree := (DR 0)
private theorem d613_ok : checkDesubTree certSigmaS1Tbl h607_st (A0.setP 0 2) d613 = true := rfl
private def d608_l2 : List DesubTree := d613 :: d608_l3
private theorem d608_l2_ok : checkDesubChildren certSigmaS1Tbl h607_st A0 0 F 2 d608_l2 = true := checkDesubChildren_cons_of d613_ok d608_l3_ok
private def d614_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d614_tl_ok : checkDesubChildren certSigmaS1Tbl h607_st (A0.setP 0 1) 1 T 6 d614_tl = true := rfl
private def d615 : DesubTree := (DG 0 0)
private theorem d615_ok : checkDesubTree certSigmaS1Tbl h607_st ((A0.setP 0 1).setS 1 5) d615 = true := rfl
private def d614_l5 : List DesubTree := d615 :: d614_tl
private theorem d614_l5_ok : checkDesubChildren certSigmaS1Tbl h607_st (A0.setP 0 1) 1 T 5 d614_l5 = true := checkDesubChildren_cons_of d615_ok d614_tl_ok
private def d616 : DesubTree := (DG 0 0)
private theorem d616_ok : checkDesubTree certSigmaS1Tbl h607_st ((A0.setP 0 1).setS 1 4) d616 = true := rfl
private def d614_l4 : List DesubTree := d616 :: d614_l5
private theorem d614_l4_ok : checkDesubChildren certSigmaS1Tbl h607_st (A0.setP 0 1) 1 T 4 d614_l4 = true := checkDesubChildren_cons_of d616_ok d614_l5_ok
private def d617 : DesubTree := (DG 0 0)
private theorem d617_ok : checkDesubTree certSigmaS1Tbl h607_st ((A0.setP 0 1).setS 1 3) d617 = true := rfl
private def d614_l3 : List DesubTree := d617 :: d614_l4
private theorem d614_l3_ok : checkDesubChildren certSigmaS1Tbl h607_st (A0.setP 0 1) 1 T 3 d614_l3 = true := checkDesubChildren_cons_of d617_ok d614_l4_ok
private def d618 : DesubTree := (DG 0 0)
private theorem d618_ok : checkDesubTree certSigmaS1Tbl h607_st ((A0.setP 0 1).setS 1 2) d618 = true := rfl
private def d614_l2 : List DesubTree := d618 :: d614_l3
private theorem d614_l2_ok : checkDesubChildren certSigmaS1Tbl h607_st (A0.setP 0 1) 1 T 2 d614_l2 = true := checkDesubChildren_cons_of d618_ok d614_l3_ok
private def d619 : DesubTree := (DG 0 0)
private theorem d619_ok : checkDesubTree certSigmaS1Tbl h607_st ((A0.setP 0 1).setS 1 1) d619 = true := rfl
private def d614_l1 : List DesubTree := d619 :: d614_l2
private theorem d614_l1_ok : checkDesubChildren certSigmaS1Tbl h607_st (A0.setP 0 1) 1 T 1 d614_l1 = true := checkDesubChildren_cons_of d619_ok d614_l2_ok
private def d620 : DesubTree := (DG 0 0)
private theorem d620_ok : checkDesubTree certSigmaS1Tbl h607_st ((A0.setP 0 1).setS 1 0) d620 = true := rfl
private def d614_l0 : List DesubTree := d620 :: d614_l1
private theorem d614_l0_ok : checkDesubChildren certSigmaS1Tbl h607_st (A0.setP 0 1) 1 T 0 d614_l0 = true := checkDesubChildren_cons_of d620_ok d614_l1_ok
private def d614 : DesubTree := BS 1 d614_l0
private theorem d614_ok : checkDesubTree certSigmaS1Tbl h607_st (A0.setP 0 1) d614 = true := checkDesubTree_branchS_of rfl d614_l0_ok
private def d608_l1 : List DesubTree := d614 :: d608_l2
private theorem d608_l1_ok : checkDesubChildren certSigmaS1Tbl h607_st A0 0 F 1 d608_l1 = true := checkDesubChildren_cons_of d614_ok d608_l2_ok
private def d621_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d621_tl_ok : checkDesubChildren certSigmaS1Tbl h607_st (A0.setP 0 0) 1 T 4 d621_tl = true := rfl
private def d622 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d622_ok : checkDesubTree certSigmaS1Tbl h607_st ((A0.setP 0 0).setS 1 3) d622 = true := rfl
private def d621_l3 : List DesubTree := d622 :: d621_tl
private theorem d621_l3_ok : checkDesubChildren certSigmaS1Tbl h607_st (A0.setP 0 0) 1 T 3 d621_l3 = true := checkDesubChildren_cons_of d622_ok d621_tl_ok
private def d623 : DesubTree := (DG 0 0)
private theorem d623_ok : checkDesubTree certSigmaS1Tbl h607_st ((A0.setP 0 0).setS 1 2) d623 = true := rfl
private def d621_l2 : List DesubTree := d623 :: d621_l3
private theorem d621_l2_ok : checkDesubChildren certSigmaS1Tbl h607_st (A0.setP 0 0) 1 T 2 d621_l2 = true := checkDesubChildren_cons_of d623_ok d621_l3_ok
private def d624 : DesubTree := (DG 0 0)
private theorem d624_ok : checkDesubTree certSigmaS1Tbl h607_st ((A0.setP 0 0).setS 1 1) d624 = true := rfl
private def d621_l1 : List DesubTree := d624 :: d621_l2
private theorem d621_l1_ok : checkDesubChildren certSigmaS1Tbl h607_st (A0.setP 0 0) 1 T 1 d621_l1 = true := checkDesubChildren_cons_of d624_ok d621_l2_ok
private def d625 : DesubTree := (DG 0 0)
private theorem d625_ok : checkDesubTree certSigmaS1Tbl h607_st ((A0.setP 0 0).setS 1 0) d625 = true := rfl
private def d621_l0 : List DesubTree := d625 :: d621_l1
private theorem d621_l0_ok : checkDesubChildren certSigmaS1Tbl h607_st (A0.setP 0 0) 1 T 0 d621_l0 = true := checkDesubChildren_cons_of d625_ok d621_l1_ok
private def d621 : DesubTree := BS 1 d621_l0
private theorem d621_ok : checkDesubTree certSigmaS1Tbl h607_st (A0.setP 0 0) d621 = true := checkDesubTree_branchS_of rfl d621_l0_ok
private def d608_l0 : List DesubTree := d621 :: d608_l1
private theorem d608_l0_ok : checkDesubChildren certSigmaS1Tbl h607_st A0 0 F 0 d608_l0 = true := checkDesubChildren_cons_of d621_ok d608_l1_ok
private def d608 : DesubTree := BP 0 d608_l0
private theorem d608_ok : checkDesubTree certSigmaS1Tbl h607_st A0 d608 = true := checkDesubTree_branchP_of rfl d608_l0_ok
private def h607 : HereWit := HD d608
private theorem h607_ok : checkHereWit certSigmaS1Tbl st_2037 3 [T,F,F,T,T,F,F,T] h607 = true := checkHereWit_deadDesub_of (st' := h607_st) rfl d608_ok
private def h627_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,F,T,T,F,F,T,F]] [] [F])] 7)
private def d628_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d628_tl_ok : checkDesubChildren certSigmaS1Tbl h627_st A0 0 F 7 d628_tl = true := rfl
private def d629 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d629_ok : checkDesubTree certSigmaS1Tbl h627_st (A0.setP 0 6) d629 = true := rfl
private def d628_l6 : List DesubTree := d629 :: d628_tl
private theorem d628_l6_ok : checkDesubChildren certSigmaS1Tbl h627_st A0 0 F 6 d628_l6 = true := checkDesubChildren_cons_of d629_ok d628_tl_ok
private def d630 : DesubTree := (DR 0)
private theorem d630_ok : checkDesubTree certSigmaS1Tbl h627_st (A0.setP 0 5) d630 = true := rfl
private def d628_l5 : List DesubTree := d630 :: d628_l6
private theorem d628_l5_ok : checkDesubChildren certSigmaS1Tbl h627_st A0 0 F 5 d628_l5 = true := checkDesubChildren_cons_of d630_ok d628_l6_ok
private def d631 : DesubTree := (DR 0)
private theorem d631_ok : checkDesubTree certSigmaS1Tbl h627_st (A0.setP 0 4) d631 = true := rfl
private def d628_l4 : List DesubTree := d631 :: d628_l5
private theorem d628_l4_ok : checkDesubChildren certSigmaS1Tbl h627_st A0 0 F 4 d628_l4 = true := checkDesubChildren_cons_of d631_ok d628_l5_ok
private def d632 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d632_ok : checkDesubTree certSigmaS1Tbl h627_st (A0.setP 0 3) d632 = true := rfl
private def d628_l3 : List DesubTree := d632 :: d628_l4
private theorem d628_l3_ok : checkDesubChildren certSigmaS1Tbl h627_st A0 0 F 3 d628_l3 = true := checkDesubChildren_cons_of d632_ok d628_l4_ok
private def d633 : DesubTree := (DR 0)
private theorem d633_ok : checkDesubTree certSigmaS1Tbl h627_st (A0.setP 0 2) d633 = true := rfl
private def d628_l2 : List DesubTree := d633 :: d628_l3
private theorem d628_l2_ok : checkDesubChildren certSigmaS1Tbl h627_st A0 0 F 2 d628_l2 = true := checkDesubChildren_cons_of d633_ok d628_l3_ok
private def d634_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d634_tl_ok : checkDesubChildren certSigmaS1Tbl h627_st (A0.setP 0 1) 1 T 6 d634_tl = true := rfl
private def d635 : DesubTree := (DG 0 0)
private theorem d635_ok : checkDesubTree certSigmaS1Tbl h627_st ((A0.setP 0 1).setS 1 5) d635 = true := rfl
private def d634_l5 : List DesubTree := d635 :: d634_tl
private theorem d634_l5_ok : checkDesubChildren certSigmaS1Tbl h627_st (A0.setP 0 1) 1 T 5 d634_l5 = true := checkDesubChildren_cons_of d635_ok d634_tl_ok
private def d636 : DesubTree := (DG 0 0)
private theorem d636_ok : checkDesubTree certSigmaS1Tbl h627_st ((A0.setP 0 1).setS 1 4) d636 = true := rfl
private def d634_l4 : List DesubTree := d636 :: d634_l5
private theorem d634_l4_ok : checkDesubChildren certSigmaS1Tbl h627_st (A0.setP 0 1) 1 T 4 d634_l4 = true := checkDesubChildren_cons_of d636_ok d634_l5_ok
private def d637 : DesubTree := (DG 0 0)
private theorem d637_ok : checkDesubTree certSigmaS1Tbl h627_st ((A0.setP 0 1).setS 1 3) d637 = true := rfl
private def d634_l3 : List DesubTree := d637 :: d634_l4
private theorem d634_l3_ok : checkDesubChildren certSigmaS1Tbl h627_st (A0.setP 0 1) 1 T 3 d634_l3 = true := checkDesubChildren_cons_of d637_ok d634_l4_ok
private def d638 : DesubTree := (DG 0 0)
private theorem d638_ok : checkDesubTree certSigmaS1Tbl h627_st ((A0.setP 0 1).setS 1 2) d638 = true := rfl
private def d634_l2 : List DesubTree := d638 :: d634_l3
private theorem d634_l2_ok : checkDesubChildren certSigmaS1Tbl h627_st (A0.setP 0 1) 1 T 2 d634_l2 = true := checkDesubChildren_cons_of d638_ok d634_l3_ok
private def d639 : DesubTree := (DG 0 0)
private theorem d639_ok : checkDesubTree certSigmaS1Tbl h627_st ((A0.setP 0 1).setS 1 1) d639 = true := rfl
private def d634_l1 : List DesubTree := d639 :: d634_l2
private theorem d634_l1_ok : checkDesubChildren certSigmaS1Tbl h627_st (A0.setP 0 1) 1 T 1 d634_l1 = true := checkDesubChildren_cons_of d639_ok d634_l2_ok
private def d640 : DesubTree := (DG 0 0)
private theorem d640_ok : checkDesubTree certSigmaS1Tbl h627_st ((A0.setP 0 1).setS 1 0) d640 = true := rfl
private def d634_l0 : List DesubTree := d640 :: d634_l1
private theorem d634_l0_ok : checkDesubChildren certSigmaS1Tbl h627_st (A0.setP 0 1) 1 T 0 d634_l0 = true := checkDesubChildren_cons_of d640_ok d634_l1_ok
private def d634 : DesubTree := BS 1 d634_l0
private theorem d634_ok : checkDesubTree certSigmaS1Tbl h627_st (A0.setP 0 1) d634 = true := checkDesubTree_branchS_of rfl d634_l0_ok
private def d628_l1 : List DesubTree := d634 :: d628_l2
private theorem d628_l1_ok : checkDesubChildren certSigmaS1Tbl h627_st A0 0 F 1 d628_l1 = true := checkDesubChildren_cons_of d634_ok d628_l2_ok
private def d641_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d641_tl_ok : checkDesubChildren certSigmaS1Tbl h627_st (A0.setP 0 0) 1 T 4 d641_tl = true := rfl
private def d642 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d642_ok : checkDesubTree certSigmaS1Tbl h627_st ((A0.setP 0 0).setS 1 3) d642 = true := rfl
private def d641_l3 : List DesubTree := d642 :: d641_tl
private theorem d641_l3_ok : checkDesubChildren certSigmaS1Tbl h627_st (A0.setP 0 0) 1 T 3 d641_l3 = true := checkDesubChildren_cons_of d642_ok d641_tl_ok
private def d643 : DesubTree := (DG 0 0)
private theorem d643_ok : checkDesubTree certSigmaS1Tbl h627_st ((A0.setP 0 0).setS 1 2) d643 = true := rfl
private def d641_l2 : List DesubTree := d643 :: d641_l3
private theorem d641_l2_ok : checkDesubChildren certSigmaS1Tbl h627_st (A0.setP 0 0) 1 T 2 d641_l2 = true := checkDesubChildren_cons_of d643_ok d641_l3_ok
private def d644 : DesubTree := (DG 0 0)
private theorem d644_ok : checkDesubTree certSigmaS1Tbl h627_st ((A0.setP 0 0).setS 1 1) d644 = true := rfl
private def d641_l1 : List DesubTree := d644 :: d641_l2
private theorem d641_l1_ok : checkDesubChildren certSigmaS1Tbl h627_st (A0.setP 0 0) 1 T 1 d641_l1 = true := checkDesubChildren_cons_of d644_ok d641_l2_ok
private def d645 : DesubTree := (DG 0 0)
private theorem d645_ok : checkDesubTree certSigmaS1Tbl h627_st ((A0.setP 0 0).setS 1 0) d645 = true := rfl
private def d641_l0 : List DesubTree := d645 :: d641_l1
private theorem d641_l0_ok : checkDesubChildren certSigmaS1Tbl h627_st (A0.setP 0 0) 1 T 0 d641_l0 = true := checkDesubChildren_cons_of d645_ok d641_l1_ok
private def d641 : DesubTree := BS 1 d641_l0
private theorem d641_ok : checkDesubTree certSigmaS1Tbl h627_st (A0.setP 0 0) d641 = true := checkDesubTree_branchS_of rfl d641_l0_ok
private def d628_l0 : List DesubTree := d641 :: d628_l1
private theorem d628_l0_ok : checkDesubChildren certSigmaS1Tbl h627_st A0 0 F 0 d628_l0 = true := checkDesubChildren_cons_of d641_ok d628_l1_ok
private def d628 : DesubTree := BP 0 d628_l0
private theorem d628_ok : checkDesubTree certSigmaS1Tbl h627_st A0 d628 = true := checkDesubTree_branchP_of rfl d628_l0_ok
private def h627 : HereWit := HD d628
private theorem h627_ok : checkHereWit certSigmaS1Tbl st_2037 3 [F,T,F,F,T,T,F,F,T] h627 = true := checkHereWit_deadDesub_of (st' := h627_st) rfl d628_ok
private def h647 : HereWit := (DF 2)
private theorem h647_ok : checkHereWit certSigmaS1Tbl st_2037 3 [F,F,T,F,F,T,T,F,F,T] h647 = true := rfl
private def t648 : ShortTree := PF
private theorem t648_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,F,F,T,F,F,T,T,F,F,T] t648 = true := rfl
private def h650 : HereWit := (DF 2)
private theorem h650_ok : checkHereWit certSigmaS1Tbl st_2037 3 [T,F,F,T,F,F,T,T,F,F,T] h650 = true := rfl
private def t651 : ShortTree := PF
private theorem t651_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,T,F,F,T,F,F,T,T,F,F,T] t651 = true := rfl
private def h653_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,F,F,T,T,F,F,T,F]] [] [F])] 7)
private def d654_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d654_tl_ok : checkDesubChildren certSigmaS1Tbl h653_st A0 0 F 7 d654_tl = true := rfl
private def d655 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d655_ok : checkDesubTree certSigmaS1Tbl h653_st (A0.setP 0 6) d655 = true := rfl
private def d654_l6 : List DesubTree := d655 :: d654_tl
private theorem d654_l6_ok : checkDesubChildren certSigmaS1Tbl h653_st A0 0 F 6 d654_l6 = true := checkDesubChildren_cons_of d655_ok d654_tl_ok
private def d656 : DesubTree := (DR 0)
private theorem d656_ok : checkDesubTree certSigmaS1Tbl h653_st (A0.setP 0 5) d656 = true := rfl
private def d654_l5 : List DesubTree := d656 :: d654_l6
private theorem d654_l5_ok : checkDesubChildren certSigmaS1Tbl h653_st A0 0 F 5 d654_l5 = true := checkDesubChildren_cons_of d656_ok d654_l6_ok
private def d657 : DesubTree := (DR 0)
private theorem d657_ok : checkDesubTree certSigmaS1Tbl h653_st (A0.setP 0 4) d657 = true := rfl
private def d654_l4 : List DesubTree := d657 :: d654_l5
private theorem d654_l4_ok : checkDesubChildren certSigmaS1Tbl h653_st A0 0 F 4 d654_l4 = true := checkDesubChildren_cons_of d657_ok d654_l5_ok
private def d658 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d658_ok : checkDesubTree certSigmaS1Tbl h653_st (A0.setP 0 3) d658 = true := rfl
private def d654_l3 : List DesubTree := d658 :: d654_l4
private theorem d654_l3_ok : checkDesubChildren certSigmaS1Tbl h653_st A0 0 F 3 d654_l3 = true := checkDesubChildren_cons_of d658_ok d654_l4_ok
private def d659 : DesubTree := (DR 0)
private theorem d659_ok : checkDesubTree certSigmaS1Tbl h653_st (A0.setP 0 2) d659 = true := rfl
private def d654_l2 : List DesubTree := d659 :: d654_l3
private theorem d654_l2_ok : checkDesubChildren certSigmaS1Tbl h653_st A0 0 F 2 d654_l2 = true := checkDesubChildren_cons_of d659_ok d654_l3_ok
private def d660_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d660_tl_ok : checkDesubChildren certSigmaS1Tbl h653_st (A0.setP 0 1) 1 T 6 d660_tl = true := rfl
private def d661 : DesubTree := (DG 0 0)
private theorem d661_ok : checkDesubTree certSigmaS1Tbl h653_st ((A0.setP 0 1).setS 1 5) d661 = true := rfl
private def d660_l5 : List DesubTree := d661 :: d660_tl
private theorem d660_l5_ok : checkDesubChildren certSigmaS1Tbl h653_st (A0.setP 0 1) 1 T 5 d660_l5 = true := checkDesubChildren_cons_of d661_ok d660_tl_ok
private def d662 : DesubTree := (DG 0 0)
private theorem d662_ok : checkDesubTree certSigmaS1Tbl h653_st ((A0.setP 0 1).setS 1 4) d662 = true := rfl
private def d660_l4 : List DesubTree := d662 :: d660_l5
private theorem d660_l4_ok : checkDesubChildren certSigmaS1Tbl h653_st (A0.setP 0 1) 1 T 4 d660_l4 = true := checkDesubChildren_cons_of d662_ok d660_l5_ok
private def d663 : DesubTree := (DG 0 0)
private theorem d663_ok : checkDesubTree certSigmaS1Tbl h653_st ((A0.setP 0 1).setS 1 3) d663 = true := rfl
private def d660_l3 : List DesubTree := d663 :: d660_l4
private theorem d660_l3_ok : checkDesubChildren certSigmaS1Tbl h653_st (A0.setP 0 1) 1 T 3 d660_l3 = true := checkDesubChildren_cons_of d663_ok d660_l4_ok
private def d664 : DesubTree := (DG 0 0)
private theorem d664_ok : checkDesubTree certSigmaS1Tbl h653_st ((A0.setP 0 1).setS 1 2) d664 = true := rfl
private def d660_l2 : List DesubTree := d664 :: d660_l3
private theorem d660_l2_ok : checkDesubChildren certSigmaS1Tbl h653_st (A0.setP 0 1) 1 T 2 d660_l2 = true := checkDesubChildren_cons_of d664_ok d660_l3_ok
private def d665 : DesubTree := (DG 0 0)
private theorem d665_ok : checkDesubTree certSigmaS1Tbl h653_st ((A0.setP 0 1).setS 1 1) d665 = true := rfl
private def d660_l1 : List DesubTree := d665 :: d660_l2
private theorem d660_l1_ok : checkDesubChildren certSigmaS1Tbl h653_st (A0.setP 0 1) 1 T 1 d660_l1 = true := checkDesubChildren_cons_of d665_ok d660_l2_ok
private def d666 : DesubTree := (DG 0 0)
private theorem d666_ok : checkDesubTree certSigmaS1Tbl h653_st ((A0.setP 0 1).setS 1 0) d666 = true := rfl
private def d660_l0 : List DesubTree := d666 :: d660_l1
private theorem d660_l0_ok : checkDesubChildren certSigmaS1Tbl h653_st (A0.setP 0 1) 1 T 0 d660_l0 = true := checkDesubChildren_cons_of d666_ok d660_l1_ok
private def d660 : DesubTree := BS 1 d660_l0
private theorem d660_ok : checkDesubTree certSigmaS1Tbl h653_st (A0.setP 0 1) d660 = true := checkDesubTree_branchS_of rfl d660_l0_ok
private def d654_l1 : List DesubTree := d660 :: d654_l2
private theorem d654_l1_ok : checkDesubChildren certSigmaS1Tbl h653_st A0 0 F 1 d654_l1 = true := checkDesubChildren_cons_of d660_ok d654_l2_ok
private def d667_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d667_tl_ok : checkDesubChildren certSigmaS1Tbl h653_st (A0.setP 0 0) 1 T 4 d667_tl = true := rfl
private def d668 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d668_ok : checkDesubTree certSigmaS1Tbl h653_st ((A0.setP 0 0).setS 1 3) d668 = true := rfl
private def d667_l3 : List DesubTree := d668 :: d667_tl
private theorem d667_l3_ok : checkDesubChildren certSigmaS1Tbl h653_st (A0.setP 0 0) 1 T 3 d667_l3 = true := checkDesubChildren_cons_of d668_ok d667_tl_ok
private def d669 : DesubTree := (DG 0 0)
private theorem d669_ok : checkDesubTree certSigmaS1Tbl h653_st ((A0.setP 0 0).setS 1 2) d669 = true := rfl
private def d667_l2 : List DesubTree := d669 :: d667_l3
private theorem d667_l2_ok : checkDesubChildren certSigmaS1Tbl h653_st (A0.setP 0 0) 1 T 2 d667_l2 = true := checkDesubChildren_cons_of d669_ok d667_l3_ok
private def d670 : DesubTree := (DG 0 0)
private theorem d670_ok : checkDesubTree certSigmaS1Tbl h653_st ((A0.setP 0 0).setS 1 1) d670 = true := rfl
private def d667_l1 : List DesubTree := d670 :: d667_l2
private theorem d667_l1_ok : checkDesubChildren certSigmaS1Tbl h653_st (A0.setP 0 0) 1 T 1 d667_l1 = true := checkDesubChildren_cons_of d670_ok d667_l2_ok
private def d671 : DesubTree := (DG 0 0)
private theorem d671_ok : checkDesubTree certSigmaS1Tbl h653_st ((A0.setP 0 0).setS 1 0) d671 = true := rfl
private def d667_l0 : List DesubTree := d671 :: d667_l1
private theorem d667_l0_ok : checkDesubChildren certSigmaS1Tbl h653_st (A0.setP 0 0) 1 T 0 d667_l0 = true := checkDesubChildren_cons_of d671_ok d667_l1_ok
private def d667 : DesubTree := BS 1 d667_l0
private theorem d667_ok : checkDesubTree certSigmaS1Tbl h653_st (A0.setP 0 0) d667 = true := checkDesubTree_branchS_of rfl d667_l0_ok
private def d654_l0 : List DesubTree := d667 :: d654_l1
private theorem d654_l0_ok : checkDesubChildren certSigmaS1Tbl h653_st A0 0 F 0 d654_l0 = true := checkDesubChildren_cons_of d667_ok d654_l1_ok
private def d654 : DesubTree := BP 0 d654_l0
private theorem d654_ok : checkDesubTree certSigmaS1Tbl h653_st A0 d654 = true := checkDesubTree_branchP_of rfl d654_l0_ok
private def h653 : HereWit := HD d654
private theorem h653_ok : checkHereWit certSigmaS1Tbl st_2037 3 [T,T,F,F,T,F,F,T,T,F,F,T] h653 = true := checkHereWit_deadDesub_of (st' := h653_st) rfl d654_ok
private def t652 : ShortTree := SL h653
private theorem t652_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,T,F,F,T,F,F,T,T,F,F,T] t652 = true := checkShortTree_leaf_of rfl h653_ok
private def t649 : ShortTree := SN (some h650) t651 t652
private theorem t649_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,F,F,T,F,F,T,T,F,F,T] t649 = true := checkShortTree_node_of h650_ok t651_ok t652_ok
private def t646 : ShortTree := SN (some h647) t648 t649
private theorem t646_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,F,T,F,F,T,T,F,F,T] t646 = true := checkShortTree_node_of h647_ok t648_ok t649_ok
private def t672 : ShortTree := PF
private theorem t672_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,F,T,F,F,T,T,F,F,T] t672 = true := rfl
private def t626 : ShortTree := SN (some h627) t646 t672
private theorem t626_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,T,F,F,T,T,F,F,T] t626 = true := checkShortTree_node_of h627_ok t646_ok t672_ok
private def h674_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F]] [] [F])] 7)
private def d675_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d675_tl_ok : checkDesubChildren certSigmaS1Tbl h674_st A0 0 F 7 d675_tl = true := rfl
private def d676 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d676_ok : checkDesubTree certSigmaS1Tbl h674_st (A0.setP 0 6) d676 = true := rfl
private def d675_l6 : List DesubTree := d676 :: d675_tl
private theorem d675_l6_ok : checkDesubChildren certSigmaS1Tbl h674_st A0 0 F 6 d675_l6 = true := checkDesubChildren_cons_of d676_ok d675_tl_ok
private def d677 : DesubTree := (DR 0)
private theorem d677_ok : checkDesubTree certSigmaS1Tbl h674_st (A0.setP 0 5) d677 = true := rfl
private def d675_l5 : List DesubTree := d677 :: d675_l6
private theorem d675_l5_ok : checkDesubChildren certSigmaS1Tbl h674_st A0 0 F 5 d675_l5 = true := checkDesubChildren_cons_of d677_ok d675_l6_ok
private def d678 : DesubTree := (DR 0)
private theorem d678_ok : checkDesubTree certSigmaS1Tbl h674_st (A0.setP 0 4) d678 = true := rfl
private def d675_l4 : List DesubTree := d678 :: d675_l5
private theorem d675_l4_ok : checkDesubChildren certSigmaS1Tbl h674_st A0 0 F 4 d675_l4 = true := checkDesubChildren_cons_of d678_ok d675_l5_ok
private def d679 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d679_ok : checkDesubTree certSigmaS1Tbl h674_st (A0.setP 0 3) d679 = true := rfl
private def d675_l3 : List DesubTree := d679 :: d675_l4
private theorem d675_l3_ok : checkDesubChildren certSigmaS1Tbl h674_st A0 0 F 3 d675_l3 = true := checkDesubChildren_cons_of d679_ok d675_l4_ok
private def d680 : DesubTree := (DR 0)
private theorem d680_ok : checkDesubTree certSigmaS1Tbl h674_st (A0.setP 0 2) d680 = true := rfl
private def d675_l2 : List DesubTree := d680 :: d675_l3
private theorem d675_l2_ok : checkDesubChildren certSigmaS1Tbl h674_st A0 0 F 2 d675_l2 = true := checkDesubChildren_cons_of d680_ok d675_l3_ok
private def d681_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d681_tl_ok : checkDesubChildren certSigmaS1Tbl h674_st (A0.setP 0 1) 1 T 6 d681_tl = true := rfl
private def d682 : DesubTree := (DG 0 0)
private theorem d682_ok : checkDesubTree certSigmaS1Tbl h674_st ((A0.setP 0 1).setS 1 5) d682 = true := rfl
private def d681_l5 : List DesubTree := d682 :: d681_tl
private theorem d681_l5_ok : checkDesubChildren certSigmaS1Tbl h674_st (A0.setP 0 1) 1 T 5 d681_l5 = true := checkDesubChildren_cons_of d682_ok d681_tl_ok
private def d683 : DesubTree := (DG 0 0)
private theorem d683_ok : checkDesubTree certSigmaS1Tbl h674_st ((A0.setP 0 1).setS 1 4) d683 = true := rfl
private def d681_l4 : List DesubTree := d683 :: d681_l5
private theorem d681_l4_ok : checkDesubChildren certSigmaS1Tbl h674_st (A0.setP 0 1) 1 T 4 d681_l4 = true := checkDesubChildren_cons_of d683_ok d681_l5_ok
private def d684 : DesubTree := (DG 0 0)
private theorem d684_ok : checkDesubTree certSigmaS1Tbl h674_st ((A0.setP 0 1).setS 1 3) d684 = true := rfl
private def d681_l3 : List DesubTree := d684 :: d681_l4
private theorem d681_l3_ok : checkDesubChildren certSigmaS1Tbl h674_st (A0.setP 0 1) 1 T 3 d681_l3 = true := checkDesubChildren_cons_of d684_ok d681_l4_ok
private def d685 : DesubTree := (DG 0 0)
private theorem d685_ok : checkDesubTree certSigmaS1Tbl h674_st ((A0.setP 0 1).setS 1 2) d685 = true := rfl
private def d681_l2 : List DesubTree := d685 :: d681_l3
private theorem d681_l2_ok : checkDesubChildren certSigmaS1Tbl h674_st (A0.setP 0 1) 1 T 2 d681_l2 = true := checkDesubChildren_cons_of d685_ok d681_l3_ok
private def d686 : DesubTree := (DG 0 0)
private theorem d686_ok : checkDesubTree certSigmaS1Tbl h674_st ((A0.setP 0 1).setS 1 1) d686 = true := rfl
private def d681_l1 : List DesubTree := d686 :: d681_l2
private theorem d681_l1_ok : checkDesubChildren certSigmaS1Tbl h674_st (A0.setP 0 1) 1 T 1 d681_l1 = true := checkDesubChildren_cons_of d686_ok d681_l2_ok
private def d687 : DesubTree := (DG 0 0)
private theorem d687_ok : checkDesubTree certSigmaS1Tbl h674_st ((A0.setP 0 1).setS 1 0) d687 = true := rfl
private def d681_l0 : List DesubTree := d687 :: d681_l1
private theorem d681_l0_ok : checkDesubChildren certSigmaS1Tbl h674_st (A0.setP 0 1) 1 T 0 d681_l0 = true := checkDesubChildren_cons_of d687_ok d681_l1_ok
private def d681 : DesubTree := BS 1 d681_l0
private theorem d681_ok : checkDesubTree certSigmaS1Tbl h674_st (A0.setP 0 1) d681 = true := checkDesubTree_branchS_of rfl d681_l0_ok
private def d675_l1 : List DesubTree := d681 :: d675_l2
private theorem d675_l1_ok : checkDesubChildren certSigmaS1Tbl h674_st A0 0 F 1 d675_l1 = true := checkDesubChildren_cons_of d681_ok d675_l2_ok
private def d688_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d688_tl_ok : checkDesubChildren certSigmaS1Tbl h674_st (A0.setP 0 0) 1 T 4 d688_tl = true := rfl
private def d689 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d689_ok : checkDesubTree certSigmaS1Tbl h674_st ((A0.setP 0 0).setS 1 3) d689 = true := rfl
private def d688_l3 : List DesubTree := d689 :: d688_tl
private theorem d688_l3_ok : checkDesubChildren certSigmaS1Tbl h674_st (A0.setP 0 0) 1 T 3 d688_l3 = true := checkDesubChildren_cons_of d689_ok d688_tl_ok
private def d690 : DesubTree := (DG 0 0)
private theorem d690_ok : checkDesubTree certSigmaS1Tbl h674_st ((A0.setP 0 0).setS 1 2) d690 = true := rfl
private def d688_l2 : List DesubTree := d690 :: d688_l3
private theorem d688_l2_ok : checkDesubChildren certSigmaS1Tbl h674_st (A0.setP 0 0) 1 T 2 d688_l2 = true := checkDesubChildren_cons_of d690_ok d688_l3_ok
private def d691 : DesubTree := (DG 0 0)
private theorem d691_ok : checkDesubTree certSigmaS1Tbl h674_st ((A0.setP 0 0).setS 1 1) d691 = true := rfl
private def d688_l1 : List DesubTree := d691 :: d688_l2
private theorem d688_l1_ok : checkDesubChildren certSigmaS1Tbl h674_st (A0.setP 0 0) 1 T 1 d688_l1 = true := checkDesubChildren_cons_of d691_ok d688_l2_ok
private def d692 : DesubTree := (DG 0 0)
private theorem d692_ok : checkDesubTree certSigmaS1Tbl h674_st ((A0.setP 0 0).setS 1 0) d692 = true := rfl
private def d688_l0 : List DesubTree := d692 :: d688_l1
private theorem d688_l0_ok : checkDesubChildren certSigmaS1Tbl h674_st (A0.setP 0 0) 1 T 0 d688_l0 = true := checkDesubChildren_cons_of d692_ok d688_l1_ok
private def d688 : DesubTree := BS 1 d688_l0
private theorem d688_ok : checkDesubTree certSigmaS1Tbl h674_st (A0.setP 0 0) d688 = true := checkDesubTree_branchS_of rfl d688_l0_ok
private def d675_l0 : List DesubTree := d688 :: d675_l1
private theorem d675_l0_ok : checkDesubChildren certSigmaS1Tbl h674_st A0 0 F 0 d675_l0 = true := checkDesubChildren_cons_of d688_ok d675_l1_ok
private def d675 : DesubTree := BP 0 d675_l0
private theorem d675_ok : checkDesubTree certSigmaS1Tbl h674_st A0 d675 = true := checkDesubTree_branchP_of rfl d675_l0_ok
private def h674 : HereWit := HD d675
private theorem h674_ok : checkHereWit certSigmaS1Tbl st_2037 3 [T,T,F,F,T,T,F,F,T] h674 = true := checkHereWit_deadDesub_of (st' := h674_st) rfl d675_ok
private def h694 : HereWit := (DF 2)
private theorem h694_ok : checkHereWit certSigmaS1Tbl st_2037 3 [F,T,T,F,F,T,T,F,F,T] h694 = true := rfl
private def t695 : ShortTree := PF
private theorem t695_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,F,T,T,F,F,T,T,F,F,T] t695 = true := rfl
private def h697_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F])] 7)
private def d698_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d698_tl_ok : checkDesubChildren certSigmaS1Tbl h697_st A0 0 F 7 d698_tl = true := rfl
private def d699 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d699_ok : checkDesubTree certSigmaS1Tbl h697_st (A0.setP 0 6) d699 = true := rfl
private def d698_l6 : List DesubTree := d699 :: d698_tl
private theorem d698_l6_ok : checkDesubChildren certSigmaS1Tbl h697_st A0 0 F 6 d698_l6 = true := checkDesubChildren_cons_of d699_ok d698_tl_ok
private def d700 : DesubTree := (DR 0)
private theorem d700_ok : checkDesubTree certSigmaS1Tbl h697_st (A0.setP 0 5) d700 = true := rfl
private def d698_l5 : List DesubTree := d700 :: d698_l6
private theorem d698_l5_ok : checkDesubChildren certSigmaS1Tbl h697_st A0 0 F 5 d698_l5 = true := checkDesubChildren_cons_of d700_ok d698_l6_ok
private def d701 : DesubTree := (DR 0)
private theorem d701_ok : checkDesubTree certSigmaS1Tbl h697_st (A0.setP 0 4) d701 = true := rfl
private def d698_l4 : List DesubTree := d701 :: d698_l5
private theorem d698_l4_ok : checkDesubChildren certSigmaS1Tbl h697_st A0 0 F 4 d698_l4 = true := checkDesubChildren_cons_of d701_ok d698_l5_ok
private def d702 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d702_ok : checkDesubTree certSigmaS1Tbl h697_st (A0.setP 0 3) d702 = true := rfl
private def d698_l3 : List DesubTree := d702 :: d698_l4
private theorem d698_l3_ok : checkDesubChildren certSigmaS1Tbl h697_st A0 0 F 3 d698_l3 = true := checkDesubChildren_cons_of d702_ok d698_l4_ok
private def d703 : DesubTree := (DR 0)
private theorem d703_ok : checkDesubTree certSigmaS1Tbl h697_st (A0.setP 0 2) d703 = true := rfl
private def d698_l2 : List DesubTree := d703 :: d698_l3
private theorem d698_l2_ok : checkDesubChildren certSigmaS1Tbl h697_st A0 0 F 2 d698_l2 = true := checkDesubChildren_cons_of d703_ok d698_l3_ok
private def d704_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d704_tl_ok : checkDesubChildren certSigmaS1Tbl h697_st (A0.setP 0 1) 1 T 6 d704_tl = true := rfl
private def d705 : DesubTree := (DG 0 0)
private theorem d705_ok : checkDesubTree certSigmaS1Tbl h697_st ((A0.setP 0 1).setS 1 5) d705 = true := rfl
private def d704_l5 : List DesubTree := d705 :: d704_tl
private theorem d704_l5_ok : checkDesubChildren certSigmaS1Tbl h697_st (A0.setP 0 1) 1 T 5 d704_l5 = true := checkDesubChildren_cons_of d705_ok d704_tl_ok
private def d706 : DesubTree := (DG 0 0)
private theorem d706_ok : checkDesubTree certSigmaS1Tbl h697_st ((A0.setP 0 1).setS 1 4) d706 = true := rfl
private def d704_l4 : List DesubTree := d706 :: d704_l5
private theorem d704_l4_ok : checkDesubChildren certSigmaS1Tbl h697_st (A0.setP 0 1) 1 T 4 d704_l4 = true := checkDesubChildren_cons_of d706_ok d704_l5_ok
private def d707 : DesubTree := (DG 0 0)
private theorem d707_ok : checkDesubTree certSigmaS1Tbl h697_st ((A0.setP 0 1).setS 1 3) d707 = true := rfl
private def d704_l3 : List DesubTree := d707 :: d704_l4
private theorem d704_l3_ok : checkDesubChildren certSigmaS1Tbl h697_st (A0.setP 0 1) 1 T 3 d704_l3 = true := checkDesubChildren_cons_of d707_ok d704_l4_ok
private def d708 : DesubTree := (DG 0 0)
private theorem d708_ok : checkDesubTree certSigmaS1Tbl h697_st ((A0.setP 0 1).setS 1 2) d708 = true := rfl
private def d704_l2 : List DesubTree := d708 :: d704_l3
private theorem d704_l2_ok : checkDesubChildren certSigmaS1Tbl h697_st (A0.setP 0 1) 1 T 2 d704_l2 = true := checkDesubChildren_cons_of d708_ok d704_l3_ok
private def d709 : DesubTree := (DG 0 0)
private theorem d709_ok : checkDesubTree certSigmaS1Tbl h697_st ((A0.setP 0 1).setS 1 1) d709 = true := rfl
private def d704_l1 : List DesubTree := d709 :: d704_l2
private theorem d704_l1_ok : checkDesubChildren certSigmaS1Tbl h697_st (A0.setP 0 1) 1 T 1 d704_l1 = true := checkDesubChildren_cons_of d709_ok d704_l2_ok
private def d710 : DesubTree := (DG 0 0)
private theorem d710_ok : checkDesubTree certSigmaS1Tbl h697_st ((A0.setP 0 1).setS 1 0) d710 = true := rfl
private def d704_l0 : List DesubTree := d710 :: d704_l1
private theorem d704_l0_ok : checkDesubChildren certSigmaS1Tbl h697_st (A0.setP 0 1) 1 T 0 d704_l0 = true := checkDesubChildren_cons_of d710_ok d704_l1_ok
private def d704 : DesubTree := BS 1 d704_l0
private theorem d704_ok : checkDesubTree certSigmaS1Tbl h697_st (A0.setP 0 1) d704 = true := checkDesubTree_branchS_of rfl d704_l0_ok
private def d698_l1 : List DesubTree := d704 :: d698_l2
private theorem d698_l1_ok : checkDesubChildren certSigmaS1Tbl h697_st A0 0 F 1 d698_l1 = true := checkDesubChildren_cons_of d704_ok d698_l2_ok
private def d711_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d711_tl_ok : checkDesubChildren certSigmaS1Tbl h697_st (A0.setP 0 0) 1 T 4 d711_tl = true := rfl
private def d712 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d712_ok : checkDesubTree certSigmaS1Tbl h697_st ((A0.setP 0 0).setS 1 3) d712 = true := rfl
private def d711_l3 : List DesubTree := d712 :: d711_tl
private theorem d711_l3_ok : checkDesubChildren certSigmaS1Tbl h697_st (A0.setP 0 0) 1 T 3 d711_l3 = true := checkDesubChildren_cons_of d712_ok d711_tl_ok
private def d713 : DesubTree := (DG 0 0)
private theorem d713_ok : checkDesubTree certSigmaS1Tbl h697_st ((A0.setP 0 0).setS 1 2) d713 = true := rfl
private def d711_l2 : List DesubTree := d713 :: d711_l3
private theorem d711_l2_ok : checkDesubChildren certSigmaS1Tbl h697_st (A0.setP 0 0) 1 T 2 d711_l2 = true := checkDesubChildren_cons_of d713_ok d711_l3_ok
private def d714 : DesubTree := (DG 0 0)
private theorem d714_ok : checkDesubTree certSigmaS1Tbl h697_st ((A0.setP 0 0).setS 1 1) d714 = true := rfl
private def d711_l1 : List DesubTree := d714 :: d711_l2
private theorem d711_l1_ok : checkDesubChildren certSigmaS1Tbl h697_st (A0.setP 0 0) 1 T 1 d711_l1 = true := checkDesubChildren_cons_of d714_ok d711_l2_ok
private def d715 : DesubTree := (DG 0 0)
private theorem d715_ok : checkDesubTree certSigmaS1Tbl h697_st ((A0.setP 0 0).setS 1 0) d715 = true := rfl
private def d711_l0 : List DesubTree := d715 :: d711_l1
private theorem d711_l0_ok : checkDesubChildren certSigmaS1Tbl h697_st (A0.setP 0 0) 1 T 0 d711_l0 = true := checkDesubChildren_cons_of d715_ok d711_l1_ok
private def d711 : DesubTree := BS 1 d711_l0
private theorem d711_ok : checkDesubTree certSigmaS1Tbl h697_st (A0.setP 0 0) d711 = true := checkDesubTree_branchS_of rfl d711_l0_ok
private def d698_l0 : List DesubTree := d711 :: d698_l1
private theorem d698_l0_ok : checkDesubChildren certSigmaS1Tbl h697_st A0 0 F 0 d698_l0 = true := checkDesubChildren_cons_of d711_ok d698_l1_ok
private def d698 : DesubTree := BP 0 d698_l0
private theorem d698_ok : checkDesubTree certSigmaS1Tbl h697_st A0 d698 = true := checkDesubTree_branchP_of rfl d698_l0_ok
private def h697 : HereWit := HD d698
private theorem h697_ok : checkHereWit certSigmaS1Tbl st_2037 3 [T,F,T,T,F,F,T,T,F,F,T] h697 = true := checkHereWit_deadDesub_of (st' := h697_st) rfl d698_ok
private def t716 : ShortTree := (SL (HS (SW 2417 0 1 2 0 [2,0,1,3,5,4,6,7,8])))
private theorem t716_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,T,F,T,T,F,F,T,T,F,F,T] t716 = true := rfl
private def t717 : ShortTree := PF
private theorem t717_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,T,F,T,T,F,F,T,T,F,F,T] t717 = true := rfl
private def t696 : ShortTree := SN (some h697) t716 t717
private theorem t696_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,F,T,T,F,F,T,T,F,F,T] t696 = true := checkShortTree_node_of h697_ok t716_ok t717_ok
private def t693 : ShortTree := SN (some h694) t695 t696
private theorem t693_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,T,T,F,F,T,T,F,F,T] t693 = true := checkShortTree_node_of h694_ok t695_ok t696_ok
private def t718 : ShortTree := PF
private theorem t718_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,T,T,F,F,T,T,F,F,T] t718 = true := rfl
private def t673 : ShortTree := SN (some h674) t693 t718
private theorem t673_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,T,F,F,T,T,F,F,T] t673 = true := checkShortTree_node_of h674_ok t693_ok t718_ok
private def t606 : ShortTree := SN (some h607) t626 t673
private theorem t606_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,F,F,T,T,F,F,T] t606 = true := checkShortTree_node_of h607_ok t626_ok t673_ok
private def t603 : ShortTree := SN (some h604) t605 t606
private theorem t603_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,F,T,T,F,F,T] t603 = true := checkShortTree_node_of h604_ok t605_ok t606_ok
private def h720_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,T,T,F,F,T,F]] [] [F])] 7)
private def d721_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d721_tl_ok : checkDesubChildren certSigmaS1Tbl h720_st A0 0 F 7 d721_tl = true := rfl
private def d722 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d722_ok : checkDesubTree certSigmaS1Tbl h720_st (A0.setP 0 6) d722 = true := rfl
private def d721_l6 : List DesubTree := d722 :: d721_tl
private theorem d721_l6_ok : checkDesubChildren certSigmaS1Tbl h720_st A0 0 F 6 d721_l6 = true := checkDesubChildren_cons_of d722_ok d721_tl_ok
private def d723 : DesubTree := (DR 0)
private theorem d723_ok : checkDesubTree certSigmaS1Tbl h720_st (A0.setP 0 5) d723 = true := rfl
private def d721_l5 : List DesubTree := d723 :: d721_l6
private theorem d721_l5_ok : checkDesubChildren certSigmaS1Tbl h720_st A0 0 F 5 d721_l5 = true := checkDesubChildren_cons_of d723_ok d721_l6_ok
private def d724 : DesubTree := (DR 0)
private theorem d724_ok : checkDesubTree certSigmaS1Tbl h720_st (A0.setP 0 4) d724 = true := rfl
private def d721_l4 : List DesubTree := d724 :: d721_l5
private theorem d721_l4_ok : checkDesubChildren certSigmaS1Tbl h720_st A0 0 F 4 d721_l4 = true := checkDesubChildren_cons_of d724_ok d721_l5_ok
private def d725 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d725_ok : checkDesubTree certSigmaS1Tbl h720_st (A0.setP 0 3) d725 = true := rfl
private def d721_l3 : List DesubTree := d725 :: d721_l4
private theorem d721_l3_ok : checkDesubChildren certSigmaS1Tbl h720_st A0 0 F 3 d721_l3 = true := checkDesubChildren_cons_of d725_ok d721_l4_ok
private def d726 : DesubTree := (DR 0)
private theorem d726_ok : checkDesubTree certSigmaS1Tbl h720_st (A0.setP 0 2) d726 = true := rfl
private def d721_l2 : List DesubTree := d726 :: d721_l3
private theorem d721_l2_ok : checkDesubChildren certSigmaS1Tbl h720_st A0 0 F 2 d721_l2 = true := checkDesubChildren_cons_of d726_ok d721_l3_ok
private def d727_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d727_tl_ok : checkDesubChildren certSigmaS1Tbl h720_st (A0.setP 0 1) 1 T 6 d727_tl = true := rfl
private def d728 : DesubTree := (DG 0 0)
private theorem d728_ok : checkDesubTree certSigmaS1Tbl h720_st ((A0.setP 0 1).setS 1 5) d728 = true := rfl
private def d727_l5 : List DesubTree := d728 :: d727_tl
private theorem d727_l5_ok : checkDesubChildren certSigmaS1Tbl h720_st (A0.setP 0 1) 1 T 5 d727_l5 = true := checkDesubChildren_cons_of d728_ok d727_tl_ok
private def d729 : DesubTree := (DG 0 0)
private theorem d729_ok : checkDesubTree certSigmaS1Tbl h720_st ((A0.setP 0 1).setS 1 4) d729 = true := rfl
private def d727_l4 : List DesubTree := d729 :: d727_l5
private theorem d727_l4_ok : checkDesubChildren certSigmaS1Tbl h720_st (A0.setP 0 1) 1 T 4 d727_l4 = true := checkDesubChildren_cons_of d729_ok d727_l5_ok
private def d730 : DesubTree := (DG 0 0)
private theorem d730_ok : checkDesubTree certSigmaS1Tbl h720_st ((A0.setP 0 1).setS 1 3) d730 = true := rfl
private def d727_l3 : List DesubTree := d730 :: d727_l4
private theorem d727_l3_ok : checkDesubChildren certSigmaS1Tbl h720_st (A0.setP 0 1) 1 T 3 d727_l3 = true := checkDesubChildren_cons_of d730_ok d727_l4_ok
private def d731 : DesubTree := (DG 0 0)
private theorem d731_ok : checkDesubTree certSigmaS1Tbl h720_st ((A0.setP 0 1).setS 1 2) d731 = true := rfl
private def d727_l2 : List DesubTree := d731 :: d727_l3
private theorem d727_l2_ok : checkDesubChildren certSigmaS1Tbl h720_st (A0.setP 0 1) 1 T 2 d727_l2 = true := checkDesubChildren_cons_of d731_ok d727_l3_ok
private def d732 : DesubTree := (DG 0 0)
private theorem d732_ok : checkDesubTree certSigmaS1Tbl h720_st ((A0.setP 0 1).setS 1 1) d732 = true := rfl
private def d727_l1 : List DesubTree := d732 :: d727_l2
private theorem d727_l1_ok : checkDesubChildren certSigmaS1Tbl h720_st (A0.setP 0 1) 1 T 1 d727_l1 = true := checkDesubChildren_cons_of d732_ok d727_l2_ok
private def d733 : DesubTree := (DG 0 0)
private theorem d733_ok : checkDesubTree certSigmaS1Tbl h720_st ((A0.setP 0 1).setS 1 0) d733 = true := rfl
private def d727_l0 : List DesubTree := d733 :: d727_l1
private theorem d727_l0_ok : checkDesubChildren certSigmaS1Tbl h720_st (A0.setP 0 1) 1 T 0 d727_l0 = true := checkDesubChildren_cons_of d733_ok d727_l1_ok
private def d727 : DesubTree := BS 1 d727_l0
private theorem d727_ok : checkDesubTree certSigmaS1Tbl h720_st (A0.setP 0 1) d727 = true := checkDesubTree_branchS_of rfl d727_l0_ok
private def d721_l1 : List DesubTree := d727 :: d721_l2
private theorem d721_l1_ok : checkDesubChildren certSigmaS1Tbl h720_st A0 0 F 1 d721_l1 = true := checkDesubChildren_cons_of d727_ok d721_l2_ok
private def d734_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d734_tl_ok : checkDesubChildren certSigmaS1Tbl h720_st (A0.setP 0 0) 1 T 4 d734_tl = true := rfl
private def d735 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d735_ok : checkDesubTree certSigmaS1Tbl h720_st ((A0.setP 0 0).setS 1 3) d735 = true := rfl
private def d734_l3 : List DesubTree := d735 :: d734_tl
private theorem d734_l3_ok : checkDesubChildren certSigmaS1Tbl h720_st (A0.setP 0 0) 1 T 3 d734_l3 = true := checkDesubChildren_cons_of d735_ok d734_tl_ok
private def d736 : DesubTree := (DG 0 0)
private theorem d736_ok : checkDesubTree certSigmaS1Tbl h720_st ((A0.setP 0 0).setS 1 2) d736 = true := rfl
private def d734_l2 : List DesubTree := d736 :: d734_l3
private theorem d734_l2_ok : checkDesubChildren certSigmaS1Tbl h720_st (A0.setP 0 0) 1 T 2 d734_l2 = true := checkDesubChildren_cons_of d736_ok d734_l3_ok
private def d737 : DesubTree := (DG 0 0)
private theorem d737_ok : checkDesubTree certSigmaS1Tbl h720_st ((A0.setP 0 0).setS 1 1) d737 = true := rfl
private def d734_l1 : List DesubTree := d737 :: d734_l2
private theorem d734_l1_ok : checkDesubChildren certSigmaS1Tbl h720_st (A0.setP 0 0) 1 T 1 d734_l1 = true := checkDesubChildren_cons_of d737_ok d734_l2_ok
private def d738 : DesubTree := (DG 0 0)
private theorem d738_ok : checkDesubTree certSigmaS1Tbl h720_st ((A0.setP 0 0).setS 1 0) d738 = true := rfl
private def d734_l0 : List DesubTree := d738 :: d734_l1
private theorem d734_l0_ok : checkDesubChildren certSigmaS1Tbl h720_st (A0.setP 0 0) 1 T 0 d734_l0 = true := checkDesubChildren_cons_of d738_ok d734_l1_ok
private def d734 : DesubTree := BS 1 d734_l0
private theorem d734_ok : checkDesubTree certSigmaS1Tbl h720_st (A0.setP 0 0) d734 = true := checkDesubTree_branchS_of rfl d734_l0_ok
private def d721_l0 : List DesubTree := d734 :: d721_l1
private theorem d721_l0_ok : checkDesubChildren certSigmaS1Tbl h720_st A0 0 F 0 d721_l0 = true := checkDesubChildren_cons_of d734_ok d721_l1_ok
private def d721 : DesubTree := BP 0 d721_l0
private theorem d721_ok : checkDesubTree certSigmaS1Tbl h720_st A0 d721 = true := checkDesubTree_branchP_of rfl d721_l0_ok
private def h720 : HereWit := HD d721
private theorem h720_ok : checkHereWit certSigmaS1Tbl st_2037 3 [T,F,T,T,F,F,T] h720 = true := checkHereWit_deadDesub_of (st' := h720_st) rfl d721_ok
private def h740_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,T,T,F,F,T,F]] [] [F])] 7)
private def d741_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d741_tl_ok : checkDesubChildren certSigmaS1Tbl h740_st A0 0 F 7 d741_tl = true := rfl
private def d742 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d742_ok : checkDesubTree certSigmaS1Tbl h740_st (A0.setP 0 6) d742 = true := rfl
private def d741_l6 : List DesubTree := d742 :: d741_tl
private theorem d741_l6_ok : checkDesubChildren certSigmaS1Tbl h740_st A0 0 F 6 d741_l6 = true := checkDesubChildren_cons_of d742_ok d741_tl_ok
private def d743 : DesubTree := (DR 0)
private theorem d743_ok : checkDesubTree certSigmaS1Tbl h740_st (A0.setP 0 5) d743 = true := rfl
private def d741_l5 : List DesubTree := d743 :: d741_l6
private theorem d741_l5_ok : checkDesubChildren certSigmaS1Tbl h740_st A0 0 F 5 d741_l5 = true := checkDesubChildren_cons_of d743_ok d741_l6_ok
private def d744 : DesubTree := (DR 0)
private theorem d744_ok : checkDesubTree certSigmaS1Tbl h740_st (A0.setP 0 4) d744 = true := rfl
private def d741_l4 : List DesubTree := d744 :: d741_l5
private theorem d741_l4_ok : checkDesubChildren certSigmaS1Tbl h740_st A0 0 F 4 d741_l4 = true := checkDesubChildren_cons_of d744_ok d741_l5_ok
private def d745 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d745_ok : checkDesubTree certSigmaS1Tbl h740_st (A0.setP 0 3) d745 = true := rfl
private def d741_l3 : List DesubTree := d745 :: d741_l4
private theorem d741_l3_ok : checkDesubChildren certSigmaS1Tbl h740_st A0 0 F 3 d741_l3 = true := checkDesubChildren_cons_of d745_ok d741_l4_ok
private def d746 : DesubTree := (DR 0)
private theorem d746_ok : checkDesubTree certSigmaS1Tbl h740_st (A0.setP 0 2) d746 = true := rfl
private def d741_l2 : List DesubTree := d746 :: d741_l3
private theorem d741_l2_ok : checkDesubChildren certSigmaS1Tbl h740_st A0 0 F 2 d741_l2 = true := checkDesubChildren_cons_of d746_ok d741_l3_ok
private def d747_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d747_tl_ok : checkDesubChildren certSigmaS1Tbl h740_st (A0.setP 0 1) 1 T 6 d747_tl = true := rfl
private def d748 : DesubTree := (DG 0 0)
private theorem d748_ok : checkDesubTree certSigmaS1Tbl h740_st ((A0.setP 0 1).setS 1 5) d748 = true := rfl
private def d747_l5 : List DesubTree := d748 :: d747_tl
private theorem d747_l5_ok : checkDesubChildren certSigmaS1Tbl h740_st (A0.setP 0 1) 1 T 5 d747_l5 = true := checkDesubChildren_cons_of d748_ok d747_tl_ok
private def d749 : DesubTree := (DG 0 0)
private theorem d749_ok : checkDesubTree certSigmaS1Tbl h740_st ((A0.setP 0 1).setS 1 4) d749 = true := rfl
private def d747_l4 : List DesubTree := d749 :: d747_l5
private theorem d747_l4_ok : checkDesubChildren certSigmaS1Tbl h740_st (A0.setP 0 1) 1 T 4 d747_l4 = true := checkDesubChildren_cons_of d749_ok d747_l5_ok
private def d750 : DesubTree := (DG 0 0)
private theorem d750_ok : checkDesubTree certSigmaS1Tbl h740_st ((A0.setP 0 1).setS 1 3) d750 = true := rfl
private def d747_l3 : List DesubTree := d750 :: d747_l4
private theorem d747_l3_ok : checkDesubChildren certSigmaS1Tbl h740_st (A0.setP 0 1) 1 T 3 d747_l3 = true := checkDesubChildren_cons_of d750_ok d747_l4_ok
private def d751 : DesubTree := (DG 0 0)
private theorem d751_ok : checkDesubTree certSigmaS1Tbl h740_st ((A0.setP 0 1).setS 1 2) d751 = true := rfl
private def d747_l2 : List DesubTree := d751 :: d747_l3
private theorem d747_l2_ok : checkDesubChildren certSigmaS1Tbl h740_st (A0.setP 0 1) 1 T 2 d747_l2 = true := checkDesubChildren_cons_of d751_ok d747_l3_ok
private def d752 : DesubTree := (DG 0 0)
private theorem d752_ok : checkDesubTree certSigmaS1Tbl h740_st ((A0.setP 0 1).setS 1 1) d752 = true := rfl
private def d747_l1 : List DesubTree := d752 :: d747_l2
private theorem d747_l1_ok : checkDesubChildren certSigmaS1Tbl h740_st (A0.setP 0 1) 1 T 1 d747_l1 = true := checkDesubChildren_cons_of d752_ok d747_l2_ok
private def d753 : DesubTree := (DG 0 0)
private theorem d753_ok : checkDesubTree certSigmaS1Tbl h740_st ((A0.setP 0 1).setS 1 0) d753 = true := rfl
private def d747_l0 : List DesubTree := d753 :: d747_l1
private theorem d747_l0_ok : checkDesubChildren certSigmaS1Tbl h740_st (A0.setP 0 1) 1 T 0 d747_l0 = true := checkDesubChildren_cons_of d753_ok d747_l1_ok
private def d747 : DesubTree := BS 1 d747_l0
private theorem d747_ok : checkDesubTree certSigmaS1Tbl h740_st (A0.setP 0 1) d747 = true := checkDesubTree_branchS_of rfl d747_l0_ok
private def d741_l1 : List DesubTree := d747 :: d741_l2
private theorem d741_l1_ok : checkDesubChildren certSigmaS1Tbl h740_st A0 0 F 1 d741_l1 = true := checkDesubChildren_cons_of d747_ok d741_l2_ok
private def d754_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d754_tl_ok : checkDesubChildren certSigmaS1Tbl h740_st (A0.setP 0 0) 1 T 4 d754_tl = true := rfl
private def d755 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d755_ok : checkDesubTree certSigmaS1Tbl h740_st ((A0.setP 0 0).setS 1 3) d755 = true := rfl
private def d754_l3 : List DesubTree := d755 :: d754_tl
private theorem d754_l3_ok : checkDesubChildren certSigmaS1Tbl h740_st (A0.setP 0 0) 1 T 3 d754_l3 = true := checkDesubChildren_cons_of d755_ok d754_tl_ok
private def d756 : DesubTree := (DG 0 0)
private theorem d756_ok : checkDesubTree certSigmaS1Tbl h740_st ((A0.setP 0 0).setS 1 2) d756 = true := rfl
private def d754_l2 : List DesubTree := d756 :: d754_l3
private theorem d754_l2_ok : checkDesubChildren certSigmaS1Tbl h740_st (A0.setP 0 0) 1 T 2 d754_l2 = true := checkDesubChildren_cons_of d756_ok d754_l3_ok
private def d757 : DesubTree := (DG 0 0)
private theorem d757_ok : checkDesubTree certSigmaS1Tbl h740_st ((A0.setP 0 0).setS 1 1) d757 = true := rfl
private def d754_l1 : List DesubTree := d757 :: d754_l2
private theorem d754_l1_ok : checkDesubChildren certSigmaS1Tbl h740_st (A0.setP 0 0) 1 T 1 d754_l1 = true := checkDesubChildren_cons_of d757_ok d754_l2_ok
private def d758 : DesubTree := (DG 0 0)
private theorem d758_ok : checkDesubTree certSigmaS1Tbl h740_st ((A0.setP 0 0).setS 1 0) d758 = true := rfl
private def d754_l0 : List DesubTree := d758 :: d754_l1
private theorem d754_l0_ok : checkDesubChildren certSigmaS1Tbl h740_st (A0.setP 0 0) 1 T 0 d754_l0 = true := checkDesubChildren_cons_of d758_ok d754_l1_ok
private def d754 : DesubTree := BS 1 d754_l0
private theorem d754_ok : checkDesubTree certSigmaS1Tbl h740_st (A0.setP 0 0) d754 = true := checkDesubTree_branchS_of rfl d754_l0_ok
private def d741_l0 : List DesubTree := d754 :: d741_l1
private theorem d741_l0_ok : checkDesubChildren certSigmaS1Tbl h740_st A0 0 F 0 d741_l0 = true := checkDesubChildren_cons_of d754_ok d741_l1_ok
private def d741 : DesubTree := BP 0 d741_l0
private theorem d741_ok : checkDesubTree certSigmaS1Tbl h740_st A0 d741 = true := checkDesubTree_branchP_of rfl d741_l0_ok
private def h740 : HereWit := HD d741
private theorem h740_ok : checkHereWit certSigmaS1Tbl st_2037 3 [F,T,F,T,T,F,F,T] h740 = true := checkHereWit_deadDesub_of (st' := h740_st) rfl d741_ok
private def h760 : HereWit := (DF 2)
private theorem h760_ok : checkHereWit certSigmaS1Tbl st_2037 3 [F,F,T,F,T,T,F,F,T] h760 = true := rfl
private def t761 : ShortTree := PF
private theorem t761_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,F,F,T,F,T,T,F,F,T] t761 = true := rfl
private def h763_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T,T,F,F,T,F]] [] [F])] 7)
private def d764_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d764_tl_ok : checkDesubChildren certSigmaS1Tbl h763_st A0 0 F 7 d764_tl = true := rfl
private def d765 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d765_ok : checkDesubTree certSigmaS1Tbl h763_st (A0.setP 0 6) d765 = true := rfl
private def d764_l6 : List DesubTree := d765 :: d764_tl
private theorem d764_l6_ok : checkDesubChildren certSigmaS1Tbl h763_st A0 0 F 6 d764_l6 = true := checkDesubChildren_cons_of d765_ok d764_tl_ok
private def d766 : DesubTree := (DR 0)
private theorem d766_ok : checkDesubTree certSigmaS1Tbl h763_st (A0.setP 0 5) d766 = true := rfl
private def d764_l5 : List DesubTree := d766 :: d764_l6
private theorem d764_l5_ok : checkDesubChildren certSigmaS1Tbl h763_st A0 0 F 5 d764_l5 = true := checkDesubChildren_cons_of d766_ok d764_l6_ok
private def d767 : DesubTree := (DR 0)
private theorem d767_ok : checkDesubTree certSigmaS1Tbl h763_st (A0.setP 0 4) d767 = true := rfl
private def d764_l4 : List DesubTree := d767 :: d764_l5
private theorem d764_l4_ok : checkDesubChildren certSigmaS1Tbl h763_st A0 0 F 4 d764_l4 = true := checkDesubChildren_cons_of d767_ok d764_l5_ok
private def d768 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d768_ok : checkDesubTree certSigmaS1Tbl h763_st (A0.setP 0 3) d768 = true := rfl
private def d764_l3 : List DesubTree := d768 :: d764_l4
private theorem d764_l3_ok : checkDesubChildren certSigmaS1Tbl h763_st A0 0 F 3 d764_l3 = true := checkDesubChildren_cons_of d768_ok d764_l4_ok
private def d769 : DesubTree := (DR 0)
private theorem d769_ok : checkDesubTree certSigmaS1Tbl h763_st (A0.setP 0 2) d769 = true := rfl
private def d764_l2 : List DesubTree := d769 :: d764_l3
private theorem d764_l2_ok : checkDesubChildren certSigmaS1Tbl h763_st A0 0 F 2 d764_l2 = true := checkDesubChildren_cons_of d769_ok d764_l3_ok
private def d770_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d770_tl_ok : checkDesubChildren certSigmaS1Tbl h763_st (A0.setP 0 1) 1 T 6 d770_tl = true := rfl
private def d771 : DesubTree := (DG 0 0)
private theorem d771_ok : checkDesubTree certSigmaS1Tbl h763_st ((A0.setP 0 1).setS 1 5) d771 = true := rfl
private def d770_l5 : List DesubTree := d771 :: d770_tl
private theorem d770_l5_ok : checkDesubChildren certSigmaS1Tbl h763_st (A0.setP 0 1) 1 T 5 d770_l5 = true := checkDesubChildren_cons_of d771_ok d770_tl_ok
private def d772 : DesubTree := (DG 0 0)
private theorem d772_ok : checkDesubTree certSigmaS1Tbl h763_st ((A0.setP 0 1).setS 1 4) d772 = true := rfl
private def d770_l4 : List DesubTree := d772 :: d770_l5
private theorem d770_l4_ok : checkDesubChildren certSigmaS1Tbl h763_st (A0.setP 0 1) 1 T 4 d770_l4 = true := checkDesubChildren_cons_of d772_ok d770_l5_ok
private def d773 : DesubTree := (DG 0 0)
private theorem d773_ok : checkDesubTree certSigmaS1Tbl h763_st ((A0.setP 0 1).setS 1 3) d773 = true := rfl
private def d770_l3 : List DesubTree := d773 :: d770_l4
private theorem d770_l3_ok : checkDesubChildren certSigmaS1Tbl h763_st (A0.setP 0 1) 1 T 3 d770_l3 = true := checkDesubChildren_cons_of d773_ok d770_l4_ok
private def d774 : DesubTree := (DG 0 0)
private theorem d774_ok : checkDesubTree certSigmaS1Tbl h763_st ((A0.setP 0 1).setS 1 2) d774 = true := rfl
private def d770_l2 : List DesubTree := d774 :: d770_l3
private theorem d770_l2_ok : checkDesubChildren certSigmaS1Tbl h763_st (A0.setP 0 1) 1 T 2 d770_l2 = true := checkDesubChildren_cons_of d774_ok d770_l3_ok
private def d775 : DesubTree := (DG 0 0)
private theorem d775_ok : checkDesubTree certSigmaS1Tbl h763_st ((A0.setP 0 1).setS 1 1) d775 = true := rfl
private def d770_l1 : List DesubTree := d775 :: d770_l2
private theorem d770_l1_ok : checkDesubChildren certSigmaS1Tbl h763_st (A0.setP 0 1) 1 T 1 d770_l1 = true := checkDesubChildren_cons_of d775_ok d770_l2_ok
private def d776 : DesubTree := (DG 0 0)
private theorem d776_ok : checkDesubTree certSigmaS1Tbl h763_st ((A0.setP 0 1).setS 1 0) d776 = true := rfl
private def d770_l0 : List DesubTree := d776 :: d770_l1
private theorem d770_l0_ok : checkDesubChildren certSigmaS1Tbl h763_st (A0.setP 0 1) 1 T 0 d770_l0 = true := checkDesubChildren_cons_of d776_ok d770_l1_ok
private def d770 : DesubTree := BS 1 d770_l0
private theorem d770_ok : checkDesubTree certSigmaS1Tbl h763_st (A0.setP 0 1) d770 = true := checkDesubTree_branchS_of rfl d770_l0_ok
private def d764_l1 : List DesubTree := d770 :: d764_l2
private theorem d764_l1_ok : checkDesubChildren certSigmaS1Tbl h763_st A0 0 F 1 d764_l1 = true := checkDesubChildren_cons_of d770_ok d764_l2_ok
private def d777_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d777_tl_ok : checkDesubChildren certSigmaS1Tbl h763_st (A0.setP 0 0) 1 T 4 d777_tl = true := rfl
private def d778 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d778_ok : checkDesubTree certSigmaS1Tbl h763_st ((A0.setP 0 0).setS 1 3) d778 = true := rfl
private def d777_l3 : List DesubTree := d778 :: d777_tl
private theorem d777_l3_ok : checkDesubChildren certSigmaS1Tbl h763_st (A0.setP 0 0) 1 T 3 d777_l3 = true := checkDesubChildren_cons_of d778_ok d777_tl_ok
private def d779 : DesubTree := (DG 0 0)
private theorem d779_ok : checkDesubTree certSigmaS1Tbl h763_st ((A0.setP 0 0).setS 1 2) d779 = true := rfl
private def d777_l2 : List DesubTree := d779 :: d777_l3
private theorem d777_l2_ok : checkDesubChildren certSigmaS1Tbl h763_st (A0.setP 0 0) 1 T 2 d777_l2 = true := checkDesubChildren_cons_of d779_ok d777_l3_ok
private def d780 : DesubTree := (DG 0 0)
private theorem d780_ok : checkDesubTree certSigmaS1Tbl h763_st ((A0.setP 0 0).setS 1 1) d780 = true := rfl
private def d777_l1 : List DesubTree := d780 :: d777_l2
private theorem d777_l1_ok : checkDesubChildren certSigmaS1Tbl h763_st (A0.setP 0 0) 1 T 1 d777_l1 = true := checkDesubChildren_cons_of d780_ok d777_l2_ok
private def d781 : DesubTree := (DG 0 0)
private theorem d781_ok : checkDesubTree certSigmaS1Tbl h763_st ((A0.setP 0 0).setS 1 0) d781 = true := rfl
private def d777_l0 : List DesubTree := d781 :: d777_l1
private theorem d777_l0_ok : checkDesubChildren certSigmaS1Tbl h763_st (A0.setP 0 0) 1 T 0 d777_l0 = true := checkDesubChildren_cons_of d781_ok d777_l1_ok
private def d777 : DesubTree := BS 1 d777_l0
private theorem d777_ok : checkDesubTree certSigmaS1Tbl h763_st (A0.setP 0 0) d777 = true := checkDesubTree_branchS_of rfl d777_l0_ok
private def d764_l0 : List DesubTree := d777 :: d764_l1
private theorem d764_l0_ok : checkDesubChildren certSigmaS1Tbl h763_st A0 0 F 0 d764_l0 = true := checkDesubChildren_cons_of d777_ok d764_l1_ok
private def d764 : DesubTree := BP 0 d764_l0
private theorem d764_ok : checkDesubTree certSigmaS1Tbl h763_st A0 d764 = true := checkDesubTree_branchP_of rfl d764_l0_ok
private def h763 : HereWit := HD d764
private theorem h763_ok : checkHereWit certSigmaS1Tbl st_2037 3 [T,F,F,T,F,T,T,F,F,T] h763 = true := checkHereWit_deadDesub_of (st' := h763_st) rfl d764_ok
private def h783_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F,F,T,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,F,T,F,T,T,F,F,T,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,F,T,F,T,T,F,F,T,F]] [] [F])] 7)
private def d784_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d784_tl_ok : checkDesubChildren certSigmaS1Tbl h783_st A0 0 F 7 d784_tl = true := rfl
private def d785 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d785_ok : checkDesubTree certSigmaS1Tbl h783_st (A0.setP 0 6) d785 = true := rfl
private def d784_l6 : List DesubTree := d785 :: d784_tl
private theorem d784_l6_ok : checkDesubChildren certSigmaS1Tbl h783_st A0 0 F 6 d784_l6 = true := checkDesubChildren_cons_of d785_ok d784_tl_ok
private def d786 : DesubTree := (DR 0)
private theorem d786_ok : checkDesubTree certSigmaS1Tbl h783_st (A0.setP 0 5) d786 = true := rfl
private def d784_l5 : List DesubTree := d786 :: d784_l6
private theorem d784_l5_ok : checkDesubChildren certSigmaS1Tbl h783_st A0 0 F 5 d784_l5 = true := checkDesubChildren_cons_of d786_ok d784_l6_ok
private def d787 : DesubTree := (DR 0)
private theorem d787_ok : checkDesubTree certSigmaS1Tbl h783_st (A0.setP 0 4) d787 = true := rfl
private def d784_l4 : List DesubTree := d787 :: d784_l5
private theorem d784_l4_ok : checkDesubChildren certSigmaS1Tbl h783_st A0 0 F 4 d784_l4 = true := checkDesubChildren_cons_of d787_ok d784_l5_ok
private def d788 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d788_ok : checkDesubTree certSigmaS1Tbl h783_st (A0.setP 0 3) d788 = true := rfl
private def d784_l3 : List DesubTree := d788 :: d784_l4
private theorem d784_l3_ok : checkDesubChildren certSigmaS1Tbl h783_st A0 0 F 3 d784_l3 = true := checkDesubChildren_cons_of d788_ok d784_l4_ok
private def d789 : DesubTree := (DR 0)
private theorem d789_ok : checkDesubTree certSigmaS1Tbl h783_st (A0.setP 0 2) d789 = true := rfl
private def d784_l2 : List DesubTree := d789 :: d784_l3
private theorem d784_l2_ok : checkDesubChildren certSigmaS1Tbl h783_st A0 0 F 2 d784_l2 = true := checkDesubChildren_cons_of d789_ok d784_l3_ok
private def d790_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d790_tl_ok : checkDesubChildren certSigmaS1Tbl h783_st (A0.setP 0 1) 1 T 6 d790_tl = true := rfl
private def d791 : DesubTree := (DG 0 0)
private theorem d791_ok : checkDesubTree certSigmaS1Tbl h783_st ((A0.setP 0 1).setS 1 5) d791 = true := rfl
private def d790_l5 : List DesubTree := d791 :: d790_tl
private theorem d790_l5_ok : checkDesubChildren certSigmaS1Tbl h783_st (A0.setP 0 1) 1 T 5 d790_l5 = true := checkDesubChildren_cons_of d791_ok d790_tl_ok
private def d792 : DesubTree := (DG 0 0)
private theorem d792_ok : checkDesubTree certSigmaS1Tbl h783_st ((A0.setP 0 1).setS 1 4) d792 = true := rfl
private def d790_l4 : List DesubTree := d792 :: d790_l5
private theorem d790_l4_ok : checkDesubChildren certSigmaS1Tbl h783_st (A0.setP 0 1) 1 T 4 d790_l4 = true := checkDesubChildren_cons_of d792_ok d790_l5_ok
private def d793 : DesubTree := (DG 0 0)
private theorem d793_ok : checkDesubTree certSigmaS1Tbl h783_st ((A0.setP 0 1).setS 1 3) d793 = true := rfl
private def d790_l3 : List DesubTree := d793 :: d790_l4
private theorem d790_l3_ok : checkDesubChildren certSigmaS1Tbl h783_st (A0.setP 0 1) 1 T 3 d790_l3 = true := checkDesubChildren_cons_of d793_ok d790_l4_ok
private def d794 : DesubTree := (DG 0 0)
private theorem d794_ok : checkDesubTree certSigmaS1Tbl h783_st ((A0.setP 0 1).setS 1 2) d794 = true := rfl
private def d790_l2 : List DesubTree := d794 :: d790_l3
private theorem d790_l2_ok : checkDesubChildren certSigmaS1Tbl h783_st (A0.setP 0 1) 1 T 2 d790_l2 = true := checkDesubChildren_cons_of d794_ok d790_l3_ok
private def d795 : DesubTree := (DG 0 0)
private theorem d795_ok : checkDesubTree certSigmaS1Tbl h783_st ((A0.setP 0 1).setS 1 1) d795 = true := rfl
private def d790_l1 : List DesubTree := d795 :: d790_l2
private theorem d790_l1_ok : checkDesubChildren certSigmaS1Tbl h783_st (A0.setP 0 1) 1 T 1 d790_l1 = true := checkDesubChildren_cons_of d795_ok d790_l2_ok
private def d796 : DesubTree := (DG 0 0)
private theorem d796_ok : checkDesubTree certSigmaS1Tbl h783_st ((A0.setP 0 1).setS 1 0) d796 = true := rfl
private def d790_l0 : List DesubTree := d796 :: d790_l1
private theorem d790_l0_ok : checkDesubChildren certSigmaS1Tbl h783_st (A0.setP 0 1) 1 T 0 d790_l0 = true := checkDesubChildren_cons_of d796_ok d790_l1_ok
private def d790 : DesubTree := BS 1 d790_l0
private theorem d790_ok : checkDesubTree certSigmaS1Tbl h783_st (A0.setP 0 1) d790 = true := checkDesubTree_branchS_of rfl d790_l0_ok
private def d784_l1 : List DesubTree := d790 :: d784_l2
private theorem d784_l1_ok : checkDesubChildren certSigmaS1Tbl h783_st A0 0 F 1 d784_l1 = true := checkDesubChildren_cons_of d790_ok d784_l2_ok
private def d797_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d797_tl_ok : checkDesubChildren certSigmaS1Tbl h783_st (A0.setP 0 0) 1 T 4 d797_tl = true := rfl
private def d798 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d798_ok : checkDesubTree certSigmaS1Tbl h783_st ((A0.setP 0 0).setS 1 3) d798 = true := rfl
private def d797_l3 : List DesubTree := d798 :: d797_tl
private theorem d797_l3_ok : checkDesubChildren certSigmaS1Tbl h783_st (A0.setP 0 0) 1 T 3 d797_l3 = true := checkDesubChildren_cons_of d798_ok d797_tl_ok
private def d799 : DesubTree := (DG 0 0)
private theorem d799_ok : checkDesubTree certSigmaS1Tbl h783_st ((A0.setP 0 0).setS 1 2) d799 = true := rfl
private def d797_l2 : List DesubTree := d799 :: d797_l3
private theorem d797_l2_ok : checkDesubChildren certSigmaS1Tbl h783_st (A0.setP 0 0) 1 T 2 d797_l2 = true := checkDesubChildren_cons_of d799_ok d797_l3_ok
private def d800 : DesubTree := (DG 0 0)
private theorem d800_ok : checkDesubTree certSigmaS1Tbl h783_st ((A0.setP 0 0).setS 1 1) d800 = true := rfl
private def d797_l1 : List DesubTree := d800 :: d797_l2
private theorem d797_l1_ok : checkDesubChildren certSigmaS1Tbl h783_st (A0.setP 0 0) 1 T 1 d797_l1 = true := checkDesubChildren_cons_of d800_ok d797_l2_ok
private def d801 : DesubTree := (DG 0 0)
private theorem d801_ok : checkDesubTree certSigmaS1Tbl h783_st ((A0.setP 0 0).setS 1 0) d801 = true := rfl
private def d797_l0 : List DesubTree := d801 :: d797_l1
private theorem d797_l0_ok : checkDesubChildren certSigmaS1Tbl h783_st (A0.setP 0 0) 1 T 0 d797_l0 = true := checkDesubChildren_cons_of d801_ok d797_l1_ok
private def d797 : DesubTree := BS 1 d797_l0
private theorem d797_ok : checkDesubTree certSigmaS1Tbl h783_st (A0.setP 0 0) d797 = true := checkDesubTree_branchS_of rfl d797_l0_ok
private def d784_l0 : List DesubTree := d797 :: d784_l1
private theorem d784_l0_ok : checkDesubChildren certSigmaS1Tbl h783_st A0 0 F 0 d784_l0 = true := checkDesubChildren_cons_of d797_ok d784_l1_ok
private def d784 : DesubTree := BP 0 d784_l0
private theorem d784_ok : checkDesubTree certSigmaS1Tbl h783_st A0 d784 = true := checkDesubTree_branchP_of rfl d784_l0_ok
private def h783 : HereWit := HD d784
private theorem h783_ok : checkHereWit certSigmaS1Tbl st_2037 3 [F,T,F,F,T,F,T,T,F,F,T] h783 = true := checkHereWit_deadDesub_of (st' := h783_st) rfl d784_ok
private def t802 : ShortTree := (SL (DF 2))
private theorem t802_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,F,T,F,F,T,F,T,T,F,F,T] t802 = true := rfl
private def t803 : ShortTree := PF
private theorem t803_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,F,T,F,F,T,F,T,T,F,F,T] t803 = true := rfl
private def t782 : ShortTree := SN (some h783) t802 t803
private theorem t782_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,T,F,F,T,F,T,T,F,F,T] t782 = true := checkShortTree_node_of h783_ok t802_ok t803_ok
private def t804 : ShortTree := (PR 2 2)
private theorem t804_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,T,F,F,T,F,T,T,F,F,T] t804 = true := rfl
private def t762 : ShortTree := SN (some h763) t782 t804
private theorem t762_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,F,F,T,F,T,T,F,F,T] t762 = true := checkShortTree_node_of h763_ok t782_ok t804_ok
private def t759 : ShortTree := SN (some h760) t761 t762
private theorem t759_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,F,T,F,T,T,F,F,T] t759 = true := checkShortTree_node_of h760_ok t761_ok t762_ok
private def t805 : ShortTree := PF
private theorem t805_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,F,T,F,T,T,F,F,T] t805 = true := rfl
private def t739 : ShortTree := SN (some h740) t759 t805
private theorem t739_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,T,F,T,T,F,F,T] t739 = true := checkShortTree_node_of h740_ok t759_ok t805_ok
private def t806 : ShortTree := PF
private theorem t806_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,T,F,T,T,F,F,T] t806 = true := rfl
private def t719 : ShortTree := SN (some h720) t739 t806
private theorem t719_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,F,T,T,F,F,T] t719 = true := checkShortTree_node_of h720_ok t739_ok t806_ok
private def t601 : ShortTree := SN (some h602) t603 t719
private theorem t601_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,T,T,F,F,T] t601 = true := checkShortTree_node_of h602_ok t603_ok t719_ok
private def t807 : ShortTree := PF
private theorem t807_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,T,T,F,F,T] t807 = true := rfl
private def t599 : ShortTree := SN (some h600) t601 t807
private theorem t599_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,T,F,F,T] t599 = true := checkShortTree_node_of h600_ok t601_ok t807_ok
private def t466 : ShortTree := SN (some h467) t486 t599
private theorem t466_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,F,F,T] t466 = true := checkShortTree_node_of h467_ok t486_ok t599_ok
private def t463 : ShortTree := SN (some h464) t465 t466
private theorem t463_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,F,T] t463 = true := checkShortTree_node_of h464_ok t465_ok t466_ok
private def t808 : ShortTree := (PR 2 2)
private theorem t808_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,F,T] t808 = true := rfl
private def t443 : ShortTree := SN (some h444) t463 t808
private theorem t443_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,T] t443 = true := checkShortTree_node_of h444_ok t463_ok t808_ok
private def h810_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,T,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F]] [] [F])] 7)
private def d811_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d811_tl_ok : checkDesubChildren certSigmaS1Tbl h810_st A0 0 F 7 d811_tl = true := rfl
private def d812 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d812_ok : checkDesubTree certSigmaS1Tbl h810_st (A0.setP 0 6) d812 = true := rfl
private def d811_l6 : List DesubTree := d812 :: d811_tl
private theorem d811_l6_ok : checkDesubChildren certSigmaS1Tbl h810_st A0 0 F 6 d811_l6 = true := checkDesubChildren_cons_of d812_ok d811_tl_ok
private def d813 : DesubTree := (DR 0)
private theorem d813_ok : checkDesubTree certSigmaS1Tbl h810_st (A0.setP 0 5) d813 = true := rfl
private def d811_l5 : List DesubTree := d813 :: d811_l6
private theorem d811_l5_ok : checkDesubChildren certSigmaS1Tbl h810_st A0 0 F 5 d811_l5 = true := checkDesubChildren_cons_of d813_ok d811_l6_ok
private def d814 : DesubTree := (DR 0)
private theorem d814_ok : checkDesubTree certSigmaS1Tbl h810_st (A0.setP 0 4) d814 = true := rfl
private def d811_l4 : List DesubTree := d814 :: d811_l5
private theorem d811_l4_ok : checkDesubChildren certSigmaS1Tbl h810_st A0 0 F 4 d811_l4 = true := checkDesubChildren_cons_of d814_ok d811_l5_ok
private def d815 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d815_ok : checkDesubTree certSigmaS1Tbl h810_st (A0.setP 0 3) d815 = true := rfl
private def d811_l3 : List DesubTree := d815 :: d811_l4
private theorem d811_l3_ok : checkDesubChildren certSigmaS1Tbl h810_st A0 0 F 3 d811_l3 = true := checkDesubChildren_cons_of d815_ok d811_l4_ok
private def d816 : DesubTree := (DR 0)
private theorem d816_ok : checkDesubTree certSigmaS1Tbl h810_st (A0.setP 0 2) d816 = true := rfl
private def d811_l2 : List DesubTree := d816 :: d811_l3
private theorem d811_l2_ok : checkDesubChildren certSigmaS1Tbl h810_st A0 0 F 2 d811_l2 = true := checkDesubChildren_cons_of d816_ok d811_l3_ok
private def d817_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d817_tl_ok : checkDesubChildren certSigmaS1Tbl h810_st (A0.setP 0 1) 1 T 6 d817_tl = true := rfl
private def d818 : DesubTree := (DG 0 0)
private theorem d818_ok : checkDesubTree certSigmaS1Tbl h810_st ((A0.setP 0 1).setS 1 5) d818 = true := rfl
private def d817_l5 : List DesubTree := d818 :: d817_tl
private theorem d817_l5_ok : checkDesubChildren certSigmaS1Tbl h810_st (A0.setP 0 1) 1 T 5 d817_l5 = true := checkDesubChildren_cons_of d818_ok d817_tl_ok
private def d819 : DesubTree := (DG 0 0)
private theorem d819_ok : checkDesubTree certSigmaS1Tbl h810_st ((A0.setP 0 1).setS 1 4) d819 = true := rfl
private def d817_l4 : List DesubTree := d819 :: d817_l5
private theorem d817_l4_ok : checkDesubChildren certSigmaS1Tbl h810_st (A0.setP 0 1) 1 T 4 d817_l4 = true := checkDesubChildren_cons_of d819_ok d817_l5_ok
private def d820 : DesubTree := (DG 0 0)
private theorem d820_ok : checkDesubTree certSigmaS1Tbl h810_st ((A0.setP 0 1).setS 1 3) d820 = true := rfl
private def d817_l3 : List DesubTree := d820 :: d817_l4
private theorem d817_l3_ok : checkDesubChildren certSigmaS1Tbl h810_st (A0.setP 0 1) 1 T 3 d817_l3 = true := checkDesubChildren_cons_of d820_ok d817_l4_ok
private def d821 : DesubTree := (DG 0 0)
private theorem d821_ok : checkDesubTree certSigmaS1Tbl h810_st ((A0.setP 0 1).setS 1 2) d821 = true := rfl
private def d817_l2 : List DesubTree := d821 :: d817_l3
private theorem d817_l2_ok : checkDesubChildren certSigmaS1Tbl h810_st (A0.setP 0 1) 1 T 2 d817_l2 = true := checkDesubChildren_cons_of d821_ok d817_l3_ok
private def d822 : DesubTree := (DG 0 0)
private theorem d822_ok : checkDesubTree certSigmaS1Tbl h810_st ((A0.setP 0 1).setS 1 1) d822 = true := rfl
private def d817_l1 : List DesubTree := d822 :: d817_l2
private theorem d817_l1_ok : checkDesubChildren certSigmaS1Tbl h810_st (A0.setP 0 1) 1 T 1 d817_l1 = true := checkDesubChildren_cons_of d822_ok d817_l2_ok
private def d823 : DesubTree := (DG 0 0)
private theorem d823_ok : checkDesubTree certSigmaS1Tbl h810_st ((A0.setP 0 1).setS 1 0) d823 = true := rfl
private def d817_l0 : List DesubTree := d823 :: d817_l1
private theorem d817_l0_ok : checkDesubChildren certSigmaS1Tbl h810_st (A0.setP 0 1) 1 T 0 d817_l0 = true := checkDesubChildren_cons_of d823_ok d817_l1_ok
private def d817 : DesubTree := BS 1 d817_l0
private theorem d817_ok : checkDesubTree certSigmaS1Tbl h810_st (A0.setP 0 1) d817 = true := checkDesubTree_branchS_of rfl d817_l0_ok
private def d811_l1 : List DesubTree := d817 :: d811_l2
private theorem d811_l1_ok : checkDesubChildren certSigmaS1Tbl h810_st A0 0 F 1 d811_l1 = true := checkDesubChildren_cons_of d817_ok d811_l2_ok
private def d824_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d824_tl_ok : checkDesubChildren certSigmaS1Tbl h810_st (A0.setP 0 0) 1 T 4 d824_tl = true := rfl
private def d825 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d825_ok : checkDesubTree certSigmaS1Tbl h810_st ((A0.setP 0 0).setS 1 3) d825 = true := rfl
private def d824_l3 : List DesubTree := d825 :: d824_tl
private theorem d824_l3_ok : checkDesubChildren certSigmaS1Tbl h810_st (A0.setP 0 0) 1 T 3 d824_l3 = true := checkDesubChildren_cons_of d825_ok d824_tl_ok
private def d826 : DesubTree := (DG 0 0)
private theorem d826_ok : checkDesubTree certSigmaS1Tbl h810_st ((A0.setP 0 0).setS 1 2) d826 = true := rfl
private def d824_l2 : List DesubTree := d826 :: d824_l3
private theorem d824_l2_ok : checkDesubChildren certSigmaS1Tbl h810_st (A0.setP 0 0) 1 T 2 d824_l2 = true := checkDesubChildren_cons_of d826_ok d824_l3_ok
private def d827 : DesubTree := (DG 0 0)
private theorem d827_ok : checkDesubTree certSigmaS1Tbl h810_st ((A0.setP 0 0).setS 1 1) d827 = true := rfl
private def d824_l1 : List DesubTree := d827 :: d824_l2
private theorem d824_l1_ok : checkDesubChildren certSigmaS1Tbl h810_st (A0.setP 0 0) 1 T 1 d824_l1 = true := checkDesubChildren_cons_of d827_ok d824_l2_ok
private def d828 : DesubTree := (DG 0 0)
private theorem d828_ok : checkDesubTree certSigmaS1Tbl h810_st ((A0.setP 0 0).setS 1 0) d828 = true := rfl
private def d824_l0 : List DesubTree := d828 :: d824_l1
private theorem d824_l0_ok : checkDesubChildren certSigmaS1Tbl h810_st (A0.setP 0 0) 1 T 0 d824_l0 = true := checkDesubChildren_cons_of d828_ok d824_l1_ok
private def d824 : DesubTree := BS 1 d824_l0
private theorem d824_ok : checkDesubTree certSigmaS1Tbl h810_st (A0.setP 0 0) d824 = true := checkDesubTree_branchS_of rfl d824_l0_ok
private def d811_l0 : List DesubTree := d824 :: d811_l1
private theorem d811_l0_ok : checkDesubChildren certSigmaS1Tbl h810_st A0 0 F 0 d811_l0 = true := checkDesubChildren_cons_of d824_ok d811_l1_ok
private def d811 : DesubTree := BP 0 d811_l0
private theorem d811_ok : checkDesubTree certSigmaS1Tbl h810_st A0 d811 = true := checkDesubTree_branchP_of rfl d811_l0_ok
private def h810 : HereWit := HD d811
private theorem h810_ok : checkHereWit certSigmaS1Tbl st_2037 3 [T,T] h810 = true := checkHereWit_deadDesub_of (st' := h810_st) rfl d811_ok
private def h830_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,T,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,T,F]] [] [F])] 7)
private def d831_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d831_tl_ok : checkDesubChildren certSigmaS1Tbl h830_st A0 0 F 7 d831_tl = true := rfl
private def d832 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d832_ok : checkDesubTree certSigmaS1Tbl h830_st (A0.setP 0 6) d832 = true := rfl
private def d831_l6 : List DesubTree := d832 :: d831_tl
private theorem d831_l6_ok : checkDesubChildren certSigmaS1Tbl h830_st A0 0 F 6 d831_l6 = true := checkDesubChildren_cons_of d832_ok d831_tl_ok
private def d833 : DesubTree := (DR 0)
private theorem d833_ok : checkDesubTree certSigmaS1Tbl h830_st (A0.setP 0 5) d833 = true := rfl
private def d831_l5 : List DesubTree := d833 :: d831_l6
private theorem d831_l5_ok : checkDesubChildren certSigmaS1Tbl h830_st A0 0 F 5 d831_l5 = true := checkDesubChildren_cons_of d833_ok d831_l6_ok
private def d834 : DesubTree := (DR 0)
private theorem d834_ok : checkDesubTree certSigmaS1Tbl h830_st (A0.setP 0 4) d834 = true := rfl
private def d831_l4 : List DesubTree := d834 :: d831_l5
private theorem d831_l4_ok : checkDesubChildren certSigmaS1Tbl h830_st A0 0 F 4 d831_l4 = true := checkDesubChildren_cons_of d834_ok d831_l5_ok
private def d835 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d835_ok : checkDesubTree certSigmaS1Tbl h830_st (A0.setP 0 3) d835 = true := rfl
private def d831_l3 : List DesubTree := d835 :: d831_l4
private theorem d831_l3_ok : checkDesubChildren certSigmaS1Tbl h830_st A0 0 F 3 d831_l3 = true := checkDesubChildren_cons_of d835_ok d831_l4_ok
private def d836 : DesubTree := (DR 0)
private theorem d836_ok : checkDesubTree certSigmaS1Tbl h830_st (A0.setP 0 2) d836 = true := rfl
private def d831_l2 : List DesubTree := d836 :: d831_l3
private theorem d831_l2_ok : checkDesubChildren certSigmaS1Tbl h830_st A0 0 F 2 d831_l2 = true := checkDesubChildren_cons_of d836_ok d831_l3_ok
private def d837_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d837_tl_ok : checkDesubChildren certSigmaS1Tbl h830_st (A0.setP 0 1) 1 T 6 d837_tl = true := rfl
private def d838 : DesubTree := (DG 0 0)
private theorem d838_ok : checkDesubTree certSigmaS1Tbl h830_st ((A0.setP 0 1).setS 1 5) d838 = true := rfl
private def d837_l5 : List DesubTree := d838 :: d837_tl
private theorem d837_l5_ok : checkDesubChildren certSigmaS1Tbl h830_st (A0.setP 0 1) 1 T 5 d837_l5 = true := checkDesubChildren_cons_of d838_ok d837_tl_ok
private def d839 : DesubTree := (DG 0 0)
private theorem d839_ok : checkDesubTree certSigmaS1Tbl h830_st ((A0.setP 0 1).setS 1 4) d839 = true := rfl
private def d837_l4 : List DesubTree := d839 :: d837_l5
private theorem d837_l4_ok : checkDesubChildren certSigmaS1Tbl h830_st (A0.setP 0 1) 1 T 4 d837_l4 = true := checkDesubChildren_cons_of d839_ok d837_l5_ok
private def d840 : DesubTree := (DG 0 0)
private theorem d840_ok : checkDesubTree certSigmaS1Tbl h830_st ((A0.setP 0 1).setS 1 3) d840 = true := rfl
private def d837_l3 : List DesubTree := d840 :: d837_l4
private theorem d837_l3_ok : checkDesubChildren certSigmaS1Tbl h830_st (A0.setP 0 1) 1 T 3 d837_l3 = true := checkDesubChildren_cons_of d840_ok d837_l4_ok
private def d841 : DesubTree := (DG 0 0)
private theorem d841_ok : checkDesubTree certSigmaS1Tbl h830_st ((A0.setP 0 1).setS 1 2) d841 = true := rfl
private def d837_l2 : List DesubTree := d841 :: d837_l3
private theorem d837_l2_ok : checkDesubChildren certSigmaS1Tbl h830_st (A0.setP 0 1) 1 T 2 d837_l2 = true := checkDesubChildren_cons_of d841_ok d837_l3_ok
private def d842 : DesubTree := (DG 0 0)
private theorem d842_ok : checkDesubTree certSigmaS1Tbl h830_st ((A0.setP 0 1).setS 1 1) d842 = true := rfl
private def d837_l1 : List DesubTree := d842 :: d837_l2
private theorem d837_l1_ok : checkDesubChildren certSigmaS1Tbl h830_st (A0.setP 0 1) 1 T 1 d837_l1 = true := checkDesubChildren_cons_of d842_ok d837_l2_ok
private def d843 : DesubTree := (DG 0 0)
private theorem d843_ok : checkDesubTree certSigmaS1Tbl h830_st ((A0.setP 0 1).setS 1 0) d843 = true := rfl
private def d837_l0 : List DesubTree := d843 :: d837_l1
private theorem d837_l0_ok : checkDesubChildren certSigmaS1Tbl h830_st (A0.setP 0 1) 1 T 0 d837_l0 = true := checkDesubChildren_cons_of d843_ok d837_l1_ok
private def d837 : DesubTree := BS 1 d837_l0
private theorem d837_ok : checkDesubTree certSigmaS1Tbl h830_st (A0.setP 0 1) d837 = true := checkDesubTree_branchS_of rfl d837_l0_ok
private def d831_l1 : List DesubTree := d837 :: d831_l2
private theorem d831_l1_ok : checkDesubChildren certSigmaS1Tbl h830_st A0 0 F 1 d831_l1 = true := checkDesubChildren_cons_of d837_ok d831_l2_ok
private def d844_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d844_tl_ok : checkDesubChildren certSigmaS1Tbl h830_st (A0.setP 0 0) 1 T 4 d844_tl = true := rfl
private def d845 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d845_ok : checkDesubTree certSigmaS1Tbl h830_st ((A0.setP 0 0).setS 1 3) d845 = true := rfl
private def d844_l3 : List DesubTree := d845 :: d844_tl
private theorem d844_l3_ok : checkDesubChildren certSigmaS1Tbl h830_st (A0.setP 0 0) 1 T 3 d844_l3 = true := checkDesubChildren_cons_of d845_ok d844_tl_ok
private def d846 : DesubTree := (DG 0 0)
private theorem d846_ok : checkDesubTree certSigmaS1Tbl h830_st ((A0.setP 0 0).setS 1 2) d846 = true := rfl
private def d844_l2 : List DesubTree := d846 :: d844_l3
private theorem d844_l2_ok : checkDesubChildren certSigmaS1Tbl h830_st (A0.setP 0 0) 1 T 2 d844_l2 = true := checkDesubChildren_cons_of d846_ok d844_l3_ok
private def d847 : DesubTree := (DG 0 0)
private theorem d847_ok : checkDesubTree certSigmaS1Tbl h830_st ((A0.setP 0 0).setS 1 1) d847 = true := rfl
private def d844_l1 : List DesubTree := d847 :: d844_l2
private theorem d844_l1_ok : checkDesubChildren certSigmaS1Tbl h830_st (A0.setP 0 0) 1 T 1 d844_l1 = true := checkDesubChildren_cons_of d847_ok d844_l2_ok
private def d848 : DesubTree := (DG 0 0)
private theorem d848_ok : checkDesubTree certSigmaS1Tbl h830_st ((A0.setP 0 0).setS 1 0) d848 = true := rfl
private def d844_l0 : List DesubTree := d848 :: d844_l1
private theorem d844_l0_ok : checkDesubChildren certSigmaS1Tbl h830_st (A0.setP 0 0) 1 T 0 d844_l0 = true := checkDesubChildren_cons_of d848_ok d844_l1_ok
private def d844 : DesubTree := BS 1 d844_l0
private theorem d844_ok : checkDesubTree certSigmaS1Tbl h830_st (A0.setP 0 0) d844 = true := checkDesubTree_branchS_of rfl d844_l0_ok
private def d831_l0 : List DesubTree := d844 :: d831_l1
private theorem d831_l0_ok : checkDesubChildren certSigmaS1Tbl h830_st A0 0 F 0 d831_l0 = true := checkDesubChildren_cons_of d844_ok d831_l1_ok
private def d831 : DesubTree := BP 0 d831_l0
private theorem d831_ok : checkDesubTree certSigmaS1Tbl h830_st A0 d831 = true := checkDesubTree_branchP_of rfl d831_l0_ok
private def h830 : HereWit := HD d831
private theorem h830_ok : checkHereWit certSigmaS1Tbl st_2037 3 [F,T,T] h830 = true := checkHereWit_deadDesub_of (st' := h830_st) rfl d831_ok
private def h850 : HereWit := (DF 2)
private theorem h850_ok : checkHereWit certSigmaS1Tbl st_2037 3 [F,F,T,T] h850 = true := rfl
private def t851 : ShortTree := PF
private theorem t851_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,F,F,T,T] t851 = true := rfl
private def h853_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,T,F]] [] [F])] 7)
private def d854_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d854_tl_ok : checkDesubChildren certSigmaS1Tbl h853_st A0 0 F 7 d854_tl = true := rfl
private def d855 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d855_ok : checkDesubTree certSigmaS1Tbl h853_st (A0.setP 0 6) d855 = true := rfl
private def d854_l6 : List DesubTree := d855 :: d854_tl
private theorem d854_l6_ok : checkDesubChildren certSigmaS1Tbl h853_st A0 0 F 6 d854_l6 = true := checkDesubChildren_cons_of d855_ok d854_tl_ok
private def d856 : DesubTree := (DR 0)
private theorem d856_ok : checkDesubTree certSigmaS1Tbl h853_st (A0.setP 0 5) d856 = true := rfl
private def d854_l5 : List DesubTree := d856 :: d854_l6
private theorem d854_l5_ok : checkDesubChildren certSigmaS1Tbl h853_st A0 0 F 5 d854_l5 = true := checkDesubChildren_cons_of d856_ok d854_l6_ok
private def d857 : DesubTree := (DR 0)
private theorem d857_ok : checkDesubTree certSigmaS1Tbl h853_st (A0.setP 0 4) d857 = true := rfl
private def d854_l4 : List DesubTree := d857 :: d854_l5
private theorem d854_l4_ok : checkDesubChildren certSigmaS1Tbl h853_st A0 0 F 4 d854_l4 = true := checkDesubChildren_cons_of d857_ok d854_l5_ok
private def d858 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d858_ok : checkDesubTree certSigmaS1Tbl h853_st (A0.setP 0 3) d858 = true := rfl
private def d854_l3 : List DesubTree := d858 :: d854_l4
private theorem d854_l3_ok : checkDesubChildren certSigmaS1Tbl h853_st A0 0 F 3 d854_l3 = true := checkDesubChildren_cons_of d858_ok d854_l4_ok
private def d859 : DesubTree := (DR 0)
private theorem d859_ok : checkDesubTree certSigmaS1Tbl h853_st (A0.setP 0 2) d859 = true := rfl
private def d854_l2 : List DesubTree := d859 :: d854_l3
private theorem d854_l2_ok : checkDesubChildren certSigmaS1Tbl h853_st A0 0 F 2 d854_l2 = true := checkDesubChildren_cons_of d859_ok d854_l3_ok
private def d860_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d860_tl_ok : checkDesubChildren certSigmaS1Tbl h853_st (A0.setP 0 1) 1 T 6 d860_tl = true := rfl
private def d861 : DesubTree := (DG 0 0)
private theorem d861_ok : checkDesubTree certSigmaS1Tbl h853_st ((A0.setP 0 1).setS 1 5) d861 = true := rfl
private def d860_l5 : List DesubTree := d861 :: d860_tl
private theorem d860_l5_ok : checkDesubChildren certSigmaS1Tbl h853_st (A0.setP 0 1) 1 T 5 d860_l5 = true := checkDesubChildren_cons_of d861_ok d860_tl_ok
private def d862 : DesubTree := (DG 0 0)
private theorem d862_ok : checkDesubTree certSigmaS1Tbl h853_st ((A0.setP 0 1).setS 1 4) d862 = true := rfl
private def d860_l4 : List DesubTree := d862 :: d860_l5
private theorem d860_l4_ok : checkDesubChildren certSigmaS1Tbl h853_st (A0.setP 0 1) 1 T 4 d860_l4 = true := checkDesubChildren_cons_of d862_ok d860_l5_ok
private def d863 : DesubTree := (DG 0 0)
private theorem d863_ok : checkDesubTree certSigmaS1Tbl h853_st ((A0.setP 0 1).setS 1 3) d863 = true := rfl
private def d860_l3 : List DesubTree := d863 :: d860_l4
private theorem d860_l3_ok : checkDesubChildren certSigmaS1Tbl h853_st (A0.setP 0 1) 1 T 3 d860_l3 = true := checkDesubChildren_cons_of d863_ok d860_l4_ok
private def d864 : DesubTree := (DG 0 0)
private theorem d864_ok : checkDesubTree certSigmaS1Tbl h853_st ((A0.setP 0 1).setS 1 2) d864 = true := rfl
private def d860_l2 : List DesubTree := d864 :: d860_l3
private theorem d860_l2_ok : checkDesubChildren certSigmaS1Tbl h853_st (A0.setP 0 1) 1 T 2 d860_l2 = true := checkDesubChildren_cons_of d864_ok d860_l3_ok
private def d865 : DesubTree := (DG 0 0)
private theorem d865_ok : checkDesubTree certSigmaS1Tbl h853_st ((A0.setP 0 1).setS 1 1) d865 = true := rfl
private def d860_l1 : List DesubTree := d865 :: d860_l2
private theorem d860_l1_ok : checkDesubChildren certSigmaS1Tbl h853_st (A0.setP 0 1) 1 T 1 d860_l1 = true := checkDesubChildren_cons_of d865_ok d860_l2_ok
private def d866 : DesubTree := (DG 0 0)
private theorem d866_ok : checkDesubTree certSigmaS1Tbl h853_st ((A0.setP 0 1).setS 1 0) d866 = true := rfl
private def d860_l0 : List DesubTree := d866 :: d860_l1
private theorem d860_l0_ok : checkDesubChildren certSigmaS1Tbl h853_st (A0.setP 0 1) 1 T 0 d860_l0 = true := checkDesubChildren_cons_of d866_ok d860_l1_ok
private def d860 : DesubTree := BS 1 d860_l0
private theorem d860_ok : checkDesubTree certSigmaS1Tbl h853_st (A0.setP 0 1) d860 = true := checkDesubTree_branchS_of rfl d860_l0_ok
private def d854_l1 : List DesubTree := d860 :: d854_l2
private theorem d854_l1_ok : checkDesubChildren certSigmaS1Tbl h853_st A0 0 F 1 d854_l1 = true := checkDesubChildren_cons_of d860_ok d854_l2_ok
private def d867_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d867_tl_ok : checkDesubChildren certSigmaS1Tbl h853_st (A0.setP 0 0) 1 T 4 d867_tl = true := rfl
private def d868 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d868_ok : checkDesubTree certSigmaS1Tbl h853_st ((A0.setP 0 0).setS 1 3) d868 = true := rfl
private def d867_l3 : List DesubTree := d868 :: d867_tl
private theorem d867_l3_ok : checkDesubChildren certSigmaS1Tbl h853_st (A0.setP 0 0) 1 T 3 d867_l3 = true := checkDesubChildren_cons_of d868_ok d867_tl_ok
private def d869 : DesubTree := (DG 0 0)
private theorem d869_ok : checkDesubTree certSigmaS1Tbl h853_st ((A0.setP 0 0).setS 1 2) d869 = true := rfl
private def d867_l2 : List DesubTree := d869 :: d867_l3
private theorem d867_l2_ok : checkDesubChildren certSigmaS1Tbl h853_st (A0.setP 0 0) 1 T 2 d867_l2 = true := checkDesubChildren_cons_of d869_ok d867_l3_ok
private def d870 : DesubTree := (DG 0 0)
private theorem d870_ok : checkDesubTree certSigmaS1Tbl h853_st ((A0.setP 0 0).setS 1 1) d870 = true := rfl
private def d867_l1 : List DesubTree := d870 :: d867_l2
private theorem d867_l1_ok : checkDesubChildren certSigmaS1Tbl h853_st (A0.setP 0 0) 1 T 1 d867_l1 = true := checkDesubChildren_cons_of d870_ok d867_l2_ok
private def d871 : DesubTree := (DG 0 0)
private theorem d871_ok : checkDesubTree certSigmaS1Tbl h853_st ((A0.setP 0 0).setS 1 0) d871 = true := rfl
private def d867_l0 : List DesubTree := d871 :: d867_l1
private theorem d867_l0_ok : checkDesubChildren certSigmaS1Tbl h853_st (A0.setP 0 0) 1 T 0 d867_l0 = true := checkDesubChildren_cons_of d871_ok d867_l1_ok
private def d867 : DesubTree := BS 1 d867_l0
private theorem d867_ok : checkDesubTree certSigmaS1Tbl h853_st (A0.setP 0 0) d867 = true := checkDesubTree_branchS_of rfl d867_l0_ok
private def d854_l0 : List DesubTree := d867 :: d854_l1
private theorem d854_l0_ok : checkDesubChildren certSigmaS1Tbl h853_st A0 0 F 0 d854_l0 = true := checkDesubChildren_cons_of d867_ok d854_l1_ok
private def d854 : DesubTree := BP 0 d854_l0
private theorem d854_ok : checkDesubTree certSigmaS1Tbl h853_st A0 d854 = true := checkDesubTree_branchP_of rfl d854_l0_ok
private def h853 : HereWit := HD d854
private theorem h853_ok : checkHereWit certSigmaS1Tbl st_2037 3 [T,F,F,T,T] h853 = true := checkHereWit_deadDesub_of (st' := h853_st) rfl d854_ok
private def h873 : HereWit := (HS (SW 2418 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h873_ok : checkHereWit certSigmaS1Tbl st_2037 3 [F,T,F,F,T,T] h873 = true := rfl
private def h875 : HereWit := (DF 2)
private theorem h875_ok : checkHereWit certSigmaS1Tbl st_2037 3 [F,F,T,F,F,T,T] h875 = true := rfl
private def t876 : ShortTree := PF
private theorem t876_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,F,F,T,F,F,T,T] t876 = true := rfl
private def h878 : HereWit := (DF 2)
private theorem h878_ok : checkHereWit certSigmaS1Tbl st_2037 3 [T,F,F,T,F,F,T,T] h878 = true := rfl
private def t879 : ShortTree := PF
private theorem t879_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,T,F,F,T,F,F,T,T] t879 = true := rfl
private def h881_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,T,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,T,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,F,F,T,T,F]] [] [F])] 7)
private def d882_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d882_tl_ok : checkDesubChildren certSigmaS1Tbl h881_st A0 0 F 7 d882_tl = true := rfl
private def d883 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d883_ok : checkDesubTree certSigmaS1Tbl h881_st (A0.setP 0 6) d883 = true := rfl
private def d882_l6 : List DesubTree := d883 :: d882_tl
private theorem d882_l6_ok : checkDesubChildren certSigmaS1Tbl h881_st A0 0 F 6 d882_l6 = true := checkDesubChildren_cons_of d883_ok d882_tl_ok
private def d884 : DesubTree := (DR 0)
private theorem d884_ok : checkDesubTree certSigmaS1Tbl h881_st (A0.setP 0 5) d884 = true := rfl
private def d882_l5 : List DesubTree := d884 :: d882_l6
private theorem d882_l5_ok : checkDesubChildren certSigmaS1Tbl h881_st A0 0 F 5 d882_l5 = true := checkDesubChildren_cons_of d884_ok d882_l6_ok
private def d885 : DesubTree := (DR 0)
private theorem d885_ok : checkDesubTree certSigmaS1Tbl h881_st (A0.setP 0 4) d885 = true := rfl
private def d882_l4 : List DesubTree := d885 :: d882_l5
private theorem d882_l4_ok : checkDesubChildren certSigmaS1Tbl h881_st A0 0 F 4 d882_l4 = true := checkDesubChildren_cons_of d885_ok d882_l5_ok
private def d886 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d886_ok : checkDesubTree certSigmaS1Tbl h881_st (A0.setP 0 3) d886 = true := rfl
private def d882_l3 : List DesubTree := d886 :: d882_l4
private theorem d882_l3_ok : checkDesubChildren certSigmaS1Tbl h881_st A0 0 F 3 d882_l3 = true := checkDesubChildren_cons_of d886_ok d882_l4_ok
private def d887 : DesubTree := (DR 0)
private theorem d887_ok : checkDesubTree certSigmaS1Tbl h881_st (A0.setP 0 2) d887 = true := rfl
private def d882_l2 : List DesubTree := d887 :: d882_l3
private theorem d882_l2_ok : checkDesubChildren certSigmaS1Tbl h881_st A0 0 F 2 d882_l2 = true := checkDesubChildren_cons_of d887_ok d882_l3_ok
private def d888_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d888_tl_ok : checkDesubChildren certSigmaS1Tbl h881_st (A0.setP 0 1) 1 T 6 d888_tl = true := rfl
private def d889 : DesubTree := (DG 0 0)
private theorem d889_ok : checkDesubTree certSigmaS1Tbl h881_st ((A0.setP 0 1).setS 1 5) d889 = true := rfl
private def d888_l5 : List DesubTree := d889 :: d888_tl
private theorem d888_l5_ok : checkDesubChildren certSigmaS1Tbl h881_st (A0.setP 0 1) 1 T 5 d888_l5 = true := checkDesubChildren_cons_of d889_ok d888_tl_ok
private def d890 : DesubTree := (DG 0 0)
private theorem d890_ok : checkDesubTree certSigmaS1Tbl h881_st ((A0.setP 0 1).setS 1 4) d890 = true := rfl
private def d888_l4 : List DesubTree := d890 :: d888_l5
private theorem d888_l4_ok : checkDesubChildren certSigmaS1Tbl h881_st (A0.setP 0 1) 1 T 4 d888_l4 = true := checkDesubChildren_cons_of d890_ok d888_l5_ok
private def d891 : DesubTree := (DG 0 0)
private theorem d891_ok : checkDesubTree certSigmaS1Tbl h881_st ((A0.setP 0 1).setS 1 3) d891 = true := rfl
private def d888_l3 : List DesubTree := d891 :: d888_l4
private theorem d888_l3_ok : checkDesubChildren certSigmaS1Tbl h881_st (A0.setP 0 1) 1 T 3 d888_l3 = true := checkDesubChildren_cons_of d891_ok d888_l4_ok
private def d892 : DesubTree := (DG 0 0)
private theorem d892_ok : checkDesubTree certSigmaS1Tbl h881_st ((A0.setP 0 1).setS 1 2) d892 = true := rfl
private def d888_l2 : List DesubTree := d892 :: d888_l3
private theorem d888_l2_ok : checkDesubChildren certSigmaS1Tbl h881_st (A0.setP 0 1) 1 T 2 d888_l2 = true := checkDesubChildren_cons_of d892_ok d888_l3_ok
private def d893 : DesubTree := (DG 0 0)
private theorem d893_ok : checkDesubTree certSigmaS1Tbl h881_st ((A0.setP 0 1).setS 1 1) d893 = true := rfl
private def d888_l1 : List DesubTree := d893 :: d888_l2
private theorem d888_l1_ok : checkDesubChildren certSigmaS1Tbl h881_st (A0.setP 0 1) 1 T 1 d888_l1 = true := checkDesubChildren_cons_of d893_ok d888_l2_ok
private def d894 : DesubTree := (DG 0 0)
private theorem d894_ok : checkDesubTree certSigmaS1Tbl h881_st ((A0.setP 0 1).setS 1 0) d894 = true := rfl
private def d888_l0 : List DesubTree := d894 :: d888_l1
private theorem d888_l0_ok : checkDesubChildren certSigmaS1Tbl h881_st (A0.setP 0 1) 1 T 0 d888_l0 = true := checkDesubChildren_cons_of d894_ok d888_l1_ok
private def d888 : DesubTree := BS 1 d888_l0
private theorem d888_ok : checkDesubTree certSigmaS1Tbl h881_st (A0.setP 0 1) d888 = true := checkDesubTree_branchS_of rfl d888_l0_ok
private def d882_l1 : List DesubTree := d888 :: d882_l2
private theorem d882_l1_ok : checkDesubChildren certSigmaS1Tbl h881_st A0 0 F 1 d882_l1 = true := checkDesubChildren_cons_of d888_ok d882_l2_ok
private def d895_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d895_tl_ok : checkDesubChildren certSigmaS1Tbl h881_st (A0.setP 0 0) 1 T 4 d895_tl = true := rfl
private def d896 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d896_ok : checkDesubTree certSigmaS1Tbl h881_st ((A0.setP 0 0).setS 1 3) d896 = true := rfl
private def d895_l3 : List DesubTree := d896 :: d895_tl
private theorem d895_l3_ok : checkDesubChildren certSigmaS1Tbl h881_st (A0.setP 0 0) 1 T 3 d895_l3 = true := checkDesubChildren_cons_of d896_ok d895_tl_ok
private def d897 : DesubTree := (DG 0 0)
private theorem d897_ok : checkDesubTree certSigmaS1Tbl h881_st ((A0.setP 0 0).setS 1 2) d897 = true := rfl
private def d895_l2 : List DesubTree := d897 :: d895_l3
private theorem d895_l2_ok : checkDesubChildren certSigmaS1Tbl h881_st (A0.setP 0 0) 1 T 2 d895_l2 = true := checkDesubChildren_cons_of d897_ok d895_l3_ok
private def d898 : DesubTree := (DG 0 0)
private theorem d898_ok : checkDesubTree certSigmaS1Tbl h881_st ((A0.setP 0 0).setS 1 1) d898 = true := rfl
private def d895_l1 : List DesubTree := d898 :: d895_l2
private theorem d895_l1_ok : checkDesubChildren certSigmaS1Tbl h881_st (A0.setP 0 0) 1 T 1 d895_l1 = true := checkDesubChildren_cons_of d898_ok d895_l2_ok
private def d899 : DesubTree := (DG 0 0)
private theorem d899_ok : checkDesubTree certSigmaS1Tbl h881_st ((A0.setP 0 0).setS 1 0) d899 = true := rfl
private def d895_l0 : List DesubTree := d899 :: d895_l1
private theorem d895_l0_ok : checkDesubChildren certSigmaS1Tbl h881_st (A0.setP 0 0) 1 T 0 d895_l0 = true := checkDesubChildren_cons_of d899_ok d895_l1_ok
private def d895 : DesubTree := BS 1 d895_l0
private theorem d895_ok : checkDesubTree certSigmaS1Tbl h881_st (A0.setP 0 0) d895 = true := checkDesubTree_branchS_of rfl d895_l0_ok
private def d882_l0 : List DesubTree := d895 :: d882_l1
private theorem d882_l0_ok : checkDesubChildren certSigmaS1Tbl h881_st A0 0 F 0 d882_l0 = true := checkDesubChildren_cons_of d895_ok d882_l1_ok
private def d882 : DesubTree := BP 0 d882_l0
private theorem d882_ok : checkDesubTree certSigmaS1Tbl h881_st A0 d882 = true := checkDesubTree_branchP_of rfl d882_l0_ok
private def h881 : HereWit := HD d882
private theorem h881_ok : checkHereWit certSigmaS1Tbl st_2037 3 [T,T,F,F,T,F,F,T,T] h881 = true := checkHereWit_deadDesub_of (st' := h881_st) rfl d882_ok
private def h901_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,T,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,T,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,T,F,F,T,F,F,T,T,F]] [] [F])] 7)
private def d902_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d902_tl_ok : checkDesubChildren certSigmaS1Tbl h901_st A0 0 F 7 d902_tl = true := rfl
private def d903 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d903_ok : checkDesubTree certSigmaS1Tbl h901_st (A0.setP 0 6) d903 = true := rfl
private def d902_l6 : List DesubTree := d903 :: d902_tl
private theorem d902_l6_ok : checkDesubChildren certSigmaS1Tbl h901_st A0 0 F 6 d902_l6 = true := checkDesubChildren_cons_of d903_ok d902_tl_ok
private def d904 : DesubTree := (DR 0)
private theorem d904_ok : checkDesubTree certSigmaS1Tbl h901_st (A0.setP 0 5) d904 = true := rfl
private def d902_l5 : List DesubTree := d904 :: d902_l6
private theorem d902_l5_ok : checkDesubChildren certSigmaS1Tbl h901_st A0 0 F 5 d902_l5 = true := checkDesubChildren_cons_of d904_ok d902_l6_ok
private def d905 : DesubTree := (DR 0)
private theorem d905_ok : checkDesubTree certSigmaS1Tbl h901_st (A0.setP 0 4) d905 = true := rfl
private def d902_l4 : List DesubTree := d905 :: d902_l5
private theorem d902_l4_ok : checkDesubChildren certSigmaS1Tbl h901_st A0 0 F 4 d902_l4 = true := checkDesubChildren_cons_of d905_ok d902_l5_ok
private def d906 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d906_ok : checkDesubTree certSigmaS1Tbl h901_st (A0.setP 0 3) d906 = true := rfl
private def d902_l3 : List DesubTree := d906 :: d902_l4
private theorem d902_l3_ok : checkDesubChildren certSigmaS1Tbl h901_st A0 0 F 3 d902_l3 = true := checkDesubChildren_cons_of d906_ok d902_l4_ok
private def d907 : DesubTree := (DR 0)
private theorem d907_ok : checkDesubTree certSigmaS1Tbl h901_st (A0.setP 0 2) d907 = true := rfl
private def d902_l2 : List DesubTree := d907 :: d902_l3
private theorem d902_l2_ok : checkDesubChildren certSigmaS1Tbl h901_st A0 0 F 2 d902_l2 = true := checkDesubChildren_cons_of d907_ok d902_l3_ok
private def d908_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d908_tl_ok : checkDesubChildren certSigmaS1Tbl h901_st (A0.setP 0 1) 1 T 6 d908_tl = true := rfl
private def d909 : DesubTree := (DG 0 0)
private theorem d909_ok : checkDesubTree certSigmaS1Tbl h901_st ((A0.setP 0 1).setS 1 5) d909 = true := rfl
private def d908_l5 : List DesubTree := d909 :: d908_tl
private theorem d908_l5_ok : checkDesubChildren certSigmaS1Tbl h901_st (A0.setP 0 1) 1 T 5 d908_l5 = true := checkDesubChildren_cons_of d909_ok d908_tl_ok
private def d910 : DesubTree := (DG 0 0)
private theorem d910_ok : checkDesubTree certSigmaS1Tbl h901_st ((A0.setP 0 1).setS 1 4) d910 = true := rfl
private def d908_l4 : List DesubTree := d910 :: d908_l5
private theorem d908_l4_ok : checkDesubChildren certSigmaS1Tbl h901_st (A0.setP 0 1) 1 T 4 d908_l4 = true := checkDesubChildren_cons_of d910_ok d908_l5_ok
private def d911 : DesubTree := (DG 0 0)
private theorem d911_ok : checkDesubTree certSigmaS1Tbl h901_st ((A0.setP 0 1).setS 1 3) d911 = true := rfl
private def d908_l3 : List DesubTree := d911 :: d908_l4
private theorem d908_l3_ok : checkDesubChildren certSigmaS1Tbl h901_st (A0.setP 0 1) 1 T 3 d908_l3 = true := checkDesubChildren_cons_of d911_ok d908_l4_ok
private def d912 : DesubTree := (DG 0 0)
private theorem d912_ok : checkDesubTree certSigmaS1Tbl h901_st ((A0.setP 0 1).setS 1 2) d912 = true := rfl
private def d908_l2 : List DesubTree := d912 :: d908_l3
private theorem d908_l2_ok : checkDesubChildren certSigmaS1Tbl h901_st (A0.setP 0 1) 1 T 2 d908_l2 = true := checkDesubChildren_cons_of d912_ok d908_l3_ok
private def d913 : DesubTree := (DG 0 0)
private theorem d913_ok : checkDesubTree certSigmaS1Tbl h901_st ((A0.setP 0 1).setS 1 1) d913 = true := rfl
private def d908_l1 : List DesubTree := d913 :: d908_l2
private theorem d908_l1_ok : checkDesubChildren certSigmaS1Tbl h901_st (A0.setP 0 1) 1 T 1 d908_l1 = true := checkDesubChildren_cons_of d913_ok d908_l2_ok
private def d914 : DesubTree := (DG 0 0)
private theorem d914_ok : checkDesubTree certSigmaS1Tbl h901_st ((A0.setP 0 1).setS 1 0) d914 = true := rfl
private def d908_l0 : List DesubTree := d914 :: d908_l1
private theorem d908_l0_ok : checkDesubChildren certSigmaS1Tbl h901_st (A0.setP 0 1) 1 T 0 d908_l0 = true := checkDesubChildren_cons_of d914_ok d908_l1_ok
private def d908 : DesubTree := BS 1 d908_l0
private theorem d908_ok : checkDesubTree certSigmaS1Tbl h901_st (A0.setP 0 1) d908 = true := checkDesubTree_branchS_of rfl d908_l0_ok
private def d902_l1 : List DesubTree := d908 :: d902_l2
private theorem d902_l1_ok : checkDesubChildren certSigmaS1Tbl h901_st A0 0 F 1 d902_l1 = true := checkDesubChildren_cons_of d908_ok d902_l2_ok
private def d915_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d915_tl_ok : checkDesubChildren certSigmaS1Tbl h901_st (A0.setP 0 0) 1 T 4 d915_tl = true := rfl
private def d916 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d916_ok : checkDesubTree certSigmaS1Tbl h901_st ((A0.setP 0 0).setS 1 3) d916 = true := rfl
private def d915_l3 : List DesubTree := d916 :: d915_tl
private theorem d915_l3_ok : checkDesubChildren certSigmaS1Tbl h901_st (A0.setP 0 0) 1 T 3 d915_l3 = true := checkDesubChildren_cons_of d916_ok d915_tl_ok
private def d917 : DesubTree := (DG 0 0)
private theorem d917_ok : checkDesubTree certSigmaS1Tbl h901_st ((A0.setP 0 0).setS 1 2) d917 = true := rfl
private def d915_l2 : List DesubTree := d917 :: d915_l3
private theorem d915_l2_ok : checkDesubChildren certSigmaS1Tbl h901_st (A0.setP 0 0) 1 T 2 d915_l2 = true := checkDesubChildren_cons_of d917_ok d915_l3_ok
private def d918 : DesubTree := (DG 0 0)
private theorem d918_ok : checkDesubTree certSigmaS1Tbl h901_st ((A0.setP 0 0).setS 1 1) d918 = true := rfl
private def d915_l1 : List DesubTree := d918 :: d915_l2
private theorem d915_l1_ok : checkDesubChildren certSigmaS1Tbl h901_st (A0.setP 0 0) 1 T 1 d915_l1 = true := checkDesubChildren_cons_of d918_ok d915_l2_ok
private def d919 : DesubTree := (DG 0 0)
private theorem d919_ok : checkDesubTree certSigmaS1Tbl h901_st ((A0.setP 0 0).setS 1 0) d919 = true := rfl
private def d915_l0 : List DesubTree := d919 :: d915_l1
private theorem d915_l0_ok : checkDesubChildren certSigmaS1Tbl h901_st (A0.setP 0 0) 1 T 0 d915_l0 = true := checkDesubChildren_cons_of d919_ok d915_l1_ok
private def d915 : DesubTree := BS 1 d915_l0
private theorem d915_ok : checkDesubTree certSigmaS1Tbl h901_st (A0.setP 0 0) d915 = true := checkDesubTree_branchS_of rfl d915_l0_ok
private def d902_l0 : List DesubTree := d915 :: d902_l1
private theorem d902_l0_ok : checkDesubChildren certSigmaS1Tbl h901_st A0 0 F 0 d902_l0 = true := checkDesubChildren_cons_of d915_ok d902_l1_ok
private def d902 : DesubTree := BP 0 d902_l0
private theorem d902_ok : checkDesubTree certSigmaS1Tbl h901_st A0 d902 = true := checkDesubTree_branchP_of rfl d902_l0_ok
private def h901 : HereWit := HD d902
private theorem h901_ok : checkHereWit certSigmaS1Tbl st_2037 3 [F,T,T,F,F,T,F,F,T,T] h901 = true := checkHereWit_deadDesub_of (st' := h901_st) rfl d902_ok
private def t920 : ShortTree := (SN (some (DF 2)) PF (SL (DF 2)))
private theorem t920_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,F,T,T,F,F,T,F,F,T,T] t920 = true := rfl
private def t921 : ShortTree := PF
private theorem t921_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,F,T,T,F,F,T,F,F,T,T] t921 = true := rfl
private def t900 : ShortTree := SN (some h901) t920 t921
private theorem t900_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,T,T,F,F,T,F,F,T,T] t900 = true := checkShortTree_node_of h901_ok t920_ok t921_ok
private def t922 : ShortTree := PF
private theorem t922_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,T,T,F,F,T,F,F,T,T] t922 = true := rfl
private def t880 : ShortTree := SN (some h881) t900 t922
private theorem t880_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,T,F,F,T,F,F,T,T] t880 = true := checkShortTree_node_of h881_ok t900_ok t922_ok
private def t877 : ShortTree := SN (some h878) t879 t880
private theorem t877_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,F,F,T,F,F,T,T] t877 = true := checkShortTree_node_of h878_ok t879_ok t880_ok
private def t874 : ShortTree := SN (some h875) t876 t877
private theorem t874_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,F,T,F,F,T,T] t874 = true := checkShortTree_node_of h875_ok t876_ok t877_ok
private def t923 : ShortTree := PF
private theorem t923_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,F,T,F,F,T,T] t923 = true := rfl
private def t872 : ShortTree := SN (some h873) t874 t923
private theorem t872_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,T,F,F,T,T] t872 = true := checkShortTree_node_of h873_ok t874_ok t923_ok
private def h925_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,T,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,T,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,T,F]] [] [F])] 7)
private def d926_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d926_tl_ok : checkDesubChildren certSigmaS1Tbl h925_st A0 0 F 7 d926_tl = true := rfl
private def d927 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d927_ok : checkDesubTree certSigmaS1Tbl h925_st (A0.setP 0 6) d927 = true := rfl
private def d926_l6 : List DesubTree := d927 :: d926_tl
private theorem d926_l6_ok : checkDesubChildren certSigmaS1Tbl h925_st A0 0 F 6 d926_l6 = true := checkDesubChildren_cons_of d927_ok d926_tl_ok
private def d928 : DesubTree := (DR 0)
private theorem d928_ok : checkDesubTree certSigmaS1Tbl h925_st (A0.setP 0 5) d928 = true := rfl
private def d926_l5 : List DesubTree := d928 :: d926_l6
private theorem d926_l5_ok : checkDesubChildren certSigmaS1Tbl h925_st A0 0 F 5 d926_l5 = true := checkDesubChildren_cons_of d928_ok d926_l6_ok
private def d929 : DesubTree := (DR 0)
private theorem d929_ok : checkDesubTree certSigmaS1Tbl h925_st (A0.setP 0 4) d929 = true := rfl
private def d926_l4 : List DesubTree := d929 :: d926_l5
private theorem d926_l4_ok : checkDesubChildren certSigmaS1Tbl h925_st A0 0 F 4 d926_l4 = true := checkDesubChildren_cons_of d929_ok d926_l5_ok
private def d930 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d930_ok : checkDesubTree certSigmaS1Tbl h925_st (A0.setP 0 3) d930 = true := rfl
private def d926_l3 : List DesubTree := d930 :: d926_l4
private theorem d926_l3_ok : checkDesubChildren certSigmaS1Tbl h925_st A0 0 F 3 d926_l3 = true := checkDesubChildren_cons_of d930_ok d926_l4_ok
private def d931 : DesubTree := (DR 0)
private theorem d931_ok : checkDesubTree certSigmaS1Tbl h925_st (A0.setP 0 2) d931 = true := rfl
private def d926_l2 : List DesubTree := d931 :: d926_l3
private theorem d926_l2_ok : checkDesubChildren certSigmaS1Tbl h925_st A0 0 F 2 d926_l2 = true := checkDesubChildren_cons_of d931_ok d926_l3_ok
private def d932_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d932_tl_ok : checkDesubChildren certSigmaS1Tbl h925_st (A0.setP 0 1) 1 T 6 d932_tl = true := rfl
private def d933 : DesubTree := (DG 0 0)
private theorem d933_ok : checkDesubTree certSigmaS1Tbl h925_st ((A0.setP 0 1).setS 1 5) d933 = true := rfl
private def d932_l5 : List DesubTree := d933 :: d932_tl
private theorem d932_l5_ok : checkDesubChildren certSigmaS1Tbl h925_st (A0.setP 0 1) 1 T 5 d932_l5 = true := checkDesubChildren_cons_of d933_ok d932_tl_ok
private def d934 : DesubTree := (DG 0 0)
private theorem d934_ok : checkDesubTree certSigmaS1Tbl h925_st ((A0.setP 0 1).setS 1 4) d934 = true := rfl
private def d932_l4 : List DesubTree := d934 :: d932_l5
private theorem d932_l4_ok : checkDesubChildren certSigmaS1Tbl h925_st (A0.setP 0 1) 1 T 4 d932_l4 = true := checkDesubChildren_cons_of d934_ok d932_l5_ok
private def d935 : DesubTree := (DG 0 0)
private theorem d935_ok : checkDesubTree certSigmaS1Tbl h925_st ((A0.setP 0 1).setS 1 3) d935 = true := rfl
private def d932_l3 : List DesubTree := d935 :: d932_l4
private theorem d932_l3_ok : checkDesubChildren certSigmaS1Tbl h925_st (A0.setP 0 1) 1 T 3 d932_l3 = true := checkDesubChildren_cons_of d935_ok d932_l4_ok
private def d936 : DesubTree := (DG 0 0)
private theorem d936_ok : checkDesubTree certSigmaS1Tbl h925_st ((A0.setP 0 1).setS 1 2) d936 = true := rfl
private def d932_l2 : List DesubTree := d936 :: d932_l3
private theorem d932_l2_ok : checkDesubChildren certSigmaS1Tbl h925_st (A0.setP 0 1) 1 T 2 d932_l2 = true := checkDesubChildren_cons_of d936_ok d932_l3_ok
private def d937 : DesubTree := (DG 0 0)
private theorem d937_ok : checkDesubTree certSigmaS1Tbl h925_st ((A0.setP 0 1).setS 1 1) d937 = true := rfl
private def d932_l1 : List DesubTree := d937 :: d932_l2
private theorem d932_l1_ok : checkDesubChildren certSigmaS1Tbl h925_st (A0.setP 0 1) 1 T 1 d932_l1 = true := checkDesubChildren_cons_of d937_ok d932_l2_ok
private def d938 : DesubTree := (DG 0 0)
private theorem d938_ok : checkDesubTree certSigmaS1Tbl h925_st ((A0.setP 0 1).setS 1 0) d938 = true := rfl
private def d932_l0 : List DesubTree := d938 :: d932_l1
private theorem d932_l0_ok : checkDesubChildren certSigmaS1Tbl h925_st (A0.setP 0 1) 1 T 0 d932_l0 = true := checkDesubChildren_cons_of d938_ok d932_l1_ok
private def d932 : DesubTree := BS 1 d932_l0
private theorem d932_ok : checkDesubTree certSigmaS1Tbl h925_st (A0.setP 0 1) d932 = true := checkDesubTree_branchS_of rfl d932_l0_ok
private def d926_l1 : List DesubTree := d932 :: d926_l2
private theorem d926_l1_ok : checkDesubChildren certSigmaS1Tbl h925_st A0 0 F 1 d926_l1 = true := checkDesubChildren_cons_of d932_ok d926_l2_ok
private def d939_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d939_tl_ok : checkDesubChildren certSigmaS1Tbl h925_st (A0.setP 0 0) 1 T 4 d939_tl = true := rfl
private def d940 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d940_ok : checkDesubTree certSigmaS1Tbl h925_st ((A0.setP 0 0).setS 1 3) d940 = true := rfl
private def d939_l3 : List DesubTree := d940 :: d939_tl
private theorem d939_l3_ok : checkDesubChildren certSigmaS1Tbl h925_st (A0.setP 0 0) 1 T 3 d939_l3 = true := checkDesubChildren_cons_of d940_ok d939_tl_ok
private def d941 : DesubTree := (DG 0 0)
private theorem d941_ok : checkDesubTree certSigmaS1Tbl h925_st ((A0.setP 0 0).setS 1 2) d941 = true := rfl
private def d939_l2 : List DesubTree := d941 :: d939_l3
private theorem d939_l2_ok : checkDesubChildren certSigmaS1Tbl h925_st (A0.setP 0 0) 1 T 2 d939_l2 = true := checkDesubChildren_cons_of d941_ok d939_l3_ok
private def d942 : DesubTree := (DG 0 0)
private theorem d942_ok : checkDesubTree certSigmaS1Tbl h925_st ((A0.setP 0 0).setS 1 1) d942 = true := rfl
private def d939_l1 : List DesubTree := d942 :: d939_l2
private theorem d939_l1_ok : checkDesubChildren certSigmaS1Tbl h925_st (A0.setP 0 0) 1 T 1 d939_l1 = true := checkDesubChildren_cons_of d942_ok d939_l2_ok
private def d943 : DesubTree := (DG 0 0)
private theorem d943_ok : checkDesubTree certSigmaS1Tbl h925_st ((A0.setP 0 0).setS 1 0) d943 = true := rfl
private def d939_l0 : List DesubTree := d943 :: d939_l1
private theorem d939_l0_ok : checkDesubChildren certSigmaS1Tbl h925_st (A0.setP 0 0) 1 T 0 d939_l0 = true := checkDesubChildren_cons_of d943_ok d939_l1_ok
private def d939 : DesubTree := BS 1 d939_l0
private theorem d939_ok : checkDesubTree certSigmaS1Tbl h925_st (A0.setP 0 0) d939 = true := checkDesubTree_branchS_of rfl d939_l0_ok
private def d926_l0 : List DesubTree := d939 :: d926_l1
private theorem d926_l0_ok : checkDesubChildren certSigmaS1Tbl h925_st A0 0 F 0 d926_l0 = true := checkDesubChildren_cons_of d939_ok d926_l1_ok
private def d926 : DesubTree := BP 0 d926_l0
private theorem d926_ok : checkDesubTree certSigmaS1Tbl h925_st A0 d926 = true := checkDesubTree_branchP_of rfl d926_l0_ok
private def h925 : HereWit := HD d926
private theorem h925_ok : checkHereWit certSigmaS1Tbl st_2037 3 [T,T,F,F,T,T] h925 = true := checkHereWit_deadDesub_of (st' := h925_st) rfl d926_ok
private def h945 : HereWit := (DF 2)
private theorem h945_ok : checkHereWit certSigmaS1Tbl st_2037 3 [F,T,T,F,F,T,T] h945 = true := rfl
private def t946 : ShortTree := PF
private theorem t946_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,F,T,T,F,F,T,T] t946 = true := rfl
private def h948_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,T,T,F,F,T,T,F]] [] [F])] 7)
private def d949_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d949_tl_ok : checkDesubChildren certSigmaS1Tbl h948_st A0 0 F 7 d949_tl = true := rfl
private def d950 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d950_ok : checkDesubTree certSigmaS1Tbl h948_st (A0.setP 0 6) d950 = true := rfl
private def d949_l6 : List DesubTree := d950 :: d949_tl
private theorem d949_l6_ok : checkDesubChildren certSigmaS1Tbl h948_st A0 0 F 6 d949_l6 = true := checkDesubChildren_cons_of d950_ok d949_tl_ok
private def d951 : DesubTree := (DR 0)
private theorem d951_ok : checkDesubTree certSigmaS1Tbl h948_st (A0.setP 0 5) d951 = true := rfl
private def d949_l5 : List DesubTree := d951 :: d949_l6
private theorem d949_l5_ok : checkDesubChildren certSigmaS1Tbl h948_st A0 0 F 5 d949_l5 = true := checkDesubChildren_cons_of d951_ok d949_l6_ok
private def d952 : DesubTree := (DR 0)
private theorem d952_ok : checkDesubTree certSigmaS1Tbl h948_st (A0.setP 0 4) d952 = true := rfl
private def d949_l4 : List DesubTree := d952 :: d949_l5
private theorem d949_l4_ok : checkDesubChildren certSigmaS1Tbl h948_st A0 0 F 4 d949_l4 = true := checkDesubChildren_cons_of d952_ok d949_l5_ok
private def d953 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d953_ok : checkDesubTree certSigmaS1Tbl h948_st (A0.setP 0 3) d953 = true := rfl
private def d949_l3 : List DesubTree := d953 :: d949_l4
private theorem d949_l3_ok : checkDesubChildren certSigmaS1Tbl h948_st A0 0 F 3 d949_l3 = true := checkDesubChildren_cons_of d953_ok d949_l4_ok
private def d954 : DesubTree := (DR 0)
private theorem d954_ok : checkDesubTree certSigmaS1Tbl h948_st (A0.setP 0 2) d954 = true := rfl
private def d949_l2 : List DesubTree := d954 :: d949_l3
private theorem d949_l2_ok : checkDesubChildren certSigmaS1Tbl h948_st A0 0 F 2 d949_l2 = true := checkDesubChildren_cons_of d954_ok d949_l3_ok
private def d955_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d955_tl_ok : checkDesubChildren certSigmaS1Tbl h948_st (A0.setP 0 1) 1 T 6 d955_tl = true := rfl
private def d956 : DesubTree := (DG 0 0)
private theorem d956_ok : checkDesubTree certSigmaS1Tbl h948_st ((A0.setP 0 1).setS 1 5) d956 = true := rfl
private def d955_l5 : List DesubTree := d956 :: d955_tl
private theorem d955_l5_ok : checkDesubChildren certSigmaS1Tbl h948_st (A0.setP 0 1) 1 T 5 d955_l5 = true := checkDesubChildren_cons_of d956_ok d955_tl_ok
private def d957 : DesubTree := (DG 0 0)
private theorem d957_ok : checkDesubTree certSigmaS1Tbl h948_st ((A0.setP 0 1).setS 1 4) d957 = true := rfl
private def d955_l4 : List DesubTree := d957 :: d955_l5
private theorem d955_l4_ok : checkDesubChildren certSigmaS1Tbl h948_st (A0.setP 0 1) 1 T 4 d955_l4 = true := checkDesubChildren_cons_of d957_ok d955_l5_ok
private def d958 : DesubTree := (DG 0 0)
private theorem d958_ok : checkDesubTree certSigmaS1Tbl h948_st ((A0.setP 0 1).setS 1 3) d958 = true := rfl
private def d955_l3 : List DesubTree := d958 :: d955_l4
private theorem d955_l3_ok : checkDesubChildren certSigmaS1Tbl h948_st (A0.setP 0 1) 1 T 3 d955_l3 = true := checkDesubChildren_cons_of d958_ok d955_l4_ok
private def d959 : DesubTree := (DG 0 0)
private theorem d959_ok : checkDesubTree certSigmaS1Tbl h948_st ((A0.setP 0 1).setS 1 2) d959 = true := rfl
private def d955_l2 : List DesubTree := d959 :: d955_l3
private theorem d955_l2_ok : checkDesubChildren certSigmaS1Tbl h948_st (A0.setP 0 1) 1 T 2 d955_l2 = true := checkDesubChildren_cons_of d959_ok d955_l3_ok
private def d960 : DesubTree := (DG 0 0)
private theorem d960_ok : checkDesubTree certSigmaS1Tbl h948_st ((A0.setP 0 1).setS 1 1) d960 = true := rfl
private def d955_l1 : List DesubTree := d960 :: d955_l2
private theorem d955_l1_ok : checkDesubChildren certSigmaS1Tbl h948_st (A0.setP 0 1) 1 T 1 d955_l1 = true := checkDesubChildren_cons_of d960_ok d955_l2_ok
private def d961 : DesubTree := (DG 0 0)
private theorem d961_ok : checkDesubTree certSigmaS1Tbl h948_st ((A0.setP 0 1).setS 1 0) d961 = true := rfl
private def d955_l0 : List DesubTree := d961 :: d955_l1
private theorem d955_l0_ok : checkDesubChildren certSigmaS1Tbl h948_st (A0.setP 0 1) 1 T 0 d955_l0 = true := checkDesubChildren_cons_of d961_ok d955_l1_ok
private def d955 : DesubTree := BS 1 d955_l0
private theorem d955_ok : checkDesubTree certSigmaS1Tbl h948_st (A0.setP 0 1) d955 = true := checkDesubTree_branchS_of rfl d955_l0_ok
private def d949_l1 : List DesubTree := d955 :: d949_l2
private theorem d949_l1_ok : checkDesubChildren certSigmaS1Tbl h948_st A0 0 F 1 d949_l1 = true := checkDesubChildren_cons_of d955_ok d949_l2_ok
private def d962_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d962_tl_ok : checkDesubChildren certSigmaS1Tbl h948_st (A0.setP 0 0) 1 T 4 d962_tl = true := rfl
private def d963 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d963_ok : checkDesubTree certSigmaS1Tbl h948_st ((A0.setP 0 0).setS 1 3) d963 = true := rfl
private def d962_l3 : List DesubTree := d963 :: d962_tl
private theorem d962_l3_ok : checkDesubChildren certSigmaS1Tbl h948_st (A0.setP 0 0) 1 T 3 d962_l3 = true := checkDesubChildren_cons_of d963_ok d962_tl_ok
private def d964 : DesubTree := (DG 0 0)
private theorem d964_ok : checkDesubTree certSigmaS1Tbl h948_st ((A0.setP 0 0).setS 1 2) d964 = true := rfl
private def d962_l2 : List DesubTree := d964 :: d962_l3
private theorem d962_l2_ok : checkDesubChildren certSigmaS1Tbl h948_st (A0.setP 0 0) 1 T 2 d962_l2 = true := checkDesubChildren_cons_of d964_ok d962_l3_ok
private def d965 : DesubTree := (DG 0 0)
private theorem d965_ok : checkDesubTree certSigmaS1Tbl h948_st ((A0.setP 0 0).setS 1 1) d965 = true := rfl
private def d962_l1 : List DesubTree := d965 :: d962_l2
private theorem d962_l1_ok : checkDesubChildren certSigmaS1Tbl h948_st (A0.setP 0 0) 1 T 1 d962_l1 = true := checkDesubChildren_cons_of d965_ok d962_l2_ok
private def d966 : DesubTree := (DG 0 0)
private theorem d966_ok : checkDesubTree certSigmaS1Tbl h948_st ((A0.setP 0 0).setS 1 0) d966 = true := rfl
private def d962_l0 : List DesubTree := d966 :: d962_l1
private theorem d962_l0_ok : checkDesubChildren certSigmaS1Tbl h948_st (A0.setP 0 0) 1 T 0 d962_l0 = true := checkDesubChildren_cons_of d966_ok d962_l1_ok
private def d962 : DesubTree := BS 1 d962_l0
private theorem d962_ok : checkDesubTree certSigmaS1Tbl h948_st (A0.setP 0 0) d962 = true := checkDesubTree_branchS_of rfl d962_l0_ok
private def d949_l0 : List DesubTree := d962 :: d949_l1
private theorem d949_l0_ok : checkDesubChildren certSigmaS1Tbl h948_st A0 0 F 0 d949_l0 = true := checkDesubChildren_cons_of d962_ok d949_l1_ok
private def d949 : DesubTree := BP 0 d949_l0
private theorem d949_ok : checkDesubTree certSigmaS1Tbl h948_st A0 d949 = true := checkDesubTree_branchP_of rfl d949_l0_ok
private def h948 : HereWit := HD d949
private theorem h948_ok : checkHereWit certSigmaS1Tbl st_2037 3 [T,F,T,T,F,F,T,T] h948 = true := checkHereWit_deadDesub_of (st' := h948_st) rfl d949_ok
private def h968_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,T,T,F,F,T,T,F]] [] [F])] 7)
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
private theorem h968_ok : checkHereWit certSigmaS1Tbl st_2037 3 [F,T,F,T,T,F,F,T,T] h968 = true := checkHereWit_deadDesub_of (st' := h968_st) rfl d969_ok
private def h988 : HereWit := (DF 2)
private theorem h988_ok : checkHereWit certSigmaS1Tbl st_2037 3 [F,F,T,F,T,T,F,F,T,T] h988 = true := rfl
private def t989 : ShortTree := PF
private theorem t989_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,F,F,T,F,T,T,F,F,T,T] t989 = true := rfl
private def h991_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,T,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T,T,F,F,T,T,F]] [] [F])] 7)
private def d992_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d992_tl_ok : checkDesubChildren certSigmaS1Tbl h991_st A0 0 F 7 d992_tl = true := rfl
private def d993 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d993_ok : checkDesubTree certSigmaS1Tbl h991_st (A0.setP 0 6) d993 = true := rfl
private def d992_l6 : List DesubTree := d993 :: d992_tl
private theorem d992_l6_ok : checkDesubChildren certSigmaS1Tbl h991_st A0 0 F 6 d992_l6 = true := checkDesubChildren_cons_of d993_ok d992_tl_ok
private def d994 : DesubTree := (DR 0)
private theorem d994_ok : checkDesubTree certSigmaS1Tbl h991_st (A0.setP 0 5) d994 = true := rfl
private def d992_l5 : List DesubTree := d994 :: d992_l6
private theorem d992_l5_ok : checkDesubChildren certSigmaS1Tbl h991_st A0 0 F 5 d992_l5 = true := checkDesubChildren_cons_of d994_ok d992_l6_ok
private def d995 : DesubTree := (DR 0)
private theorem d995_ok : checkDesubTree certSigmaS1Tbl h991_st (A0.setP 0 4) d995 = true := rfl
private def d992_l4 : List DesubTree := d995 :: d992_l5
private theorem d992_l4_ok : checkDesubChildren certSigmaS1Tbl h991_st A0 0 F 4 d992_l4 = true := checkDesubChildren_cons_of d995_ok d992_l5_ok
private def d996 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d996_ok : checkDesubTree certSigmaS1Tbl h991_st (A0.setP 0 3) d996 = true := rfl
private def d992_l3 : List DesubTree := d996 :: d992_l4
private theorem d992_l3_ok : checkDesubChildren certSigmaS1Tbl h991_st A0 0 F 3 d992_l3 = true := checkDesubChildren_cons_of d996_ok d992_l4_ok
private def d997 : DesubTree := (DR 0)
private theorem d997_ok : checkDesubTree certSigmaS1Tbl h991_st (A0.setP 0 2) d997 = true := rfl
private def d992_l2 : List DesubTree := d997 :: d992_l3
private theorem d992_l2_ok : checkDesubChildren certSigmaS1Tbl h991_st A0 0 F 2 d992_l2 = true := checkDesubChildren_cons_of d997_ok d992_l3_ok
private def d998_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d998_tl_ok : checkDesubChildren certSigmaS1Tbl h991_st (A0.setP 0 1) 1 T 6 d998_tl = true := rfl
private def d999 : DesubTree := (DG 0 0)
private theorem d999_ok : checkDesubTree certSigmaS1Tbl h991_st ((A0.setP 0 1).setS 1 5) d999 = true := rfl
private def d998_l5 : List DesubTree := d999 :: d998_tl
private theorem d998_l5_ok : checkDesubChildren certSigmaS1Tbl h991_st (A0.setP 0 1) 1 T 5 d998_l5 = true := checkDesubChildren_cons_of d999_ok d998_tl_ok
private def d1000 : DesubTree := (DG 0 0)
private theorem d1000_ok : checkDesubTree certSigmaS1Tbl h991_st ((A0.setP 0 1).setS 1 4) d1000 = true := rfl
private def d998_l4 : List DesubTree := d1000 :: d998_l5
private theorem d998_l4_ok : checkDesubChildren certSigmaS1Tbl h991_st (A0.setP 0 1) 1 T 4 d998_l4 = true := checkDesubChildren_cons_of d1000_ok d998_l5_ok
private def d1001 : DesubTree := (DG 0 0)
private theorem d1001_ok : checkDesubTree certSigmaS1Tbl h991_st ((A0.setP 0 1).setS 1 3) d1001 = true := rfl
private def d998_l3 : List DesubTree := d1001 :: d998_l4
private theorem d998_l3_ok : checkDesubChildren certSigmaS1Tbl h991_st (A0.setP 0 1) 1 T 3 d998_l3 = true := checkDesubChildren_cons_of d1001_ok d998_l4_ok
private def d1002 : DesubTree := (DG 0 0)
private theorem d1002_ok : checkDesubTree certSigmaS1Tbl h991_st ((A0.setP 0 1).setS 1 2) d1002 = true := rfl
private def d998_l2 : List DesubTree := d1002 :: d998_l3
private theorem d998_l2_ok : checkDesubChildren certSigmaS1Tbl h991_st (A0.setP 0 1) 1 T 2 d998_l2 = true := checkDesubChildren_cons_of d1002_ok d998_l3_ok
private def d1003 : DesubTree := (DG 0 0)
private theorem d1003_ok : checkDesubTree certSigmaS1Tbl h991_st ((A0.setP 0 1).setS 1 1) d1003 = true := rfl
private def d998_l1 : List DesubTree := d1003 :: d998_l2
private theorem d998_l1_ok : checkDesubChildren certSigmaS1Tbl h991_st (A0.setP 0 1) 1 T 1 d998_l1 = true := checkDesubChildren_cons_of d1003_ok d998_l2_ok
private def d1004 : DesubTree := (DG 0 0)
private theorem d1004_ok : checkDesubTree certSigmaS1Tbl h991_st ((A0.setP 0 1).setS 1 0) d1004 = true := rfl
private def d998_l0 : List DesubTree := d1004 :: d998_l1
private theorem d998_l0_ok : checkDesubChildren certSigmaS1Tbl h991_st (A0.setP 0 1) 1 T 0 d998_l0 = true := checkDesubChildren_cons_of d1004_ok d998_l1_ok
private def d998 : DesubTree := BS 1 d998_l0
private theorem d998_ok : checkDesubTree certSigmaS1Tbl h991_st (A0.setP 0 1) d998 = true := checkDesubTree_branchS_of rfl d998_l0_ok
private def d992_l1 : List DesubTree := d998 :: d992_l2
private theorem d992_l1_ok : checkDesubChildren certSigmaS1Tbl h991_st A0 0 F 1 d992_l1 = true := checkDesubChildren_cons_of d998_ok d992_l2_ok
private def d1005_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d1005_tl_ok : checkDesubChildren certSigmaS1Tbl h991_st (A0.setP 0 0) 1 T 4 d1005_tl = true := rfl
private def d1006 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d1006_ok : checkDesubTree certSigmaS1Tbl h991_st ((A0.setP 0 0).setS 1 3) d1006 = true := rfl
private def d1005_l3 : List DesubTree := d1006 :: d1005_tl
private theorem d1005_l3_ok : checkDesubChildren certSigmaS1Tbl h991_st (A0.setP 0 0) 1 T 3 d1005_l3 = true := checkDesubChildren_cons_of d1006_ok d1005_tl_ok
private def d1007 : DesubTree := (DG 0 0)
private theorem d1007_ok : checkDesubTree certSigmaS1Tbl h991_st ((A0.setP 0 0).setS 1 2) d1007 = true := rfl
private def d1005_l2 : List DesubTree := d1007 :: d1005_l3
private theorem d1005_l2_ok : checkDesubChildren certSigmaS1Tbl h991_st (A0.setP 0 0) 1 T 2 d1005_l2 = true := checkDesubChildren_cons_of d1007_ok d1005_l3_ok
private def d1008 : DesubTree := (DG 0 0)
private theorem d1008_ok : checkDesubTree certSigmaS1Tbl h991_st ((A0.setP 0 0).setS 1 1) d1008 = true := rfl
private def d1005_l1 : List DesubTree := d1008 :: d1005_l2
private theorem d1005_l1_ok : checkDesubChildren certSigmaS1Tbl h991_st (A0.setP 0 0) 1 T 1 d1005_l1 = true := checkDesubChildren_cons_of d1008_ok d1005_l2_ok
private def d1009 : DesubTree := (DG 0 0)
private theorem d1009_ok : checkDesubTree certSigmaS1Tbl h991_st ((A0.setP 0 0).setS 1 0) d1009 = true := rfl
private def d1005_l0 : List DesubTree := d1009 :: d1005_l1
private theorem d1005_l0_ok : checkDesubChildren certSigmaS1Tbl h991_st (A0.setP 0 0) 1 T 0 d1005_l0 = true := checkDesubChildren_cons_of d1009_ok d1005_l1_ok
private def d1005 : DesubTree := BS 1 d1005_l0
private theorem d1005_ok : checkDesubTree certSigmaS1Tbl h991_st (A0.setP 0 0) d1005 = true := checkDesubTree_branchS_of rfl d1005_l0_ok
private def d992_l0 : List DesubTree := d1005 :: d992_l1
private theorem d992_l0_ok : checkDesubChildren certSigmaS1Tbl h991_st A0 0 F 0 d992_l0 = true := checkDesubChildren_cons_of d1005_ok d992_l1_ok
private def d992 : DesubTree := BP 0 d992_l0
private theorem d992_ok : checkDesubTree certSigmaS1Tbl h991_st A0 d992 = true := checkDesubTree_branchP_of rfl d992_l0_ok
private def h991 : HereWit := HD d992
private theorem h991_ok : checkHereWit certSigmaS1Tbl st_2037 3 [T,F,F,T,F,T,T,F,F,T,T] h991 = true := checkHereWit_deadDesub_of (st' := h991_st) rfl d992_ok
private def t1010 : ShortTree := (SL (HS (SW 2419 0 1 2 0 [2,0,1,3,5,4,6,7,8])))
private theorem t1010_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,T,F,F,T,F,T,T,F,F,T,T] t1010 = true := rfl
private def h1012_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F,T,T,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,T,T,F,F,T,T,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,F,T,T,F,F,T,T,F]] [] [F])] 7)
private def d1013_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d1013_tl_ok : checkDesubChildren certSigmaS1Tbl h1012_st A0 0 F 7 d1013_tl = true := rfl
private def d1014 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d1014_ok : checkDesubTree certSigmaS1Tbl h1012_st (A0.setP 0 6) d1014 = true := rfl
private def d1013_l6 : List DesubTree := d1014 :: d1013_tl
private theorem d1013_l6_ok : checkDesubChildren certSigmaS1Tbl h1012_st A0 0 F 6 d1013_l6 = true := checkDesubChildren_cons_of d1014_ok d1013_tl_ok
private def d1015 : DesubTree := (DR 0)
private theorem d1015_ok : checkDesubTree certSigmaS1Tbl h1012_st (A0.setP 0 5) d1015 = true := rfl
private def d1013_l5 : List DesubTree := d1015 :: d1013_l6
private theorem d1013_l5_ok : checkDesubChildren certSigmaS1Tbl h1012_st A0 0 F 5 d1013_l5 = true := checkDesubChildren_cons_of d1015_ok d1013_l6_ok
private def d1016 : DesubTree := (DR 0)
private theorem d1016_ok : checkDesubTree certSigmaS1Tbl h1012_st (A0.setP 0 4) d1016 = true := rfl
private def d1013_l4 : List DesubTree := d1016 :: d1013_l5
private theorem d1013_l4_ok : checkDesubChildren certSigmaS1Tbl h1012_st A0 0 F 4 d1013_l4 = true := checkDesubChildren_cons_of d1016_ok d1013_l5_ok
private def d1017 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d1017_ok : checkDesubTree certSigmaS1Tbl h1012_st (A0.setP 0 3) d1017 = true := rfl
private def d1013_l3 : List DesubTree := d1017 :: d1013_l4
private theorem d1013_l3_ok : checkDesubChildren certSigmaS1Tbl h1012_st A0 0 F 3 d1013_l3 = true := checkDesubChildren_cons_of d1017_ok d1013_l4_ok
private def d1018 : DesubTree := (DR 0)
private theorem d1018_ok : checkDesubTree certSigmaS1Tbl h1012_st (A0.setP 0 2) d1018 = true := rfl
private def d1013_l2 : List DesubTree := d1018 :: d1013_l3
private theorem d1013_l2_ok : checkDesubChildren certSigmaS1Tbl h1012_st A0 0 F 2 d1013_l2 = true := checkDesubChildren_cons_of d1018_ok d1013_l3_ok
private def d1019_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d1019_tl_ok : checkDesubChildren certSigmaS1Tbl h1012_st (A0.setP 0 1) 1 T 6 d1019_tl = true := rfl
private def d1020 : DesubTree := (DG 0 0)
private theorem d1020_ok : checkDesubTree certSigmaS1Tbl h1012_st ((A0.setP 0 1).setS 1 5) d1020 = true := rfl
private def d1019_l5 : List DesubTree := d1020 :: d1019_tl
private theorem d1019_l5_ok : checkDesubChildren certSigmaS1Tbl h1012_st (A0.setP 0 1) 1 T 5 d1019_l5 = true := checkDesubChildren_cons_of d1020_ok d1019_tl_ok
private def d1021 : DesubTree := (DG 0 0)
private theorem d1021_ok : checkDesubTree certSigmaS1Tbl h1012_st ((A0.setP 0 1).setS 1 4) d1021 = true := rfl
private def d1019_l4 : List DesubTree := d1021 :: d1019_l5
private theorem d1019_l4_ok : checkDesubChildren certSigmaS1Tbl h1012_st (A0.setP 0 1) 1 T 4 d1019_l4 = true := checkDesubChildren_cons_of d1021_ok d1019_l5_ok
private def d1022 : DesubTree := (DG 0 0)
private theorem d1022_ok : checkDesubTree certSigmaS1Tbl h1012_st ((A0.setP 0 1).setS 1 3) d1022 = true := rfl
private def d1019_l3 : List DesubTree := d1022 :: d1019_l4
private theorem d1019_l3_ok : checkDesubChildren certSigmaS1Tbl h1012_st (A0.setP 0 1) 1 T 3 d1019_l3 = true := checkDesubChildren_cons_of d1022_ok d1019_l4_ok
private def d1023 : DesubTree := (DG 0 0)
private theorem d1023_ok : checkDesubTree certSigmaS1Tbl h1012_st ((A0.setP 0 1).setS 1 2) d1023 = true := rfl
private def d1019_l2 : List DesubTree := d1023 :: d1019_l3
private theorem d1019_l2_ok : checkDesubChildren certSigmaS1Tbl h1012_st (A0.setP 0 1) 1 T 2 d1019_l2 = true := checkDesubChildren_cons_of d1023_ok d1019_l3_ok
private def d1024 : DesubTree := (DG 0 0)
private theorem d1024_ok : checkDesubTree certSigmaS1Tbl h1012_st ((A0.setP 0 1).setS 1 1) d1024 = true := rfl
private def d1019_l1 : List DesubTree := d1024 :: d1019_l2
private theorem d1019_l1_ok : checkDesubChildren certSigmaS1Tbl h1012_st (A0.setP 0 1) 1 T 1 d1019_l1 = true := checkDesubChildren_cons_of d1024_ok d1019_l2_ok
private def d1025 : DesubTree := (DG 0 0)
private theorem d1025_ok : checkDesubTree certSigmaS1Tbl h1012_st ((A0.setP 0 1).setS 1 0) d1025 = true := rfl
private def d1019_l0 : List DesubTree := d1025 :: d1019_l1
private theorem d1019_l0_ok : checkDesubChildren certSigmaS1Tbl h1012_st (A0.setP 0 1) 1 T 0 d1019_l0 = true := checkDesubChildren_cons_of d1025_ok d1019_l1_ok
private def d1019 : DesubTree := BS 1 d1019_l0
private theorem d1019_ok : checkDesubTree certSigmaS1Tbl h1012_st (A0.setP 0 1) d1019 = true := checkDesubTree_branchS_of rfl d1019_l0_ok
private def d1013_l1 : List DesubTree := d1019 :: d1013_l2
private theorem d1013_l1_ok : checkDesubChildren certSigmaS1Tbl h1012_st A0 0 F 1 d1013_l1 = true := checkDesubChildren_cons_of d1019_ok d1013_l2_ok
private def d1026_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d1026_tl_ok : checkDesubChildren certSigmaS1Tbl h1012_st (A0.setP 0 0) 1 T 4 d1026_tl = true := rfl
private def d1027 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d1027_ok : checkDesubTree certSigmaS1Tbl h1012_st ((A0.setP 0 0).setS 1 3) d1027 = true := rfl
private def d1026_l3 : List DesubTree := d1027 :: d1026_tl
private theorem d1026_l3_ok : checkDesubChildren certSigmaS1Tbl h1012_st (A0.setP 0 0) 1 T 3 d1026_l3 = true := checkDesubChildren_cons_of d1027_ok d1026_tl_ok
private def d1028 : DesubTree := (DG 0 0)
private theorem d1028_ok : checkDesubTree certSigmaS1Tbl h1012_st ((A0.setP 0 0).setS 1 2) d1028 = true := rfl
private def d1026_l2 : List DesubTree := d1028 :: d1026_l3
private theorem d1026_l2_ok : checkDesubChildren certSigmaS1Tbl h1012_st (A0.setP 0 0) 1 T 2 d1026_l2 = true := checkDesubChildren_cons_of d1028_ok d1026_l3_ok
private def d1029 : DesubTree := (DG 0 0)
private theorem d1029_ok : checkDesubTree certSigmaS1Tbl h1012_st ((A0.setP 0 0).setS 1 1) d1029 = true := rfl
private def d1026_l1 : List DesubTree := d1029 :: d1026_l2
private theorem d1026_l1_ok : checkDesubChildren certSigmaS1Tbl h1012_st (A0.setP 0 0) 1 T 1 d1026_l1 = true := checkDesubChildren_cons_of d1029_ok d1026_l2_ok
private def d1030 : DesubTree := (DG 0 0)
private theorem d1030_ok : checkDesubTree certSigmaS1Tbl h1012_st ((A0.setP 0 0).setS 1 0) d1030 = true := rfl
private def d1026_l0 : List DesubTree := d1030 :: d1026_l1
private theorem d1026_l0_ok : checkDesubChildren certSigmaS1Tbl h1012_st (A0.setP 0 0) 1 T 0 d1026_l0 = true := checkDesubChildren_cons_of d1030_ok d1026_l1_ok
private def d1026 : DesubTree := BS 1 d1026_l0
private theorem d1026_ok : checkDesubTree certSigmaS1Tbl h1012_st (A0.setP 0 0) d1026 = true := checkDesubTree_branchS_of rfl d1026_l0_ok
private def d1013_l0 : List DesubTree := d1026 :: d1013_l1
private theorem d1013_l0_ok : checkDesubChildren certSigmaS1Tbl h1012_st A0 0 F 0 d1013_l0 = true := checkDesubChildren_cons_of d1026_ok d1013_l1_ok
private def d1013 : DesubTree := BP 0 d1013_l0
private theorem d1013_ok : checkDesubTree certSigmaS1Tbl h1012_st A0 d1013 = true := checkDesubTree_branchP_of rfl d1013_l0_ok
private def h1012 : HereWit := HD d1013
private theorem h1012_ok : checkHereWit certSigmaS1Tbl st_2037 3 [T,T,F,F,T,F,T,T,F,F,T,T] h1012 = true := checkHereWit_deadDesub_of (st' := h1012_st) rfl d1013_ok
private def t1011 : ShortTree := SL h1012
private theorem t1011_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,T,F,F,T,F,T,T,F,F,T,T] t1011 = true := checkShortTree_leaf_of rfl h1012_ok
private def t990 : ShortTree := SN (some h991) t1010 t1011
private theorem t990_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,F,F,T,F,T,T,F,F,T,T] t990 = true := checkShortTree_node_of h991_ok t1010_ok t1011_ok
private def t987 : ShortTree := SN (some h988) t989 t990
private theorem t987_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,F,T,F,T,T,F,F,T,T] t987 = true := checkShortTree_node_of h988_ok t989_ok t990_ok
private def t1031 : ShortTree := PF
private theorem t1031_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,F,T,F,T,T,F,F,T,T] t1031 = true := rfl
private def t967 : ShortTree := SN (some h968) t987 t1031
private theorem t967_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,T,F,T,T,F,F,T,T] t967 = true := checkShortTree_node_of h968_ok t987_ok t1031_ok
private def t1032 : ShortTree := PF
private theorem t1032_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,T,F,T,T,F,F,T,T] t1032 = true := rfl
private def t947 : ShortTree := SN (some h948) t967 t1032
private theorem t947_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,F,T,T,F,F,T,T] t947 = true := checkShortTree_node_of h948_ok t967_ok t1032_ok
private def t944 : ShortTree := SN (some h945) t946 t947
private theorem t944_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,T,T,F,F,T,T] t944 = true := checkShortTree_node_of h945_ok t946_ok t947_ok
private def t1033 : ShortTree := PF
private theorem t1033_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,T,T,F,F,T,T] t1033 = true := rfl
private def t924 : ShortTree := SN (some h925) t944 t1033
private theorem t924_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,T,F,F,T,T] t924 = true := checkShortTree_node_of h925_ok t944_ok t1033_ok
private def t852 : ShortTree := SN (some h853) t872 t924
private theorem t852_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,F,F,T,T] t852 = true := checkShortTree_node_of h853_ok t872_ok t924_ok
private def t849 : ShortTree := SN (some h850) t851 t852
private theorem t849_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,F,T,T] t849 = true := checkShortTree_node_of h850_ok t851_ok t852_ok
private def h1035_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,T,T,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,T,T,F]] [] [F])] 7)
private def d1036_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d1036_tl_ok : checkDesubChildren certSigmaS1Tbl h1035_st A0 0 F 7 d1036_tl = true := rfl
private def d1037 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d1037_ok : checkDesubTree certSigmaS1Tbl h1035_st (A0.setP 0 6) d1037 = true := rfl
private def d1036_l6 : List DesubTree := d1037 :: d1036_tl
private theorem d1036_l6_ok : checkDesubChildren certSigmaS1Tbl h1035_st A0 0 F 6 d1036_l6 = true := checkDesubChildren_cons_of d1037_ok d1036_tl_ok
private def d1038 : DesubTree := (DR 0)
private theorem d1038_ok : checkDesubTree certSigmaS1Tbl h1035_st (A0.setP 0 5) d1038 = true := rfl
private def d1036_l5 : List DesubTree := d1038 :: d1036_l6
private theorem d1036_l5_ok : checkDesubChildren certSigmaS1Tbl h1035_st A0 0 F 5 d1036_l5 = true := checkDesubChildren_cons_of d1038_ok d1036_l6_ok
private def d1039 : DesubTree := (DR 0)
private theorem d1039_ok : checkDesubTree certSigmaS1Tbl h1035_st (A0.setP 0 4) d1039 = true := rfl
private def d1036_l4 : List DesubTree := d1039 :: d1036_l5
private theorem d1036_l4_ok : checkDesubChildren certSigmaS1Tbl h1035_st A0 0 F 4 d1036_l4 = true := checkDesubChildren_cons_of d1039_ok d1036_l5_ok
private def d1040 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d1040_ok : checkDesubTree certSigmaS1Tbl h1035_st (A0.setP 0 3) d1040 = true := rfl
private def d1036_l3 : List DesubTree := d1040 :: d1036_l4
private theorem d1036_l3_ok : checkDesubChildren certSigmaS1Tbl h1035_st A0 0 F 3 d1036_l3 = true := checkDesubChildren_cons_of d1040_ok d1036_l4_ok
private def d1041 : DesubTree := (DR 0)
private theorem d1041_ok : checkDesubTree certSigmaS1Tbl h1035_st (A0.setP 0 2) d1041 = true := rfl
private def d1036_l2 : List DesubTree := d1041 :: d1036_l3
private theorem d1036_l2_ok : checkDesubChildren certSigmaS1Tbl h1035_st A0 0 F 2 d1036_l2 = true := checkDesubChildren_cons_of d1041_ok d1036_l3_ok
private def d1042_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d1042_tl_ok : checkDesubChildren certSigmaS1Tbl h1035_st (A0.setP 0 1) 1 T 6 d1042_tl = true := rfl
private def d1043 : DesubTree := (DG 0 0)
private theorem d1043_ok : checkDesubTree certSigmaS1Tbl h1035_st ((A0.setP 0 1).setS 1 5) d1043 = true := rfl
private def d1042_l5 : List DesubTree := d1043 :: d1042_tl
private theorem d1042_l5_ok : checkDesubChildren certSigmaS1Tbl h1035_st (A0.setP 0 1) 1 T 5 d1042_l5 = true := checkDesubChildren_cons_of d1043_ok d1042_tl_ok
private def d1044 : DesubTree := (DG 0 0)
private theorem d1044_ok : checkDesubTree certSigmaS1Tbl h1035_st ((A0.setP 0 1).setS 1 4) d1044 = true := rfl
private def d1042_l4 : List DesubTree := d1044 :: d1042_l5
private theorem d1042_l4_ok : checkDesubChildren certSigmaS1Tbl h1035_st (A0.setP 0 1) 1 T 4 d1042_l4 = true := checkDesubChildren_cons_of d1044_ok d1042_l5_ok
private def d1045 : DesubTree := (DG 0 0)
private theorem d1045_ok : checkDesubTree certSigmaS1Tbl h1035_st ((A0.setP 0 1).setS 1 3) d1045 = true := rfl
private def d1042_l3 : List DesubTree := d1045 :: d1042_l4
private theorem d1042_l3_ok : checkDesubChildren certSigmaS1Tbl h1035_st (A0.setP 0 1) 1 T 3 d1042_l3 = true := checkDesubChildren_cons_of d1045_ok d1042_l4_ok
private def d1046 : DesubTree := (DG 0 0)
private theorem d1046_ok : checkDesubTree certSigmaS1Tbl h1035_st ((A0.setP 0 1).setS 1 2) d1046 = true := rfl
private def d1042_l2 : List DesubTree := d1046 :: d1042_l3
private theorem d1042_l2_ok : checkDesubChildren certSigmaS1Tbl h1035_st (A0.setP 0 1) 1 T 2 d1042_l2 = true := checkDesubChildren_cons_of d1046_ok d1042_l3_ok
private def d1047 : DesubTree := (DG 0 0)
private theorem d1047_ok : checkDesubTree certSigmaS1Tbl h1035_st ((A0.setP 0 1).setS 1 1) d1047 = true := rfl
private def d1042_l1 : List DesubTree := d1047 :: d1042_l2
private theorem d1042_l1_ok : checkDesubChildren certSigmaS1Tbl h1035_st (A0.setP 0 1) 1 T 1 d1042_l1 = true := checkDesubChildren_cons_of d1047_ok d1042_l2_ok
private def d1048 : DesubTree := (DG 0 0)
private theorem d1048_ok : checkDesubTree certSigmaS1Tbl h1035_st ((A0.setP 0 1).setS 1 0) d1048 = true := rfl
private def d1042_l0 : List DesubTree := d1048 :: d1042_l1
private theorem d1042_l0_ok : checkDesubChildren certSigmaS1Tbl h1035_st (A0.setP 0 1) 1 T 0 d1042_l0 = true := checkDesubChildren_cons_of d1048_ok d1042_l1_ok
private def d1042 : DesubTree := BS 1 d1042_l0
private theorem d1042_ok : checkDesubTree certSigmaS1Tbl h1035_st (A0.setP 0 1) d1042 = true := checkDesubTree_branchS_of rfl d1042_l0_ok
private def d1036_l1 : List DesubTree := d1042 :: d1036_l2
private theorem d1036_l1_ok : checkDesubChildren certSigmaS1Tbl h1035_st A0 0 F 1 d1036_l1 = true := checkDesubChildren_cons_of d1042_ok d1036_l2_ok
private def d1049_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d1049_tl_ok : checkDesubChildren certSigmaS1Tbl h1035_st (A0.setP 0 0) 1 T 4 d1049_tl = true := rfl
private def d1050 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d1050_ok : checkDesubTree certSigmaS1Tbl h1035_st ((A0.setP 0 0).setS 1 3) d1050 = true := rfl
private def d1049_l3 : List DesubTree := d1050 :: d1049_tl
private theorem d1049_l3_ok : checkDesubChildren certSigmaS1Tbl h1035_st (A0.setP 0 0) 1 T 3 d1049_l3 = true := checkDesubChildren_cons_of d1050_ok d1049_tl_ok
private def d1051 : DesubTree := (DG 0 0)
private theorem d1051_ok : checkDesubTree certSigmaS1Tbl h1035_st ((A0.setP 0 0).setS 1 2) d1051 = true := rfl
private def d1049_l2 : List DesubTree := d1051 :: d1049_l3
private theorem d1049_l2_ok : checkDesubChildren certSigmaS1Tbl h1035_st (A0.setP 0 0) 1 T 2 d1049_l2 = true := checkDesubChildren_cons_of d1051_ok d1049_l3_ok
private def d1052 : DesubTree := (DG 0 0)
private theorem d1052_ok : checkDesubTree certSigmaS1Tbl h1035_st ((A0.setP 0 0).setS 1 1) d1052 = true := rfl
private def d1049_l1 : List DesubTree := d1052 :: d1049_l2
private theorem d1049_l1_ok : checkDesubChildren certSigmaS1Tbl h1035_st (A0.setP 0 0) 1 T 1 d1049_l1 = true := checkDesubChildren_cons_of d1052_ok d1049_l2_ok
private def d1053 : DesubTree := (DG 0 0)
private theorem d1053_ok : checkDesubTree certSigmaS1Tbl h1035_st ((A0.setP 0 0).setS 1 0) d1053 = true := rfl
private def d1049_l0 : List DesubTree := d1053 :: d1049_l1
private theorem d1049_l0_ok : checkDesubChildren certSigmaS1Tbl h1035_st (A0.setP 0 0) 1 T 0 d1049_l0 = true := checkDesubChildren_cons_of d1053_ok d1049_l1_ok
private def d1049 : DesubTree := BS 1 d1049_l0
private theorem d1049_ok : checkDesubTree certSigmaS1Tbl h1035_st (A0.setP 0 0) d1049 = true := checkDesubTree_branchS_of rfl d1049_l0_ok
private def d1036_l0 : List DesubTree := d1049 :: d1036_l1
private theorem d1036_l0_ok : checkDesubChildren certSigmaS1Tbl h1035_st A0 0 F 0 d1036_l0 = true := checkDesubChildren_cons_of d1049_ok d1036_l1_ok
private def d1036 : DesubTree := BP 0 d1036_l0
private theorem d1036_ok : checkDesubTree certSigmaS1Tbl h1035_st A0 d1036 = true := checkDesubTree_branchP_of rfl d1036_l0_ok
private def h1035 : HereWit := HD d1036
private theorem h1035_ok : checkHereWit certSigmaS1Tbl st_2037 3 [T,F,T,T] h1035 = true := checkHereWit_deadDesub_of (st' := h1035_st) rfl d1036_ok
private def h1055 : HereWit := (HS (SW 2420 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h1055_ok : checkHereWit certSigmaS1Tbl st_2037 3 [F,T,F,T,T] h1055 = true := rfl
private def h1057 : HereWit := (DF 2)
private theorem h1057_ok : checkHereWit certSigmaS1Tbl st_2037 3 [F,F,T,F,T,T] h1057 = true := rfl
private def t1058 : ShortTree := PF
private theorem t1058_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,F,F,T,F,T,T] t1058 = true := rfl
private def h1060_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T,T,F]] [] [F])] 7)
private def d1061_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d1061_tl_ok : checkDesubChildren certSigmaS1Tbl h1060_st A0 0 F 7 d1061_tl = true := rfl
private def d1062 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d1062_ok : checkDesubTree certSigmaS1Tbl h1060_st (A0.setP 0 6) d1062 = true := rfl
private def d1061_l6 : List DesubTree := d1062 :: d1061_tl
private theorem d1061_l6_ok : checkDesubChildren certSigmaS1Tbl h1060_st A0 0 F 6 d1061_l6 = true := checkDesubChildren_cons_of d1062_ok d1061_tl_ok
private def d1063 : DesubTree := (DR 0)
private theorem d1063_ok : checkDesubTree certSigmaS1Tbl h1060_st (A0.setP 0 5) d1063 = true := rfl
private def d1061_l5 : List DesubTree := d1063 :: d1061_l6
private theorem d1061_l5_ok : checkDesubChildren certSigmaS1Tbl h1060_st A0 0 F 5 d1061_l5 = true := checkDesubChildren_cons_of d1063_ok d1061_l6_ok
private def d1064 : DesubTree := (DR 0)
private theorem d1064_ok : checkDesubTree certSigmaS1Tbl h1060_st (A0.setP 0 4) d1064 = true := rfl
private def d1061_l4 : List DesubTree := d1064 :: d1061_l5
private theorem d1061_l4_ok : checkDesubChildren certSigmaS1Tbl h1060_st A0 0 F 4 d1061_l4 = true := checkDesubChildren_cons_of d1064_ok d1061_l5_ok
private def d1065 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d1065_ok : checkDesubTree certSigmaS1Tbl h1060_st (A0.setP 0 3) d1065 = true := rfl
private def d1061_l3 : List DesubTree := d1065 :: d1061_l4
private theorem d1061_l3_ok : checkDesubChildren certSigmaS1Tbl h1060_st A0 0 F 3 d1061_l3 = true := checkDesubChildren_cons_of d1065_ok d1061_l4_ok
private def d1066 : DesubTree := (DR 0)
private theorem d1066_ok : checkDesubTree certSigmaS1Tbl h1060_st (A0.setP 0 2) d1066 = true := rfl
private def d1061_l2 : List DesubTree := d1066 :: d1061_l3
private theorem d1061_l2_ok : checkDesubChildren certSigmaS1Tbl h1060_st A0 0 F 2 d1061_l2 = true := checkDesubChildren_cons_of d1066_ok d1061_l3_ok
private def d1067_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d1067_tl_ok : checkDesubChildren certSigmaS1Tbl h1060_st (A0.setP 0 1) 1 T 6 d1067_tl = true := rfl
private def d1068 : DesubTree := (DG 0 0)
private theorem d1068_ok : checkDesubTree certSigmaS1Tbl h1060_st ((A0.setP 0 1).setS 1 5) d1068 = true := rfl
private def d1067_l5 : List DesubTree := d1068 :: d1067_tl
private theorem d1067_l5_ok : checkDesubChildren certSigmaS1Tbl h1060_st (A0.setP 0 1) 1 T 5 d1067_l5 = true := checkDesubChildren_cons_of d1068_ok d1067_tl_ok
private def d1069 : DesubTree := (DG 0 0)
private theorem d1069_ok : checkDesubTree certSigmaS1Tbl h1060_st ((A0.setP 0 1).setS 1 4) d1069 = true := rfl
private def d1067_l4 : List DesubTree := d1069 :: d1067_l5
private theorem d1067_l4_ok : checkDesubChildren certSigmaS1Tbl h1060_st (A0.setP 0 1) 1 T 4 d1067_l4 = true := checkDesubChildren_cons_of d1069_ok d1067_l5_ok
private def d1070 : DesubTree := (DG 0 0)
private theorem d1070_ok : checkDesubTree certSigmaS1Tbl h1060_st ((A0.setP 0 1).setS 1 3) d1070 = true := rfl
private def d1067_l3 : List DesubTree := d1070 :: d1067_l4
private theorem d1067_l3_ok : checkDesubChildren certSigmaS1Tbl h1060_st (A0.setP 0 1) 1 T 3 d1067_l3 = true := checkDesubChildren_cons_of d1070_ok d1067_l4_ok
private def d1071 : DesubTree := (DG 0 0)
private theorem d1071_ok : checkDesubTree certSigmaS1Tbl h1060_st ((A0.setP 0 1).setS 1 2) d1071 = true := rfl
private def d1067_l2 : List DesubTree := d1071 :: d1067_l3
private theorem d1067_l2_ok : checkDesubChildren certSigmaS1Tbl h1060_st (A0.setP 0 1) 1 T 2 d1067_l2 = true := checkDesubChildren_cons_of d1071_ok d1067_l3_ok
private def d1072 : DesubTree := (DG 0 0)
private theorem d1072_ok : checkDesubTree certSigmaS1Tbl h1060_st ((A0.setP 0 1).setS 1 1) d1072 = true := rfl
private def d1067_l1 : List DesubTree := d1072 :: d1067_l2
private theorem d1067_l1_ok : checkDesubChildren certSigmaS1Tbl h1060_st (A0.setP 0 1) 1 T 1 d1067_l1 = true := checkDesubChildren_cons_of d1072_ok d1067_l2_ok
private def d1073 : DesubTree := (DG 0 0)
private theorem d1073_ok : checkDesubTree certSigmaS1Tbl h1060_st ((A0.setP 0 1).setS 1 0) d1073 = true := rfl
private def d1067_l0 : List DesubTree := d1073 :: d1067_l1
private theorem d1067_l0_ok : checkDesubChildren certSigmaS1Tbl h1060_st (A0.setP 0 1) 1 T 0 d1067_l0 = true := checkDesubChildren_cons_of d1073_ok d1067_l1_ok
private def d1067 : DesubTree := BS 1 d1067_l0
private theorem d1067_ok : checkDesubTree certSigmaS1Tbl h1060_st (A0.setP 0 1) d1067 = true := checkDesubTree_branchS_of rfl d1067_l0_ok
private def d1061_l1 : List DesubTree := d1067 :: d1061_l2
private theorem d1061_l1_ok : checkDesubChildren certSigmaS1Tbl h1060_st A0 0 F 1 d1061_l1 = true := checkDesubChildren_cons_of d1067_ok d1061_l2_ok
private def d1074_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d1074_tl_ok : checkDesubChildren certSigmaS1Tbl h1060_st (A0.setP 0 0) 1 T 4 d1074_tl = true := rfl
private def d1075 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d1075_ok : checkDesubTree certSigmaS1Tbl h1060_st ((A0.setP 0 0).setS 1 3) d1075 = true := rfl
private def d1074_l3 : List DesubTree := d1075 :: d1074_tl
private theorem d1074_l3_ok : checkDesubChildren certSigmaS1Tbl h1060_st (A0.setP 0 0) 1 T 3 d1074_l3 = true := checkDesubChildren_cons_of d1075_ok d1074_tl_ok
private def d1076 : DesubTree := (DG 0 0)
private theorem d1076_ok : checkDesubTree certSigmaS1Tbl h1060_st ((A0.setP 0 0).setS 1 2) d1076 = true := rfl
private def d1074_l2 : List DesubTree := d1076 :: d1074_l3
private theorem d1074_l2_ok : checkDesubChildren certSigmaS1Tbl h1060_st (A0.setP 0 0) 1 T 2 d1074_l2 = true := checkDesubChildren_cons_of d1076_ok d1074_l3_ok
private def d1077 : DesubTree := (DG 0 0)
private theorem d1077_ok : checkDesubTree certSigmaS1Tbl h1060_st ((A0.setP 0 0).setS 1 1) d1077 = true := rfl
private def d1074_l1 : List DesubTree := d1077 :: d1074_l2
private theorem d1074_l1_ok : checkDesubChildren certSigmaS1Tbl h1060_st (A0.setP 0 0) 1 T 1 d1074_l1 = true := checkDesubChildren_cons_of d1077_ok d1074_l2_ok
private def d1078 : DesubTree := (DG 0 0)
private theorem d1078_ok : checkDesubTree certSigmaS1Tbl h1060_st ((A0.setP 0 0).setS 1 0) d1078 = true := rfl
private def d1074_l0 : List DesubTree := d1078 :: d1074_l1
private theorem d1074_l0_ok : checkDesubChildren certSigmaS1Tbl h1060_st (A0.setP 0 0) 1 T 0 d1074_l0 = true := checkDesubChildren_cons_of d1078_ok d1074_l1_ok
private def d1074 : DesubTree := BS 1 d1074_l0
private theorem d1074_ok : checkDesubTree certSigmaS1Tbl h1060_st (A0.setP 0 0) d1074 = true := checkDesubTree_branchS_of rfl d1074_l0_ok
private def d1061_l0 : List DesubTree := d1074 :: d1061_l1
private theorem d1061_l0_ok : checkDesubChildren certSigmaS1Tbl h1060_st A0 0 F 0 d1061_l0 = true := checkDesubChildren_cons_of d1074_ok d1061_l1_ok
private def d1061 : DesubTree := BP 0 d1061_l0
private theorem d1061_ok : checkDesubTree certSigmaS1Tbl h1060_st A0 d1061 = true := checkDesubTree_branchP_of rfl d1061_l0_ok
private def h1060 : HereWit := HD d1061
private theorem h1060_ok : checkHereWit certSigmaS1Tbl st_2037 3 [T,F,F,T,F,T,T] h1060 = true := checkHereWit_deadDesub_of (st' := h1060_st) rfl d1061_ok
private def h1080_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,F,F,T,F,T,T,F]] [] [F])] 7)
private def d1081_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d1081_tl_ok : checkDesubChildren certSigmaS1Tbl h1080_st A0 0 F 7 d1081_tl = true := rfl
private def d1082 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d1082_ok : checkDesubTree certSigmaS1Tbl h1080_st (A0.setP 0 6) d1082 = true := rfl
private def d1081_l6 : List DesubTree := d1082 :: d1081_tl
private theorem d1081_l6_ok : checkDesubChildren certSigmaS1Tbl h1080_st A0 0 F 6 d1081_l6 = true := checkDesubChildren_cons_of d1082_ok d1081_tl_ok
private def d1083 : DesubTree := (DR 0)
private theorem d1083_ok : checkDesubTree certSigmaS1Tbl h1080_st (A0.setP 0 5) d1083 = true := rfl
private def d1081_l5 : List DesubTree := d1083 :: d1081_l6
private theorem d1081_l5_ok : checkDesubChildren certSigmaS1Tbl h1080_st A0 0 F 5 d1081_l5 = true := checkDesubChildren_cons_of d1083_ok d1081_l6_ok
private def d1084 : DesubTree := (DR 0)
private theorem d1084_ok : checkDesubTree certSigmaS1Tbl h1080_st (A0.setP 0 4) d1084 = true := rfl
private def d1081_l4 : List DesubTree := d1084 :: d1081_l5
private theorem d1081_l4_ok : checkDesubChildren certSigmaS1Tbl h1080_st A0 0 F 4 d1081_l4 = true := checkDesubChildren_cons_of d1084_ok d1081_l5_ok
private def d1085 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d1085_ok : checkDesubTree certSigmaS1Tbl h1080_st (A0.setP 0 3) d1085 = true := rfl
private def d1081_l3 : List DesubTree := d1085 :: d1081_l4
private theorem d1081_l3_ok : checkDesubChildren certSigmaS1Tbl h1080_st A0 0 F 3 d1081_l3 = true := checkDesubChildren_cons_of d1085_ok d1081_l4_ok
private def d1086 : DesubTree := (DR 0)
private theorem d1086_ok : checkDesubTree certSigmaS1Tbl h1080_st (A0.setP 0 2) d1086 = true := rfl
private def d1081_l2 : List DesubTree := d1086 :: d1081_l3
private theorem d1081_l2_ok : checkDesubChildren certSigmaS1Tbl h1080_st A0 0 F 2 d1081_l2 = true := checkDesubChildren_cons_of d1086_ok d1081_l3_ok
private def d1087_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d1087_tl_ok : checkDesubChildren certSigmaS1Tbl h1080_st (A0.setP 0 1) 1 T 6 d1087_tl = true := rfl
private def d1088 : DesubTree := (DG 0 0)
private theorem d1088_ok : checkDesubTree certSigmaS1Tbl h1080_st ((A0.setP 0 1).setS 1 5) d1088 = true := rfl
private def d1087_l5 : List DesubTree := d1088 :: d1087_tl
private theorem d1087_l5_ok : checkDesubChildren certSigmaS1Tbl h1080_st (A0.setP 0 1) 1 T 5 d1087_l5 = true := checkDesubChildren_cons_of d1088_ok d1087_tl_ok
private def d1089 : DesubTree := (DG 0 0)
private theorem d1089_ok : checkDesubTree certSigmaS1Tbl h1080_st ((A0.setP 0 1).setS 1 4) d1089 = true := rfl
private def d1087_l4 : List DesubTree := d1089 :: d1087_l5
private theorem d1087_l4_ok : checkDesubChildren certSigmaS1Tbl h1080_st (A0.setP 0 1) 1 T 4 d1087_l4 = true := checkDesubChildren_cons_of d1089_ok d1087_l5_ok
private def d1090 : DesubTree := (DG 0 0)
private theorem d1090_ok : checkDesubTree certSigmaS1Tbl h1080_st ((A0.setP 0 1).setS 1 3) d1090 = true := rfl
private def d1087_l3 : List DesubTree := d1090 :: d1087_l4
private theorem d1087_l3_ok : checkDesubChildren certSigmaS1Tbl h1080_st (A0.setP 0 1) 1 T 3 d1087_l3 = true := checkDesubChildren_cons_of d1090_ok d1087_l4_ok
private def d1091 : DesubTree := (DG 0 0)
private theorem d1091_ok : checkDesubTree certSigmaS1Tbl h1080_st ((A0.setP 0 1).setS 1 2) d1091 = true := rfl
private def d1087_l2 : List DesubTree := d1091 :: d1087_l3
private theorem d1087_l2_ok : checkDesubChildren certSigmaS1Tbl h1080_st (A0.setP 0 1) 1 T 2 d1087_l2 = true := checkDesubChildren_cons_of d1091_ok d1087_l3_ok
private def d1092 : DesubTree := (DG 0 0)
private theorem d1092_ok : checkDesubTree certSigmaS1Tbl h1080_st ((A0.setP 0 1).setS 1 1) d1092 = true := rfl
private def d1087_l1 : List DesubTree := d1092 :: d1087_l2
private theorem d1087_l1_ok : checkDesubChildren certSigmaS1Tbl h1080_st (A0.setP 0 1) 1 T 1 d1087_l1 = true := checkDesubChildren_cons_of d1092_ok d1087_l2_ok
private def d1093 : DesubTree := (DG 0 0)
private theorem d1093_ok : checkDesubTree certSigmaS1Tbl h1080_st ((A0.setP 0 1).setS 1 0) d1093 = true := rfl
private def d1087_l0 : List DesubTree := d1093 :: d1087_l1
private theorem d1087_l0_ok : checkDesubChildren certSigmaS1Tbl h1080_st (A0.setP 0 1) 1 T 0 d1087_l0 = true := checkDesubChildren_cons_of d1093_ok d1087_l1_ok
private def d1087 : DesubTree := BS 1 d1087_l0
private theorem d1087_ok : checkDesubTree certSigmaS1Tbl h1080_st (A0.setP 0 1) d1087 = true := checkDesubTree_branchS_of rfl d1087_l0_ok
private def d1081_l1 : List DesubTree := d1087 :: d1081_l2
private theorem d1081_l1_ok : checkDesubChildren certSigmaS1Tbl h1080_st A0 0 F 1 d1081_l1 = true := checkDesubChildren_cons_of d1087_ok d1081_l2_ok
private def d1094_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d1094_tl_ok : checkDesubChildren certSigmaS1Tbl h1080_st (A0.setP 0 0) 1 T 4 d1094_tl = true := rfl
private def d1095 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d1095_ok : checkDesubTree certSigmaS1Tbl h1080_st ((A0.setP 0 0).setS 1 3) d1095 = true := rfl
private def d1094_l3 : List DesubTree := d1095 :: d1094_tl
private theorem d1094_l3_ok : checkDesubChildren certSigmaS1Tbl h1080_st (A0.setP 0 0) 1 T 3 d1094_l3 = true := checkDesubChildren_cons_of d1095_ok d1094_tl_ok
private def d1096 : DesubTree := (DG 0 0)
private theorem d1096_ok : checkDesubTree certSigmaS1Tbl h1080_st ((A0.setP 0 0).setS 1 2) d1096 = true := rfl
private def d1094_l2 : List DesubTree := d1096 :: d1094_l3
private theorem d1094_l2_ok : checkDesubChildren certSigmaS1Tbl h1080_st (A0.setP 0 0) 1 T 2 d1094_l2 = true := checkDesubChildren_cons_of d1096_ok d1094_l3_ok
private def d1097 : DesubTree := (DG 0 0)
private theorem d1097_ok : checkDesubTree certSigmaS1Tbl h1080_st ((A0.setP 0 0).setS 1 1) d1097 = true := rfl
private def d1094_l1 : List DesubTree := d1097 :: d1094_l2
private theorem d1094_l1_ok : checkDesubChildren certSigmaS1Tbl h1080_st (A0.setP 0 0) 1 T 1 d1094_l1 = true := checkDesubChildren_cons_of d1097_ok d1094_l2_ok
private def d1098 : DesubTree := (DG 0 0)
private theorem d1098_ok : checkDesubTree certSigmaS1Tbl h1080_st ((A0.setP 0 0).setS 1 0) d1098 = true := rfl
private def d1094_l0 : List DesubTree := d1098 :: d1094_l1
private theorem d1094_l0_ok : checkDesubChildren certSigmaS1Tbl h1080_st (A0.setP 0 0) 1 T 0 d1094_l0 = true := checkDesubChildren_cons_of d1098_ok d1094_l1_ok
private def d1094 : DesubTree := BS 1 d1094_l0
private theorem d1094_ok : checkDesubTree certSigmaS1Tbl h1080_st (A0.setP 0 0) d1094 = true := checkDesubTree_branchS_of rfl d1094_l0_ok
private def d1081_l0 : List DesubTree := d1094 :: d1081_l1
private theorem d1081_l0_ok : checkDesubChildren certSigmaS1Tbl h1080_st A0 0 F 0 d1081_l0 = true := checkDesubChildren_cons_of d1094_ok d1081_l1_ok
private def d1081 : DesubTree := BP 0 d1081_l0
private theorem d1081_ok : checkDesubTree certSigmaS1Tbl h1080_st A0 d1081 = true := checkDesubTree_branchP_of rfl d1081_l0_ok
private def h1080 : HereWit := HD d1081
private theorem h1080_ok : checkHereWit certSigmaS1Tbl st_2037 3 [F,T,F,F,T,F,T,T] h1080 = true := checkHereWit_deadDesub_of (st' := h1080_st) rfl d1081_ok
private def h1100 : HereWit := (DF 2)
private theorem h1100_ok : checkHereWit certSigmaS1Tbl st_2037 3 [F,F,T,F,F,T,F,T,T] h1100 = true := rfl
private def t1101 : ShortTree := PF
private theorem t1101_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,F,F,T,F,F,T,F,T,T] t1101 = true := rfl
private def h1103 : HereWit := (DF 2)
private theorem h1103_ok : checkHereWit certSigmaS1Tbl st_2037 3 [T,F,F,T,F,F,T,F,T,T] h1103 = true := rfl
private def t1104 : ShortTree := PF
private theorem t1104_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,T,F,F,T,F,F,T,F,T,T] t1104 = true := rfl
private def h1106_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F])] 7)
private def d1107_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d1107_tl_ok : checkDesubChildren certSigmaS1Tbl h1106_st A0 0 F 7 d1107_tl = true := rfl
private def d1108 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d1108_ok : checkDesubTree certSigmaS1Tbl h1106_st (A0.setP 0 6) d1108 = true := rfl
private def d1107_l6 : List DesubTree := d1108 :: d1107_tl
private theorem d1107_l6_ok : checkDesubChildren certSigmaS1Tbl h1106_st A0 0 F 6 d1107_l6 = true := checkDesubChildren_cons_of d1108_ok d1107_tl_ok
private def d1109 : DesubTree := (DR 0)
private theorem d1109_ok : checkDesubTree certSigmaS1Tbl h1106_st (A0.setP 0 5) d1109 = true := rfl
private def d1107_l5 : List DesubTree := d1109 :: d1107_l6
private theorem d1107_l5_ok : checkDesubChildren certSigmaS1Tbl h1106_st A0 0 F 5 d1107_l5 = true := checkDesubChildren_cons_of d1109_ok d1107_l6_ok
private def d1110 : DesubTree := (DR 0)
private theorem d1110_ok : checkDesubTree certSigmaS1Tbl h1106_st (A0.setP 0 4) d1110 = true := rfl
private def d1107_l4 : List DesubTree := d1110 :: d1107_l5
private theorem d1107_l4_ok : checkDesubChildren certSigmaS1Tbl h1106_st A0 0 F 4 d1107_l4 = true := checkDesubChildren_cons_of d1110_ok d1107_l5_ok
private def d1111 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d1111_ok : checkDesubTree certSigmaS1Tbl h1106_st (A0.setP 0 3) d1111 = true := rfl
private def d1107_l3 : List DesubTree := d1111 :: d1107_l4
private theorem d1107_l3_ok : checkDesubChildren certSigmaS1Tbl h1106_st A0 0 F 3 d1107_l3 = true := checkDesubChildren_cons_of d1111_ok d1107_l4_ok
private def d1112 : DesubTree := (DR 0)
private theorem d1112_ok : checkDesubTree certSigmaS1Tbl h1106_st (A0.setP 0 2) d1112 = true := rfl
private def d1107_l2 : List DesubTree := d1112 :: d1107_l3
private theorem d1107_l2_ok : checkDesubChildren certSigmaS1Tbl h1106_st A0 0 F 2 d1107_l2 = true := checkDesubChildren_cons_of d1112_ok d1107_l3_ok
private def d1113_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d1113_tl_ok : checkDesubChildren certSigmaS1Tbl h1106_st (A0.setP 0 1) 1 T 6 d1113_tl = true := rfl
private def d1114 : DesubTree := (DG 0 0)
private theorem d1114_ok : checkDesubTree certSigmaS1Tbl h1106_st ((A0.setP 0 1).setS 1 5) d1114 = true := rfl
private def d1113_l5 : List DesubTree := d1114 :: d1113_tl
private theorem d1113_l5_ok : checkDesubChildren certSigmaS1Tbl h1106_st (A0.setP 0 1) 1 T 5 d1113_l5 = true := checkDesubChildren_cons_of d1114_ok d1113_tl_ok
private def d1115 : DesubTree := (DG 0 0)
private theorem d1115_ok : checkDesubTree certSigmaS1Tbl h1106_st ((A0.setP 0 1).setS 1 4) d1115 = true := rfl
private def d1113_l4 : List DesubTree := d1115 :: d1113_l5
private theorem d1113_l4_ok : checkDesubChildren certSigmaS1Tbl h1106_st (A0.setP 0 1) 1 T 4 d1113_l4 = true := checkDesubChildren_cons_of d1115_ok d1113_l5_ok
private def d1116 : DesubTree := (DG 0 0)
private theorem d1116_ok : checkDesubTree certSigmaS1Tbl h1106_st ((A0.setP 0 1).setS 1 3) d1116 = true := rfl
private def d1113_l3 : List DesubTree := d1116 :: d1113_l4
private theorem d1113_l3_ok : checkDesubChildren certSigmaS1Tbl h1106_st (A0.setP 0 1) 1 T 3 d1113_l3 = true := checkDesubChildren_cons_of d1116_ok d1113_l4_ok
private def d1117 : DesubTree := (DG 0 0)
private theorem d1117_ok : checkDesubTree certSigmaS1Tbl h1106_st ((A0.setP 0 1).setS 1 2) d1117 = true := rfl
private def d1113_l2 : List DesubTree := d1117 :: d1113_l3
private theorem d1113_l2_ok : checkDesubChildren certSigmaS1Tbl h1106_st (A0.setP 0 1) 1 T 2 d1113_l2 = true := checkDesubChildren_cons_of d1117_ok d1113_l3_ok
private def d1118 : DesubTree := (DG 0 0)
private theorem d1118_ok : checkDesubTree certSigmaS1Tbl h1106_st ((A0.setP 0 1).setS 1 1) d1118 = true := rfl
private def d1113_l1 : List DesubTree := d1118 :: d1113_l2
private theorem d1113_l1_ok : checkDesubChildren certSigmaS1Tbl h1106_st (A0.setP 0 1) 1 T 1 d1113_l1 = true := checkDesubChildren_cons_of d1118_ok d1113_l2_ok
private def d1119 : DesubTree := (DG 0 0)
private theorem d1119_ok : checkDesubTree certSigmaS1Tbl h1106_st ((A0.setP 0 1).setS 1 0) d1119 = true := rfl
private def d1113_l0 : List DesubTree := d1119 :: d1113_l1
private theorem d1113_l0_ok : checkDesubChildren certSigmaS1Tbl h1106_st (A0.setP 0 1) 1 T 0 d1113_l0 = true := checkDesubChildren_cons_of d1119_ok d1113_l1_ok
private def d1113 : DesubTree := BS 1 d1113_l0
private theorem d1113_ok : checkDesubTree certSigmaS1Tbl h1106_st (A0.setP 0 1) d1113 = true := checkDesubTree_branchS_of rfl d1113_l0_ok
private def d1107_l1 : List DesubTree := d1113 :: d1107_l2
private theorem d1107_l1_ok : checkDesubChildren certSigmaS1Tbl h1106_st A0 0 F 1 d1107_l1 = true := checkDesubChildren_cons_of d1113_ok d1107_l2_ok
private def d1120_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d1120_tl_ok : checkDesubChildren certSigmaS1Tbl h1106_st (A0.setP 0 0) 1 T 4 d1120_tl = true := rfl
private def d1121 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d1121_ok : checkDesubTree certSigmaS1Tbl h1106_st ((A0.setP 0 0).setS 1 3) d1121 = true := rfl
private def d1120_l3 : List DesubTree := d1121 :: d1120_tl
private theorem d1120_l3_ok : checkDesubChildren certSigmaS1Tbl h1106_st (A0.setP 0 0) 1 T 3 d1120_l3 = true := checkDesubChildren_cons_of d1121_ok d1120_tl_ok
private def d1122 : DesubTree := (DG 0 0)
private theorem d1122_ok : checkDesubTree certSigmaS1Tbl h1106_st ((A0.setP 0 0).setS 1 2) d1122 = true := rfl
private def d1120_l2 : List DesubTree := d1122 :: d1120_l3
private theorem d1120_l2_ok : checkDesubChildren certSigmaS1Tbl h1106_st (A0.setP 0 0) 1 T 2 d1120_l2 = true := checkDesubChildren_cons_of d1122_ok d1120_l3_ok
private def d1123 : DesubTree := (DG 0 0)
private theorem d1123_ok : checkDesubTree certSigmaS1Tbl h1106_st ((A0.setP 0 0).setS 1 1) d1123 = true := rfl
private def d1120_l1 : List DesubTree := d1123 :: d1120_l2
private theorem d1120_l1_ok : checkDesubChildren certSigmaS1Tbl h1106_st (A0.setP 0 0) 1 T 1 d1120_l1 = true := checkDesubChildren_cons_of d1123_ok d1120_l2_ok
private def d1124 : DesubTree := (DG 0 0)
private theorem d1124_ok : checkDesubTree certSigmaS1Tbl h1106_st ((A0.setP 0 0).setS 1 0) d1124 = true := rfl
private def d1120_l0 : List DesubTree := d1124 :: d1120_l1
private theorem d1120_l0_ok : checkDesubChildren certSigmaS1Tbl h1106_st (A0.setP 0 0) 1 T 0 d1120_l0 = true := checkDesubChildren_cons_of d1124_ok d1120_l1_ok
private def d1120 : DesubTree := BS 1 d1120_l0
private theorem d1120_ok : checkDesubTree certSigmaS1Tbl h1106_st (A0.setP 0 0) d1120 = true := checkDesubTree_branchS_of rfl d1120_l0_ok
private def d1107_l0 : List DesubTree := d1120 :: d1107_l1
private theorem d1107_l0_ok : checkDesubChildren certSigmaS1Tbl h1106_st A0 0 F 0 d1107_l0 = true := checkDesubChildren_cons_of d1120_ok d1107_l1_ok
private def d1107 : DesubTree := BP 0 d1107_l0
private theorem d1107_ok : checkDesubTree certSigmaS1Tbl h1106_st A0 d1107 = true := checkDesubTree_branchP_of rfl d1107_l0_ok
private def h1106 : HereWit := HD d1107
private theorem h1106_ok : checkHereWit certSigmaS1Tbl st_2037 3 [T,T,F,F,T,F,F,T,F,T,T] h1106 = true := checkHereWit_deadDesub_of (st' := h1106_st) rfl d1107_ok
private def t1125 : ShortTree := (SL (HS (SW 2421 0 1 2 0 [2,0,1,3,5,4,6,7,8])))
private theorem t1125_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,T,T,F,F,T,F,F,T,F,T,T] t1125 = true := rfl
private def t1126 : ShortTree := PF
private theorem t1126_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,T,T,F,F,T,F,F,T,F,T,T] t1126 = true := rfl
private def t1105 : ShortTree := SN (some h1106) t1125 t1126
private theorem t1105_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,T,F,F,T,F,F,T,F,T,T] t1105 = true := checkShortTree_node_of h1106_ok t1125_ok t1126_ok
private def t1102 : ShortTree := SN (some h1103) t1104 t1105
private theorem t1102_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,F,F,T,F,F,T,F,T,T] t1102 = true := checkShortTree_node_of h1103_ok t1104_ok t1105_ok
private def t1099 : ShortTree := SN (some h1100) t1101 t1102
private theorem t1099_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,F,T,F,F,T,F,T,T] t1099 = true := checkShortTree_node_of h1100_ok t1101_ok t1102_ok
private def t1127 : ShortTree := PF
private theorem t1127_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,F,T,F,F,T,F,T,T] t1127 = true := rfl
private def t1079 : ShortTree := SN (some h1080) t1099 t1127
private theorem t1079_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,T,F,F,T,F,T,T] t1079 = true := checkShortTree_node_of h1080_ok t1099_ok t1127_ok
private def h1129_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,T,T,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,T,F,F,T,F,T,T,F]] [] [F])] 7)
private def d1130_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d1130_tl_ok : checkDesubChildren certSigmaS1Tbl h1129_st A0 0 F 7 d1130_tl = true := rfl
private def d1131 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d1131_ok : checkDesubTree certSigmaS1Tbl h1129_st (A0.setP 0 6) d1131 = true := rfl
private def d1130_l6 : List DesubTree := d1131 :: d1130_tl
private theorem d1130_l6_ok : checkDesubChildren certSigmaS1Tbl h1129_st A0 0 F 6 d1130_l6 = true := checkDesubChildren_cons_of d1131_ok d1130_tl_ok
private def d1132 : DesubTree := (DR 0)
private theorem d1132_ok : checkDesubTree certSigmaS1Tbl h1129_st (A0.setP 0 5) d1132 = true := rfl
private def d1130_l5 : List DesubTree := d1132 :: d1130_l6
private theorem d1130_l5_ok : checkDesubChildren certSigmaS1Tbl h1129_st A0 0 F 5 d1130_l5 = true := checkDesubChildren_cons_of d1132_ok d1130_l6_ok
private def d1133 : DesubTree := (DR 0)
private theorem d1133_ok : checkDesubTree certSigmaS1Tbl h1129_st (A0.setP 0 4) d1133 = true := rfl
private def d1130_l4 : List DesubTree := d1133 :: d1130_l5
private theorem d1130_l4_ok : checkDesubChildren certSigmaS1Tbl h1129_st A0 0 F 4 d1130_l4 = true := checkDesubChildren_cons_of d1133_ok d1130_l5_ok
private def d1134 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d1134_ok : checkDesubTree certSigmaS1Tbl h1129_st (A0.setP 0 3) d1134 = true := rfl
private def d1130_l3 : List DesubTree := d1134 :: d1130_l4
private theorem d1130_l3_ok : checkDesubChildren certSigmaS1Tbl h1129_st A0 0 F 3 d1130_l3 = true := checkDesubChildren_cons_of d1134_ok d1130_l4_ok
private def d1135 : DesubTree := (DR 0)
private theorem d1135_ok : checkDesubTree certSigmaS1Tbl h1129_st (A0.setP 0 2) d1135 = true := rfl
private def d1130_l2 : List DesubTree := d1135 :: d1130_l3
private theorem d1130_l2_ok : checkDesubChildren certSigmaS1Tbl h1129_st A0 0 F 2 d1130_l2 = true := checkDesubChildren_cons_of d1135_ok d1130_l3_ok
private def d1136_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d1136_tl_ok : checkDesubChildren certSigmaS1Tbl h1129_st (A0.setP 0 1) 1 T 6 d1136_tl = true := rfl
private def d1137 : DesubTree := (DG 0 0)
private theorem d1137_ok : checkDesubTree certSigmaS1Tbl h1129_st ((A0.setP 0 1).setS 1 5) d1137 = true := rfl
private def d1136_l5 : List DesubTree := d1137 :: d1136_tl
private theorem d1136_l5_ok : checkDesubChildren certSigmaS1Tbl h1129_st (A0.setP 0 1) 1 T 5 d1136_l5 = true := checkDesubChildren_cons_of d1137_ok d1136_tl_ok
private def d1138 : DesubTree := (DG 0 0)
private theorem d1138_ok : checkDesubTree certSigmaS1Tbl h1129_st ((A0.setP 0 1).setS 1 4) d1138 = true := rfl
private def d1136_l4 : List DesubTree := d1138 :: d1136_l5
private theorem d1136_l4_ok : checkDesubChildren certSigmaS1Tbl h1129_st (A0.setP 0 1) 1 T 4 d1136_l4 = true := checkDesubChildren_cons_of d1138_ok d1136_l5_ok
private def d1139 : DesubTree := (DG 0 0)
private theorem d1139_ok : checkDesubTree certSigmaS1Tbl h1129_st ((A0.setP 0 1).setS 1 3) d1139 = true := rfl
private def d1136_l3 : List DesubTree := d1139 :: d1136_l4
private theorem d1136_l3_ok : checkDesubChildren certSigmaS1Tbl h1129_st (A0.setP 0 1) 1 T 3 d1136_l3 = true := checkDesubChildren_cons_of d1139_ok d1136_l4_ok
private def d1140 : DesubTree := (DG 0 0)
private theorem d1140_ok : checkDesubTree certSigmaS1Tbl h1129_st ((A0.setP 0 1).setS 1 2) d1140 = true := rfl
private def d1136_l2 : List DesubTree := d1140 :: d1136_l3
private theorem d1136_l2_ok : checkDesubChildren certSigmaS1Tbl h1129_st (A0.setP 0 1) 1 T 2 d1136_l2 = true := checkDesubChildren_cons_of d1140_ok d1136_l3_ok
private def d1141 : DesubTree := (DG 0 0)
private theorem d1141_ok : checkDesubTree certSigmaS1Tbl h1129_st ((A0.setP 0 1).setS 1 1) d1141 = true := rfl
private def d1136_l1 : List DesubTree := d1141 :: d1136_l2
private theorem d1136_l1_ok : checkDesubChildren certSigmaS1Tbl h1129_st (A0.setP 0 1) 1 T 1 d1136_l1 = true := checkDesubChildren_cons_of d1141_ok d1136_l2_ok
private def d1142 : DesubTree := (DG 0 0)
private theorem d1142_ok : checkDesubTree certSigmaS1Tbl h1129_st ((A0.setP 0 1).setS 1 0) d1142 = true := rfl
private def d1136_l0 : List DesubTree := d1142 :: d1136_l1
private theorem d1136_l0_ok : checkDesubChildren certSigmaS1Tbl h1129_st (A0.setP 0 1) 1 T 0 d1136_l0 = true := checkDesubChildren_cons_of d1142_ok d1136_l1_ok
private def d1136 : DesubTree := BS 1 d1136_l0
private theorem d1136_ok : checkDesubTree certSigmaS1Tbl h1129_st (A0.setP 0 1) d1136 = true := checkDesubTree_branchS_of rfl d1136_l0_ok
private def d1130_l1 : List DesubTree := d1136 :: d1130_l2
private theorem d1130_l1_ok : checkDesubChildren certSigmaS1Tbl h1129_st A0 0 F 1 d1130_l1 = true := checkDesubChildren_cons_of d1136_ok d1130_l2_ok
private def d1143_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d1143_tl_ok : checkDesubChildren certSigmaS1Tbl h1129_st (A0.setP 0 0) 1 T 4 d1143_tl = true := rfl
private def d1144 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d1144_ok : checkDesubTree certSigmaS1Tbl h1129_st ((A0.setP 0 0).setS 1 3) d1144 = true := rfl
private def d1143_l3 : List DesubTree := d1144 :: d1143_tl
private theorem d1143_l3_ok : checkDesubChildren certSigmaS1Tbl h1129_st (A0.setP 0 0) 1 T 3 d1143_l3 = true := checkDesubChildren_cons_of d1144_ok d1143_tl_ok
private def d1145 : DesubTree := (DG 0 0)
private theorem d1145_ok : checkDesubTree certSigmaS1Tbl h1129_st ((A0.setP 0 0).setS 1 2) d1145 = true := rfl
private def d1143_l2 : List DesubTree := d1145 :: d1143_l3
private theorem d1143_l2_ok : checkDesubChildren certSigmaS1Tbl h1129_st (A0.setP 0 0) 1 T 2 d1143_l2 = true := checkDesubChildren_cons_of d1145_ok d1143_l3_ok
private def d1146 : DesubTree := (DG 0 0)
private theorem d1146_ok : checkDesubTree certSigmaS1Tbl h1129_st ((A0.setP 0 0).setS 1 1) d1146 = true := rfl
private def d1143_l1 : List DesubTree := d1146 :: d1143_l2
private theorem d1143_l1_ok : checkDesubChildren certSigmaS1Tbl h1129_st (A0.setP 0 0) 1 T 1 d1143_l1 = true := checkDesubChildren_cons_of d1146_ok d1143_l2_ok
private def d1147 : DesubTree := (DG 0 0)
private theorem d1147_ok : checkDesubTree certSigmaS1Tbl h1129_st ((A0.setP 0 0).setS 1 0) d1147 = true := rfl
private def d1143_l0 : List DesubTree := d1147 :: d1143_l1
private theorem d1143_l0_ok : checkDesubChildren certSigmaS1Tbl h1129_st (A0.setP 0 0) 1 T 0 d1143_l0 = true := checkDesubChildren_cons_of d1147_ok d1143_l1_ok
private def d1143 : DesubTree := BS 1 d1143_l0
private theorem d1143_ok : checkDesubTree certSigmaS1Tbl h1129_st (A0.setP 0 0) d1143 = true := checkDesubTree_branchS_of rfl d1143_l0_ok
private def d1130_l0 : List DesubTree := d1143 :: d1130_l1
private theorem d1130_l0_ok : checkDesubChildren certSigmaS1Tbl h1129_st A0 0 F 0 d1130_l0 = true := checkDesubChildren_cons_of d1143_ok d1130_l1_ok
private def d1130 : DesubTree := BP 0 d1130_l0
private theorem d1130_ok : checkDesubTree certSigmaS1Tbl h1129_st A0 d1130 = true := checkDesubTree_branchP_of rfl d1130_l0_ok
private def h1129 : HereWit := HD d1130
private theorem h1129_ok : checkHereWit certSigmaS1Tbl st_2037 3 [T,T,F,F,T,F,T,T] h1129 = true := checkHereWit_deadDesub_of (st' := h1129_st) rfl d1130_ok
private def h1149 : HereWit := (DF 2)
private theorem h1149_ok : checkHereWit certSigmaS1Tbl st_2037 3 [F,T,T,F,F,T,F,T,T] h1149 = true := rfl
private def t1150 : ShortTree := PF
private theorem t1150_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,F,T,T,F,F,T,F,T,T] t1150 = true := rfl
private def h1152_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T,F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,T,T,F,F,T,F,T,T,F]] [] [F])] 7)
private def d1153_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d1153_tl_ok : checkDesubChildren certSigmaS1Tbl h1152_st A0 0 F 7 d1153_tl = true := rfl
private def d1154 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d1154_ok : checkDesubTree certSigmaS1Tbl h1152_st (A0.setP 0 6) d1154 = true := rfl
private def d1153_l6 : List DesubTree := d1154 :: d1153_tl
private theorem d1153_l6_ok : checkDesubChildren certSigmaS1Tbl h1152_st A0 0 F 6 d1153_l6 = true := checkDesubChildren_cons_of d1154_ok d1153_tl_ok
private def d1155 : DesubTree := (DR 0)
private theorem d1155_ok : checkDesubTree certSigmaS1Tbl h1152_st (A0.setP 0 5) d1155 = true := rfl
private def d1153_l5 : List DesubTree := d1155 :: d1153_l6
private theorem d1153_l5_ok : checkDesubChildren certSigmaS1Tbl h1152_st A0 0 F 5 d1153_l5 = true := checkDesubChildren_cons_of d1155_ok d1153_l6_ok
private def d1156 : DesubTree := (DR 0)
private theorem d1156_ok : checkDesubTree certSigmaS1Tbl h1152_st (A0.setP 0 4) d1156 = true := rfl
private def d1153_l4 : List DesubTree := d1156 :: d1153_l5
private theorem d1153_l4_ok : checkDesubChildren certSigmaS1Tbl h1152_st A0 0 F 4 d1153_l4 = true := checkDesubChildren_cons_of d1156_ok d1153_l5_ok
private def d1157 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d1157_ok : checkDesubTree certSigmaS1Tbl h1152_st (A0.setP 0 3) d1157 = true := rfl
private def d1153_l3 : List DesubTree := d1157 :: d1153_l4
private theorem d1153_l3_ok : checkDesubChildren certSigmaS1Tbl h1152_st A0 0 F 3 d1153_l3 = true := checkDesubChildren_cons_of d1157_ok d1153_l4_ok
private def d1158 : DesubTree := (DR 0)
private theorem d1158_ok : checkDesubTree certSigmaS1Tbl h1152_st (A0.setP 0 2) d1158 = true := rfl
private def d1153_l2 : List DesubTree := d1158 :: d1153_l3
private theorem d1153_l2_ok : checkDesubChildren certSigmaS1Tbl h1152_st A0 0 F 2 d1153_l2 = true := checkDesubChildren_cons_of d1158_ok d1153_l3_ok
private def d1159_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d1159_tl_ok : checkDesubChildren certSigmaS1Tbl h1152_st (A0.setP 0 1) 1 T 6 d1159_tl = true := rfl
private def d1160 : DesubTree := (DG 0 0)
private theorem d1160_ok : checkDesubTree certSigmaS1Tbl h1152_st ((A0.setP 0 1).setS 1 5) d1160 = true := rfl
private def d1159_l5 : List DesubTree := d1160 :: d1159_tl
private theorem d1159_l5_ok : checkDesubChildren certSigmaS1Tbl h1152_st (A0.setP 0 1) 1 T 5 d1159_l5 = true := checkDesubChildren_cons_of d1160_ok d1159_tl_ok
private def d1161 : DesubTree := (DG 0 0)
private theorem d1161_ok : checkDesubTree certSigmaS1Tbl h1152_st ((A0.setP 0 1).setS 1 4) d1161 = true := rfl
private def d1159_l4 : List DesubTree := d1161 :: d1159_l5
private theorem d1159_l4_ok : checkDesubChildren certSigmaS1Tbl h1152_st (A0.setP 0 1) 1 T 4 d1159_l4 = true := checkDesubChildren_cons_of d1161_ok d1159_l5_ok
private def d1162 : DesubTree := (DG 0 0)
private theorem d1162_ok : checkDesubTree certSigmaS1Tbl h1152_st ((A0.setP 0 1).setS 1 3) d1162 = true := rfl
private def d1159_l3 : List DesubTree := d1162 :: d1159_l4
private theorem d1159_l3_ok : checkDesubChildren certSigmaS1Tbl h1152_st (A0.setP 0 1) 1 T 3 d1159_l3 = true := checkDesubChildren_cons_of d1162_ok d1159_l4_ok
private def d1163 : DesubTree := (DG 0 0)
private theorem d1163_ok : checkDesubTree certSigmaS1Tbl h1152_st ((A0.setP 0 1).setS 1 2) d1163 = true := rfl
private def d1159_l2 : List DesubTree := d1163 :: d1159_l3
private theorem d1159_l2_ok : checkDesubChildren certSigmaS1Tbl h1152_st (A0.setP 0 1) 1 T 2 d1159_l2 = true := checkDesubChildren_cons_of d1163_ok d1159_l3_ok
private def d1164 : DesubTree := (DG 0 0)
private theorem d1164_ok : checkDesubTree certSigmaS1Tbl h1152_st ((A0.setP 0 1).setS 1 1) d1164 = true := rfl
private def d1159_l1 : List DesubTree := d1164 :: d1159_l2
private theorem d1159_l1_ok : checkDesubChildren certSigmaS1Tbl h1152_st (A0.setP 0 1) 1 T 1 d1159_l1 = true := checkDesubChildren_cons_of d1164_ok d1159_l2_ok
private def d1165 : DesubTree := (DG 0 0)
private theorem d1165_ok : checkDesubTree certSigmaS1Tbl h1152_st ((A0.setP 0 1).setS 1 0) d1165 = true := rfl
private def d1159_l0 : List DesubTree := d1165 :: d1159_l1
private theorem d1159_l0_ok : checkDesubChildren certSigmaS1Tbl h1152_st (A0.setP 0 1) 1 T 0 d1159_l0 = true := checkDesubChildren_cons_of d1165_ok d1159_l1_ok
private def d1159 : DesubTree := BS 1 d1159_l0
private theorem d1159_ok : checkDesubTree certSigmaS1Tbl h1152_st (A0.setP 0 1) d1159 = true := checkDesubTree_branchS_of rfl d1159_l0_ok
private def d1153_l1 : List DesubTree := d1159 :: d1153_l2
private theorem d1153_l1_ok : checkDesubChildren certSigmaS1Tbl h1152_st A0 0 F 1 d1153_l1 = true := checkDesubChildren_cons_of d1159_ok d1153_l2_ok
private def d1166_tl : List DesubTree := [(DG 0 0),(BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d1166_tl_ok : checkDesubChildren certSigmaS1Tbl h1152_st (A0.setP 0 0) 1 T 4 d1166_tl = true := rfl
private def d1167 : DesubTree := (BP 2 [(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d1167_ok : checkDesubTree certSigmaS1Tbl h1152_st ((A0.setP 0 0).setS 1 3) d1167 = true := rfl
private def d1166_l3 : List DesubTree := d1167 :: d1166_tl
private theorem d1166_l3_ok : checkDesubChildren certSigmaS1Tbl h1152_st (A0.setP 0 0) 1 T 3 d1166_l3 = true := checkDesubChildren_cons_of d1167_ok d1166_tl_ok
private def d1168 : DesubTree := (DG 0 0)
private theorem d1168_ok : checkDesubTree certSigmaS1Tbl h1152_st ((A0.setP 0 0).setS 1 2) d1168 = true := rfl
private def d1166_l2 : List DesubTree := d1168 :: d1166_l3
private theorem d1166_l2_ok : checkDesubChildren certSigmaS1Tbl h1152_st (A0.setP 0 0) 1 T 2 d1166_l2 = true := checkDesubChildren_cons_of d1168_ok d1166_l3_ok
private def d1169 : DesubTree := (DG 0 0)
private theorem d1169_ok : checkDesubTree certSigmaS1Tbl h1152_st ((A0.setP 0 0).setS 1 1) d1169 = true := rfl
private def d1166_l1 : List DesubTree := d1169 :: d1166_l2
private theorem d1166_l1_ok : checkDesubChildren certSigmaS1Tbl h1152_st (A0.setP 0 0) 1 T 1 d1166_l1 = true := checkDesubChildren_cons_of d1169_ok d1166_l2_ok
private def d1170 : DesubTree := (DG 0 0)
private theorem d1170_ok : checkDesubTree certSigmaS1Tbl h1152_st ((A0.setP 0 0).setS 1 0) d1170 = true := rfl
private def d1166_l0 : List DesubTree := d1170 :: d1166_l1
private theorem d1166_l0_ok : checkDesubChildren certSigmaS1Tbl h1152_st (A0.setP 0 0) 1 T 0 d1166_l0 = true := checkDesubChildren_cons_of d1170_ok d1166_l1_ok
private def d1166 : DesubTree := BS 1 d1166_l0
private theorem d1166_ok : checkDesubTree certSigmaS1Tbl h1152_st (A0.setP 0 0) d1166 = true := checkDesubTree_branchS_of rfl d1166_l0_ok
private def d1153_l0 : List DesubTree := d1166 :: d1153_l1
private theorem d1153_l0_ok : checkDesubChildren certSigmaS1Tbl h1152_st A0 0 F 0 d1153_l0 = true := checkDesubChildren_cons_of d1166_ok d1153_l1_ok
private def d1153 : DesubTree := BP 0 d1153_l0
private theorem d1153_ok : checkDesubTree certSigmaS1Tbl h1152_st A0 d1153 = true := checkDesubTree_branchP_of rfl d1153_l0_ok
private def h1152 : HereWit := HD d1153
private theorem h1152_ok : checkHereWit certSigmaS1Tbl st_2037 3 [T,F,T,T,F,F,T,F,T,T] h1152 = true := checkHereWit_deadDesub_of (st' := h1152_st) rfl d1153_ok
private def t1171 : ShortTree := (SN (some (HS (SW 2422 0 1 2 0 [2,0,1,3,5,4,6,7,8]))) (SL (DF 2)) PF)
private theorem t1171_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,T,F,T,T,F,F,T,F,T,T] t1171 = true := rfl
private def t1172 : ShortTree := PF
private theorem t1172_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,T,F,T,T,F,F,T,F,T,T] t1172 = true := rfl
private def t1151 : ShortTree := SN (some h1152) t1171 t1172
private theorem t1151_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,F,T,T,F,F,T,F,T,T] t1151 = true := checkShortTree_node_of h1152_ok t1171_ok t1172_ok
private def t1148 : ShortTree := SN (some h1149) t1150 t1151
private theorem t1148_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,T,T,F,F,T,F,T,T] t1148 = true := checkShortTree_node_of h1149_ok t1150_ok t1151_ok
private def t1173 : ShortTree := PF
private theorem t1173_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,T,T,F,F,T,F,T,T] t1173 = true := rfl
private def t1128 : ShortTree := SN (some h1129) t1148 t1173
private theorem t1128_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,T,F,F,T,F,T,T] t1128 = true := checkShortTree_node_of h1129_ok t1148_ok t1173_ok
private def t1059 : ShortTree := SN (some h1060) t1079 t1128
private theorem t1059_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,F,F,T,F,T,T] t1059 = true := checkShortTree_node_of h1060_ok t1079_ok t1128_ok
private def t1056 : ShortTree := SN (some h1057) t1058 t1059
private theorem t1056_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,F,T,F,T,T] t1056 = true := checkShortTree_node_of h1057_ok t1058_ok t1059_ok
private def t1174 : ShortTree := PF
private theorem t1174_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,F,T,F,T,T] t1174 = true := rfl
private def t1054 : ShortTree := SN (some h1055) t1056 t1174
private theorem t1054_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,T,F,T,T] t1054 = true := checkShortTree_node_of h1055_ok t1056_ok t1174_ok
private def t1175 : ShortTree := PF
private theorem t1175_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,T,F,T,T] t1175 = true := rfl
private def t1034 : ShortTree := SN (some h1035) t1054 t1175
private theorem t1034_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,F,T,T] t1034 = true := checkShortTree_node_of h1035_ok t1054_ok t1175_ok
private def t829 : ShortTree := SN (some h830) t849 t1034
private theorem t829_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [F,T,T] t829 = true := checkShortTree_node_of h830_ok t849_ok t1034_ok
private def t1176 : ShortTree := PF
private theorem t1176_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,T,T] t1176 = true := rfl
private def t809 : ShortTree := SN (some h810) t829 t1176
private theorem t809_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T,T] t809 = true := checkShortTree_node_of h810_ok t829_ok t1176_ok
private def t441 : ShortTree := SN (some h442) t443 t809
private theorem t441_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [T] t441 = true := checkShortTree_node_of h442_ok t443_ok t809_ok
private def t0 : ShortTree := SN none t1 t441
private theorem t0_ok : checkShortTree certSigmaS1Tbl st_2037 3 F [] t0 = true := checkShortTree_node_of rfl t1_ok t441_ok
private theorem st_2037_ok : ∃ st mv, certSigmaS1Tbl.get 2037 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2037) (mv := MF 3 F (LS (SW 2406 0 1 2 3 [0,1,2,3,4,5,6,7,8])) t0) rfl (checkSigmaMove_freeze_of rfl rfl t0_ok)

theorem sigmaS1P25_ok :
    ∀ i, 2037 ≤ i → i < 2038 →
      ∃ st mv, certSigmaS1Tbl.get i = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true := by
  intro i hlo hhi
  exact (by omega : 2037 = i) ▸ st_2037_ok

end SigmaS1P25

end XYXAvoid
