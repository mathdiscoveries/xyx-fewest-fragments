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
# Pure-Kernel `W_sigma` Verification Part 17 for `S1` (states 1735..1809)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS1P17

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

private def st_1735 : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,3,1] [[F],[T]] [] [F]),(SF [3,0,3] [[T],[F]] [] [T]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,2,3] [[T],[F]] [] [T])] 3)
private def h2 : HereWit := (DF 1)
private theorem h2_ok : checkHereWit certSigmaS1Tbl st_1735 2 [F] h2 = true := rfl
private def t3 : ShortTree := (PL 1 1)
private theorem t3_ok : checkShortTree certSigmaS1Tbl st_1735 2 T [F,F] t3 = true := rfl
private def h5 : HereWit := (DF 8)
private theorem h5_ok : checkHereWit certSigmaS1Tbl st_1735 2 [F,T] h5 = true := rfl
private def t6 : ShortTree := (PL 8 1)
private theorem t6_ok : checkShortTree certSigmaS1Tbl st_1735 2 T [F,T,F] t6 = true := rfl
private def h8_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,T,F]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F]] [] [F]),(SF [1,3,1] [[F],[T]] [] [F]),(SF [3,0,3] [[T],[F]] [] [T]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,3] [[T,F,T,T,F]] [] [T])] 3)
private def d9_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d9_tl_ok : checkDesubChildren certSigmaS1Tbl h8_st A0 0 F 7 d9_tl = true := rfl
private def d10 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 1 [(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 1 0),(DG 0 1),(DG 1 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d10_ok : checkDesubTree certSigmaS1Tbl h8_st (A0.setP 0 6) d10 = true := rfl
private def d9_l6 : List DesubTree := d10 :: d9_tl
private theorem d9_l6_ok : checkDesubChildren certSigmaS1Tbl h8_st A0 0 F 6 d9_l6 = true := checkDesubChildren_cons_of d10_ok d9_tl_ok
private def d11 : DesubTree := (DR 0)
private theorem d11_ok : checkDesubTree certSigmaS1Tbl h8_st (A0.setP 0 5) d11 = true := rfl
private def d9_l5 : List DesubTree := d11 :: d9_l6
private theorem d9_l5_ok : checkDesubChildren certSigmaS1Tbl h8_st A0 0 F 5 d9_l5 = true := checkDesubChildren_cons_of d11_ok d9_l6_ok
private def d12 : DesubTree := (DR 0)
private theorem d12_ok : checkDesubTree certSigmaS1Tbl h8_st (A0.setP 0 4) d12 = true := rfl
private def d9_l4 : List DesubTree := d12 :: d9_l5
private theorem d9_l4_ok : checkDesubChildren certSigmaS1Tbl h8_st A0 0 F 4 d9_l4 = true := checkDesubChildren_cons_of d12_ok d9_l5_ok
private def d13 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0)])
private theorem d13_ok : checkDesubTree certSigmaS1Tbl h8_st (A0.setP 0 3) d13 = true := rfl
private def d9_l3 : List DesubTree := d13 :: d9_l4
private theorem d9_l3_ok : checkDesubChildren certSigmaS1Tbl h8_st A0 0 F 3 d9_l3 = true := checkDesubChildren_cons_of d13_ok d9_l4_ok
private def d14 : DesubTree := (DR 0)
private theorem d14_ok : checkDesubTree certSigmaS1Tbl h8_st (A0.setP 0 2) d14 = true := rfl
private def d9_l2 : List DesubTree := d14 :: d9_l3
private theorem d9_l2_ok : checkDesubChildren certSigmaS1Tbl h8_st A0 0 F 2 d9_l2 = true := checkDesubChildren_cons_of d14_ok d9_l3_ok
private def d15 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)])])
private theorem d15_ok : checkDesubTree certSigmaS1Tbl h8_st (A0.setP 0 1) d15 = true := rfl
private def d9_l1 : List DesubTree := d15 :: d9_l2
private theorem d9_l1_ok : checkDesubChildren certSigmaS1Tbl h8_st A0 0 F 1 d9_l1 = true := checkDesubChildren_cons_of d15_ok d9_l2_ok
private def d16 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d16_ok : checkDesubTree certSigmaS1Tbl h8_st (A0.setP 0 0) d16 = true := rfl
private def d9_l0 : List DesubTree := d16 :: d9_l1
private theorem d9_l0_ok : checkDesubChildren certSigmaS1Tbl h8_st A0 0 F 0 d9_l0 = true := checkDesubChildren_cons_of d16_ok d9_l1_ok
private def d9 : DesubTree := BP 0 d9_l0
private theorem d9_ok : checkDesubTree certSigmaS1Tbl h8_st A0 d9 = true := checkDesubTree_branchP_of rfl d9_l0_ok
private def h8 : HereWit := HD d9
private theorem h8_ok : checkHereWit certSigmaS1Tbl st_1735 2 [F,T,T] h8 = true := checkHereWit_deadDesub_of (st' := h8_st) rfl d9_ok
private def h18_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F]] [] [F]),(SF [1,3,1] [[F],[T]] [] [F]),(SF [3,0,3] [[T],[F]] [] [T]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,3] [[T,F,T,T,F,F]] [] [T])] 3)
private def d19_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 1 0),(DG 0 1),(DG 1 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d19_tl_ok : checkDesubChildren certSigmaS1Tbl h18_st A0 0 F 7 d19_tl = true := rfl
private def d20 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d20_ok : checkDesubTree certSigmaS1Tbl h18_st (A0.setP 0 6) d20 = true := rfl
private def d19_l6 : List DesubTree := d20 :: d19_tl
private theorem d19_l6_ok : checkDesubChildren certSigmaS1Tbl h18_st A0 0 F 6 d19_l6 = true := checkDesubChildren_cons_of d20_ok d19_tl_ok
private def d21 : DesubTree := (DR 0)
private theorem d21_ok : checkDesubTree certSigmaS1Tbl h18_st (A0.setP 0 5) d21 = true := rfl
private def d19_l5 : List DesubTree := d21 :: d19_l6
private theorem d19_l5_ok : checkDesubChildren certSigmaS1Tbl h18_st A0 0 F 5 d19_l5 = true := checkDesubChildren_cons_of d21_ok d19_l6_ok
private def d22 : DesubTree := (DR 0)
private theorem d22_ok : checkDesubTree certSigmaS1Tbl h18_st (A0.setP 0 4) d22 = true := rfl
private def d19_l4 : List DesubTree := d22 :: d19_l5
private theorem d19_l4_ok : checkDesubChildren certSigmaS1Tbl h18_st A0 0 F 4 d19_l4 = true := checkDesubChildren_cons_of d22_ok d19_l5_ok
private def d23 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0)])
private theorem d23_ok : checkDesubTree certSigmaS1Tbl h18_st (A0.setP 0 3) d23 = true := rfl
private def d19_l3 : List DesubTree := d23 :: d19_l4
private theorem d19_l3_ok : checkDesubChildren certSigmaS1Tbl h18_st A0 0 F 3 d19_l3 = true := checkDesubChildren_cons_of d23_ok d19_l4_ok
private def d24 : DesubTree := (DR 0)
private theorem d24_ok : checkDesubTree certSigmaS1Tbl h18_st (A0.setP 0 2) d24 = true := rfl
private def d19_l2 : List DesubTree := d24 :: d19_l3
private theorem d19_l2_ok : checkDesubChildren certSigmaS1Tbl h18_st A0 0 F 2 d19_l2 = true := checkDesubChildren_cons_of d24_ok d19_l3_ok
private def d25 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)])])
private theorem d25_ok : checkDesubTree certSigmaS1Tbl h18_st (A0.setP 0 1) d25 = true := rfl
private def d19_l1 : List DesubTree := d25 :: d19_l2
private theorem d19_l1_ok : checkDesubChildren certSigmaS1Tbl h18_st A0 0 F 1 d19_l1 = true := checkDesubChildren_cons_of d25_ok d19_l2_ok
private def d26 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d26_ok : checkDesubTree certSigmaS1Tbl h18_st (A0.setP 0 0) d26 = true := rfl
private def d19_l0 : List DesubTree := d26 :: d19_l1
private theorem d19_l0_ok : checkDesubChildren certSigmaS1Tbl h18_st A0 0 F 0 d19_l0 = true := checkDesubChildren_cons_of d26_ok d19_l1_ok
private def d19 : DesubTree := BP 0 d19_l0
private theorem d19_ok : checkDesubTree certSigmaS1Tbl h18_st A0 d19 = true := checkDesubTree_branchP_of rfl d19_l0_ok
private def h18 : HereWit := HD d19
private theorem h18_ok : checkHereWit certSigmaS1Tbl st_1735 2 [F,T,T,F] h18 = true := checkHereWit_deadDesub_of (st' := h18_st) rfl d19_ok
private def t27 : ShortTree := (SN (some (DF 1)) PF (SN (some (HS (SW 2072 0 1 3 0 [1,0,2,3,4,5,6,7,8]))) (SN (some (DF 8)) (PL 8 1) (PL 1 1)) (PL 1 1)))
private theorem t27_ok : checkShortTree certSigmaS1Tbl st_1735 2 T [F,T,T,F,F] t27 = true := rfl
private def t28 : ShortTree := PF
private theorem t28_ok : checkShortTree certSigmaS1Tbl st_1735 2 T [F,T,T,F,T] t28 = true := rfl
private def t17 : ShortTree := SN (some h18) t27 t28
private theorem t17_ok : checkShortTree certSigmaS1Tbl st_1735 2 T [F,T,T,F] t17 = true := checkShortTree_node_of h18_ok t27_ok t28_ok
private def t29 : ShortTree := PF
private theorem t29_ok : checkShortTree certSigmaS1Tbl st_1735 2 T [F,T,T,T] t29 = true := rfl
private def t7 : ShortTree := SN (some h8) t17 t29
private theorem t7_ok : checkShortTree certSigmaS1Tbl st_1735 2 T [F,T,T] t7 = true := checkShortTree_node_of h8_ok t17_ok t29_ok
private def t4 : ShortTree := SN (some h5) t6 t7
private theorem t4_ok : checkShortTree certSigmaS1Tbl st_1735 2 T [F,T] t4 = true := checkShortTree_node_of h5_ok t6_ok t7_ok
private def t1 : ShortTree := SN (some h2) t3 t4
private theorem t1_ok : checkShortTree certSigmaS1Tbl st_1735 2 T [F] t1 = true := checkShortTree_node_of h2_ok t3_ok t4_ok
private def h31 : HereWit := (HS (SW 2717 0 1 3 0 [1,0,2,3,4,5,6,7,8]))
private theorem h31_ok : checkHereWit certSigmaS1Tbl st_1735 2 [T] h31 = true := rfl
private def h33_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,F]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F]] [] [F]),(SF [1,3,1] [[F],[T]] [] [F]),(SF [3,0,3] [[T],[F]] [] [T]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,3] [[T,T,F,F]] [] [T])] 3)
private def d34_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d34_tl_ok : checkDesubChildren certSigmaS1Tbl h33_st A0 0 F 4 d34_tl = true := rfl
private def d35 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0)])
private theorem d35_ok : checkDesubTree certSigmaS1Tbl h33_st (A0.setP 0 3) d35 = true := rfl
private def d34_l3 : List DesubTree := d35 :: d34_tl
private theorem d34_l3_ok : checkDesubChildren certSigmaS1Tbl h33_st A0 0 F 3 d34_l3 = true := checkDesubChildren_cons_of d35_ok d34_tl_ok
private def d36 : DesubTree := (DR 0)
private theorem d36_ok : checkDesubTree certSigmaS1Tbl h33_st (A0.setP 0 2) d36 = true := rfl
private def d34_l2 : List DesubTree := d36 :: d34_l3
private theorem d34_l2_ok : checkDesubChildren certSigmaS1Tbl h33_st A0 0 F 2 d34_l2 = true := checkDesubChildren_cons_of d36_ok d34_l3_ok
private def d37_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 1 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 3)]),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 1 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 3)])]
private theorem d37_tl_ok : checkDesubChildren certSigmaS1Tbl h33_st (A0.setP 0 1) 1 T 6 d37_tl = true := rfl
private def d38 : DesubTree := (DG 0 0)
private theorem d38_ok : checkDesubTree certSigmaS1Tbl h33_st ((A0.setP 0 1).setS 1 5) d38 = true := rfl
private def d37_l5 : List DesubTree := d38 :: d37_tl
private theorem d37_l5_ok : checkDesubChildren certSigmaS1Tbl h33_st (A0.setP 0 1) 1 T 5 d37_l5 = true := checkDesubChildren_cons_of d38_ok d37_tl_ok
private def d39 : DesubTree := (DG 0 0)
private theorem d39_ok : checkDesubTree certSigmaS1Tbl h33_st ((A0.setP 0 1).setS 1 4) d39 = true := rfl
private def d37_l4 : List DesubTree := d39 :: d37_l5
private theorem d37_l4_ok : checkDesubChildren certSigmaS1Tbl h33_st (A0.setP 0 1) 1 T 4 d37_l4 = true := checkDesubChildren_cons_of d39_ok d37_l5_ok
private def d40 : DesubTree := (DG 0 0)
private theorem d40_ok : checkDesubTree certSigmaS1Tbl h33_st ((A0.setP 0 1).setS 1 3) d40 = true := rfl
private def d37_l3 : List DesubTree := d40 :: d37_l4
private theorem d37_l3_ok : checkDesubChildren certSigmaS1Tbl h33_st (A0.setP 0 1) 1 T 3 d37_l3 = true := checkDesubChildren_cons_of d40_ok d37_l4_ok
private def d41 : DesubTree := (DG 0 0)
private theorem d41_ok : checkDesubTree certSigmaS1Tbl h33_st ((A0.setP 0 1).setS 1 2) d41 = true := rfl
private def d37_l2 : List DesubTree := d41 :: d37_l3
private theorem d37_l2_ok : checkDesubChildren certSigmaS1Tbl h33_st (A0.setP 0 1) 1 T 2 d37_l2 = true := checkDesubChildren_cons_of d41_ok d37_l3_ok
private def d42 : DesubTree := (DG 0 0)
private theorem d42_ok : checkDesubTree certSigmaS1Tbl h33_st ((A0.setP 0 1).setS 1 1) d42 = true := rfl
private def d37_l1 : List DesubTree := d42 :: d37_l2
private theorem d37_l1_ok : checkDesubChildren certSigmaS1Tbl h33_st (A0.setP 0 1) 1 T 1 d37_l1 = true := checkDesubChildren_cons_of d42_ok d37_l2_ok
private def d43 : DesubTree := (DG 0 0)
private theorem d43_ok : checkDesubTree certSigmaS1Tbl h33_st ((A0.setP 0 1).setS 1 0) d43 = true := rfl
private def d37_l0 : List DesubTree := d43 :: d37_l1
private theorem d37_l0_ok : checkDesubChildren certSigmaS1Tbl h33_st (A0.setP 0 1) 1 T 0 d37_l0 = true := checkDesubChildren_cons_of d43_ok d37_l1_ok
private def d37 : DesubTree := BS 1 d37_l0
private theorem d37_ok : checkDesubTree certSigmaS1Tbl h33_st (A0.setP 0 1) d37 = true := checkDesubTree_branchS_of rfl d37_l0_ok
private def d34_l1 : List DesubTree := d37 :: d34_l2
private theorem d34_l1_ok : checkDesubChildren certSigmaS1Tbl h33_st A0 0 F 1 d34_l1 = true := checkDesubChildren_cons_of d37_ok d34_l2_ok
private def d44 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d44_ok : checkDesubTree certSigmaS1Tbl h33_st (A0.setP 0 0) d44 = true := rfl
private def d34_l0 : List DesubTree := d44 :: d34_l1
private theorem d34_l0_ok : checkDesubChildren certSigmaS1Tbl h33_st A0 0 F 0 d34_l0 = true := checkDesubChildren_cons_of d44_ok d34_l1_ok
private def d34 : DesubTree := BP 0 d34_l0
private theorem d34_ok : checkDesubTree certSigmaS1Tbl h33_st A0 d34 = true := checkDesubTree_branchP_of rfl d34_l0_ok
private def h33 : HereWit := HD d34
private theorem h33_ok : checkHereWit certSigmaS1Tbl st_1735 2 [T,F] h33 = true := checkHereWit_deadDesub_of (st' := h33_st) rfl d34_ok
private def h46 : HereWit := (DF 1)
private theorem h46_ok : checkHereWit certSigmaS1Tbl st_1735 2 [T,F,F] h46 = true := rfl
private def t47 : ShortTree := PF
private theorem t47_ok : checkShortTree certSigmaS1Tbl st_1735 2 T [T,F,F,F] t47 = true := rfl
private def h49_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,F,T,F]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F]] [] [F]),(SF [1,3,1] [[F],[T]] [] [F]),(SF [3,0,3] [[T],[F]] [] [T]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,3] [[T,T,F,F,T,F]] [] [T])] 3)
private def d50_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d50_tl_ok : checkDesubChildren certSigmaS1Tbl h49_st A0 0 F 4 d50_tl = true := rfl
private def d51 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 1 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 3)]),(DG 0 0)])
private theorem d51_ok : checkDesubTree certSigmaS1Tbl h49_st (A0.setP 0 3) d51 = true := rfl
private def d50_l3 : List DesubTree := d51 :: d50_tl
private theorem d50_l3_ok : checkDesubChildren certSigmaS1Tbl h49_st A0 0 F 3 d50_l3 = true := checkDesubChildren_cons_of d51_ok d50_tl_ok
private def d52 : DesubTree := (DR 0)
private theorem d52_ok : checkDesubTree certSigmaS1Tbl h49_st (A0.setP 0 2) d52 = true := rfl
private def d50_l2 : List DesubTree := d52 :: d50_l3
private theorem d50_l2_ok : checkDesubChildren certSigmaS1Tbl h49_st A0 0 F 2 d50_l2 = true := checkDesubChildren_cons_of d52_ok d50_l3_ok
private def d53 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)])])
private theorem d53_ok : checkDesubTree certSigmaS1Tbl h49_st (A0.setP 0 1) d53 = true := rfl
private def d50_l1 : List DesubTree := d53 :: d50_l2
private theorem d50_l1_ok : checkDesubChildren certSigmaS1Tbl h49_st A0 0 F 1 d50_l1 = true := checkDesubChildren_cons_of d53_ok d50_l2_ok
private def d54 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d54_ok : checkDesubTree certSigmaS1Tbl h49_st (A0.setP 0 0) d54 = true := rfl
private def d50_l0 : List DesubTree := d54 :: d50_l1
private theorem d50_l0_ok : checkDesubChildren certSigmaS1Tbl h49_st A0 0 F 0 d50_l0 = true := checkDesubChildren_cons_of d54_ok d50_l1_ok
private def d50 : DesubTree := BP 0 d50_l0
private theorem d50_ok : checkDesubTree certSigmaS1Tbl h49_st A0 d50 = true := checkDesubTree_branchP_of rfl d50_l0_ok
private def h49 : HereWit := HD d50
private theorem h49_ok : checkHereWit certSigmaS1Tbl st_1735 2 [T,F,F,T] h49 = true := checkHereWit_deadDesub_of (st' := h49_st) rfl d50_ok
private def h56 : HereWit := (DF 1)
private theorem h56_ok : checkHereWit certSigmaS1Tbl st_1735 2 [T,F,F,T,F] h56 = true := rfl
private def t57 : ShortTree := (PL 1 1)
private theorem t57_ok : checkShortTree certSigmaS1Tbl st_1735 2 T [T,F,F,T,F,F] t57 = true := rfl
private def h59 : HereWit := (DF 1)
private theorem h59_ok : checkHereWit certSigmaS1Tbl st_1735 2 [T,F,F,T,F,T] h59 = true := rfl
private def t60 : ShortTree := PF
private theorem t60_ok : checkShortTree certSigmaS1Tbl st_1735 2 T [T,F,F,T,F,T,F] t60 = true := rfl
private def h62_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F]] [] [F]),(SF [1,3,1] [[F],[T]] [] [F]),(SF [3,0,3] [[T],[F]] [] [T]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,3] [[T,T,F,F,T,F,T,T,F]] [] [T])] 3)
private def d63_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d63_tl_ok : checkDesubChildren certSigmaS1Tbl h62_st A0 0 F 4 d63_tl = true := rfl
private def d64 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0)])
private theorem d64_ok : checkDesubTree certSigmaS1Tbl h62_st (A0.setP 0 3) d64 = true := rfl
private def d63_l3 : List DesubTree := d64 :: d63_tl
private theorem d63_l3_ok : checkDesubChildren certSigmaS1Tbl h62_st A0 0 F 3 d63_l3 = true := checkDesubChildren_cons_of d64_ok d63_tl_ok
private def d65 : DesubTree := (DR 0)
private theorem d65_ok : checkDesubTree certSigmaS1Tbl h62_st (A0.setP 0 2) d65 = true := rfl
private def d63_l2 : List DesubTree := d65 :: d63_l3
private theorem d63_l2_ok : checkDesubChildren certSigmaS1Tbl h62_st A0 0 F 2 d63_l2 = true := checkDesubChildren_cons_of d65_ok d63_l3_ok
private def d66 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)])])
private theorem d66_ok : checkDesubTree certSigmaS1Tbl h62_st (A0.setP 0 1) d66 = true := rfl
private def d63_l1 : List DesubTree := d66 :: d63_l2
private theorem d63_l1_ok : checkDesubChildren certSigmaS1Tbl h62_st A0 0 F 1 d63_l1 = true := checkDesubChildren_cons_of d66_ok d63_l2_ok
private def d67_tl : List DesubTree := [(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 1 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 3)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d67_tl_ok : checkDesubChildren certSigmaS1Tbl h62_st (A0.setP 0 0) 1 T 4 d67_tl = true := rfl
private def d68 : DesubTree := (BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 1 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 3)])
private theorem d68_ok : checkDesubTree certSigmaS1Tbl h62_st ((A0.setP 0 0).setS 1 3) d68 = true := rfl
private def d67_l3 : List DesubTree := d68 :: d67_tl
private theorem d67_l3_ok : checkDesubChildren certSigmaS1Tbl h62_st (A0.setP 0 0) 1 T 3 d67_l3 = true := checkDesubChildren_cons_of d68_ok d67_tl_ok
private def d69 : DesubTree := (DG 0 0)
private theorem d69_ok : checkDesubTree certSigmaS1Tbl h62_st ((A0.setP 0 0).setS 1 2) d69 = true := rfl
private def d67_l2 : List DesubTree := d69 :: d67_l3
private theorem d67_l2_ok : checkDesubChildren certSigmaS1Tbl h62_st (A0.setP 0 0) 1 T 2 d67_l2 = true := checkDesubChildren_cons_of d69_ok d67_l3_ok
private def d70 : DesubTree := (DG 0 0)
private theorem d70_ok : checkDesubTree certSigmaS1Tbl h62_st ((A0.setP 0 0).setS 1 1) d70 = true := rfl
private def d67_l1 : List DesubTree := d70 :: d67_l2
private theorem d67_l1_ok : checkDesubChildren certSigmaS1Tbl h62_st (A0.setP 0 0) 1 T 1 d67_l1 = true := checkDesubChildren_cons_of d70_ok d67_l2_ok
private def d71 : DesubTree := (DG 0 0)
private theorem d71_ok : checkDesubTree certSigmaS1Tbl h62_st ((A0.setP 0 0).setS 1 0) d71 = true := rfl
private def d67_l0 : List DesubTree := d71 :: d67_l1
private theorem d67_l0_ok : checkDesubChildren certSigmaS1Tbl h62_st (A0.setP 0 0) 1 T 0 d67_l0 = true := checkDesubChildren_cons_of d71_ok d67_l1_ok
private def d67 : DesubTree := BS 1 d67_l0
private theorem d67_ok : checkDesubTree certSigmaS1Tbl h62_st (A0.setP 0 0) d67 = true := checkDesubTree_branchS_of rfl d67_l0_ok
private def d63_l0 : List DesubTree := d67 :: d63_l1
private theorem d63_l0_ok : checkDesubChildren certSigmaS1Tbl h62_st A0 0 F 0 d63_l0 = true := checkDesubChildren_cons_of d67_ok d63_l1_ok
private def d63 : DesubTree := BP 0 d63_l0
private theorem d63_ok : checkDesubTree certSigmaS1Tbl h62_st A0 d63 = true := checkDesubTree_branchP_of rfl d63_l0_ok
private def h62 : HereWit := HD d63
private theorem h62_ok : checkHereWit certSigmaS1Tbl st_1735 2 [T,F,F,T,F,T,T] h62 = true := checkHereWit_deadDesub_of (st' := h62_st) rfl d63_ok
private def h73_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [1,3,1] [[F],[T]] [] [F]),(SF [3,0,3] [[T],[F]] [] [T]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,3] [[T,T,F,F,T,F,T,T,F,F]] [] [T])] 3)
private def d74_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d74_tl_ok : checkDesubChildren certSigmaS1Tbl h73_st A0 0 F 4 d74_tl = true := rfl
private def d75 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0)])
private theorem d75_ok : checkDesubTree certSigmaS1Tbl h73_st (A0.setP 0 3) d75 = true := rfl
private def d74_l3 : List DesubTree := d75 :: d74_tl
private theorem d74_l3_ok : checkDesubChildren certSigmaS1Tbl h73_st A0 0 F 3 d74_l3 = true := checkDesubChildren_cons_of d75_ok d74_tl_ok
private def d76 : DesubTree := (DR 0)
private theorem d76_ok : checkDesubTree certSigmaS1Tbl h73_st (A0.setP 0 2) d76 = true := rfl
private def d74_l2 : List DesubTree := d76 :: d74_l3
private theorem d74_l2_ok : checkDesubChildren certSigmaS1Tbl h73_st A0 0 F 2 d74_l2 = true := checkDesubChildren_cons_of d76_ok d74_l3_ok
private def d77_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 1 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 3)]),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 1 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 3)])]
private theorem d77_tl_ok : checkDesubChildren certSigmaS1Tbl h73_st (A0.setP 0 1) 1 T 6 d77_tl = true := rfl
private def d78 : DesubTree := (DG 0 0)
private theorem d78_ok : checkDesubTree certSigmaS1Tbl h73_st ((A0.setP 0 1).setS 1 5) d78 = true := rfl
private def d77_l5 : List DesubTree := d78 :: d77_tl
private theorem d77_l5_ok : checkDesubChildren certSigmaS1Tbl h73_st (A0.setP 0 1) 1 T 5 d77_l5 = true := checkDesubChildren_cons_of d78_ok d77_tl_ok
private def d79 : DesubTree := (DG 0 0)
private theorem d79_ok : checkDesubTree certSigmaS1Tbl h73_st ((A0.setP 0 1).setS 1 4) d79 = true := rfl
private def d77_l4 : List DesubTree := d79 :: d77_l5
private theorem d77_l4_ok : checkDesubChildren certSigmaS1Tbl h73_st (A0.setP 0 1) 1 T 4 d77_l4 = true := checkDesubChildren_cons_of d79_ok d77_l5_ok
private def d80 : DesubTree := (DG 0 0)
private theorem d80_ok : checkDesubTree certSigmaS1Tbl h73_st ((A0.setP 0 1).setS 1 3) d80 = true := rfl
private def d77_l3 : List DesubTree := d80 :: d77_l4
private theorem d77_l3_ok : checkDesubChildren certSigmaS1Tbl h73_st (A0.setP 0 1) 1 T 3 d77_l3 = true := checkDesubChildren_cons_of d80_ok d77_l4_ok
private def d81 : DesubTree := (DG 0 0)
private theorem d81_ok : checkDesubTree certSigmaS1Tbl h73_st ((A0.setP 0 1).setS 1 2) d81 = true := rfl
private def d77_l2 : List DesubTree := d81 :: d77_l3
private theorem d77_l2_ok : checkDesubChildren certSigmaS1Tbl h73_st (A0.setP 0 1) 1 T 2 d77_l2 = true := checkDesubChildren_cons_of d81_ok d77_l3_ok
private def d82 : DesubTree := (DG 0 0)
private theorem d82_ok : checkDesubTree certSigmaS1Tbl h73_st ((A0.setP 0 1).setS 1 1) d82 = true := rfl
private def d77_l1 : List DesubTree := d82 :: d77_l2
private theorem d77_l1_ok : checkDesubChildren certSigmaS1Tbl h73_st (A0.setP 0 1) 1 T 1 d77_l1 = true := checkDesubChildren_cons_of d82_ok d77_l2_ok
private def d83 : DesubTree := (DG 0 0)
private theorem d83_ok : checkDesubTree certSigmaS1Tbl h73_st ((A0.setP 0 1).setS 1 0) d83 = true := rfl
private def d77_l0 : List DesubTree := d83 :: d77_l1
private theorem d77_l0_ok : checkDesubChildren certSigmaS1Tbl h73_st (A0.setP 0 1) 1 T 0 d77_l0 = true := checkDesubChildren_cons_of d83_ok d77_l1_ok
private def d77 : DesubTree := BS 1 d77_l0
private theorem d77_ok : checkDesubTree certSigmaS1Tbl h73_st (A0.setP 0 1) d77 = true := checkDesubTree_branchS_of rfl d77_l0_ok
private def d74_l1 : List DesubTree := d77 :: d74_l2
private theorem d74_l1_ok : checkDesubChildren certSigmaS1Tbl h73_st A0 0 F 1 d74_l1 = true := checkDesubChildren_cons_of d77_ok d74_l2_ok
private def d84 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d84_ok : checkDesubTree certSigmaS1Tbl h73_st (A0.setP 0 0) d84 = true := rfl
private def d74_l0 : List DesubTree := d84 :: d74_l1
private theorem d74_l0_ok : checkDesubChildren certSigmaS1Tbl h73_st A0 0 F 0 d74_l0 = true := checkDesubChildren_cons_of d84_ok d74_l1_ok
private def d74 : DesubTree := BP 0 d74_l0
private theorem d74_ok : checkDesubTree certSigmaS1Tbl h73_st A0 d74 = true := checkDesubTree_branchP_of rfl d74_l0_ok
private def h73 : HereWit := HD d74
private theorem h73_ok : checkHereWit certSigmaS1Tbl st_1735 2 [T,F,F,T,F,T,T,F] h73 = true := checkHereWit_deadDesub_of (st' := h73_st) rfl d74_ok
private def h86 : HereWit := (DF 1)
private theorem h86_ok : checkHereWit certSigmaS1Tbl st_1735 2 [T,F,F,T,F,T,T,F,F] h86 = true := rfl
private def t87 : ShortTree := PF
private theorem t87_ok : checkShortTree certSigmaS1Tbl st_1735 2 T [T,F,F,T,F,T,T,F,F,F] t87 = true := rfl
private def h89 : HereWit := (DF 8)
private theorem h89_ok : checkHereWit certSigmaS1Tbl st_1735 2 [T,F,F,T,F,T,T,F,F,T] h89 = true := rfl
private def t90 : ShortTree := (PL 8 1)
private theorem t90_ok : checkShortTree certSigmaS1Tbl st_1735 2 T [T,F,F,T,F,T,T,F,F,T,F] t90 = true := rfl
private def h92_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,T,F]] [] [F]),(SF [1,3,1] [[F],[T]] [] [F]),(SF [3,0,3] [[T],[F]] [] [T]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,3] [[T,T,F,F,T,F,T,T,F,F,T,T,F]] [] [T])] 3)
private def d93_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d93_tl_ok : checkDesubChildren certSigmaS1Tbl h92_st A0 0 F 7 d93_tl = true := rfl
private def d94 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 1 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 3)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d94_ok : checkDesubTree certSigmaS1Tbl h92_st (A0.setP 0 6) d94 = true := rfl
private def d93_l6 : List DesubTree := d94 :: d93_tl
private theorem d93_l6_ok : checkDesubChildren certSigmaS1Tbl h92_st A0 0 F 6 d93_l6 = true := checkDesubChildren_cons_of d94_ok d93_tl_ok
private def d95 : DesubTree := (DR 0)
private theorem d95_ok : checkDesubTree certSigmaS1Tbl h92_st (A0.setP 0 5) d95 = true := rfl
private def d93_l5 : List DesubTree := d95 :: d93_l6
private theorem d93_l5_ok : checkDesubChildren certSigmaS1Tbl h92_st A0 0 F 5 d93_l5 = true := checkDesubChildren_cons_of d95_ok d93_l6_ok
private def d96 : DesubTree := (DR 0)
private theorem d96_ok : checkDesubTree certSigmaS1Tbl h92_st (A0.setP 0 4) d96 = true := rfl
private def d93_l4 : List DesubTree := d96 :: d93_l5
private theorem d93_l4_ok : checkDesubChildren certSigmaS1Tbl h92_st A0 0 F 4 d93_l4 = true := checkDesubChildren_cons_of d96_ok d93_l5_ok
private def d97 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0)])
private theorem d97_ok : checkDesubTree certSigmaS1Tbl h92_st (A0.setP 0 3) d97 = true := rfl
private def d93_l3 : List DesubTree := d97 :: d93_l4
private theorem d93_l3_ok : checkDesubChildren certSigmaS1Tbl h92_st A0 0 F 3 d93_l3 = true := checkDesubChildren_cons_of d97_ok d93_l4_ok
private def d98 : DesubTree := (DR 0)
private theorem d98_ok : checkDesubTree certSigmaS1Tbl h92_st (A0.setP 0 2) d98 = true := rfl
private def d93_l2 : List DesubTree := d98 :: d93_l3
private theorem d93_l2_ok : checkDesubChildren certSigmaS1Tbl h92_st A0 0 F 2 d93_l2 = true := checkDesubChildren_cons_of d98_ok d93_l3_ok
private def d99 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)])])
private theorem d99_ok : checkDesubTree certSigmaS1Tbl h92_st (A0.setP 0 1) d99 = true := rfl
private def d93_l1 : List DesubTree := d99 :: d93_l2
private theorem d93_l1_ok : checkDesubChildren certSigmaS1Tbl h92_st A0 0 F 1 d93_l1 = true := checkDesubChildren_cons_of d99_ok d93_l2_ok
private def d100 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d100_ok : checkDesubTree certSigmaS1Tbl h92_st (A0.setP 0 0) d100 = true := rfl
private def d93_l0 : List DesubTree := d100 :: d93_l1
private theorem d93_l0_ok : checkDesubChildren certSigmaS1Tbl h92_st A0 0 F 0 d93_l0 = true := checkDesubChildren_cons_of d100_ok d93_l1_ok
private def d93 : DesubTree := BP 0 d93_l0
private theorem d93_ok : checkDesubTree certSigmaS1Tbl h92_st A0 d93 = true := checkDesubTree_branchP_of rfl d93_l0_ok
private def h92 : HereWit := HD d93
private theorem h92_ok : checkHereWit certSigmaS1Tbl st_1735 2 [T,F,F,T,F,T,T,F,F,T,T] h92 = true := checkHereWit_deadDesub_of (st' := h92_st) rfl d93_ok
private def t101 : ShortTree := (SL (HS (SW 2073 0 1 3 0 [1,0,2,3,4,5,6,7,8])))
private theorem t101_ok : checkShortTree certSigmaS1Tbl st_1735 2 T [T,F,F,T,F,T,T,F,F,T,T,F] t101 = true := rfl
private def t102 : ShortTree := PF
private theorem t102_ok : checkShortTree certSigmaS1Tbl st_1735 2 T [T,F,F,T,F,T,T,F,F,T,T,T] t102 = true := rfl
private def t91 : ShortTree := SN (some h92) t101 t102
private theorem t91_ok : checkShortTree certSigmaS1Tbl st_1735 2 T [T,F,F,T,F,T,T,F,F,T,T] t91 = true := checkShortTree_node_of h92_ok t101_ok t102_ok
private def t88 : ShortTree := SN (some h89) t90 t91
private theorem t88_ok : checkShortTree certSigmaS1Tbl st_1735 2 T [T,F,F,T,F,T,T,F,F,T] t88 = true := checkShortTree_node_of h89_ok t90_ok t91_ok
private def t85 : ShortTree := SN (some h86) t87 t88
private theorem t85_ok : checkShortTree certSigmaS1Tbl st_1735 2 T [T,F,F,T,F,T,T,F,F] t85 = true := checkShortTree_node_of h86_ok t87_ok t88_ok
private def t103 : ShortTree := PF
private theorem t103_ok : checkShortTree certSigmaS1Tbl st_1735 2 T [T,F,F,T,F,T,T,F,T] t103 = true := rfl
private def t72 : ShortTree := SN (some h73) t85 t103
private theorem t72_ok : checkShortTree certSigmaS1Tbl st_1735 2 T [T,F,F,T,F,T,T,F] t72 = true := checkShortTree_node_of h73_ok t85_ok t103_ok
private def t104 : ShortTree := PF
private theorem t104_ok : checkShortTree certSigmaS1Tbl st_1735 2 T [T,F,F,T,F,T,T,T] t104 = true := rfl
private def t61 : ShortTree := SN (some h62) t72 t104
private theorem t61_ok : checkShortTree certSigmaS1Tbl st_1735 2 T [T,F,F,T,F,T,T] t61 = true := checkShortTree_node_of h62_ok t72_ok t104_ok
private def t58 : ShortTree := SN (some h59) t60 t61
private theorem t58_ok : checkShortTree certSigmaS1Tbl st_1735 2 T [T,F,F,T,F,T] t58 = true := checkShortTree_node_of h59_ok t60_ok t61_ok
private def t55 : ShortTree := SN (some h56) t57 t58
private theorem t55_ok : checkShortTree certSigmaS1Tbl st_1735 2 T [T,F,F,T,F] t55 = true := checkShortTree_node_of h56_ok t57_ok t58_ok
private def h106_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F]] [] [F]),(SF [1,3,1] [[F],[T]] [] [F]),(SF [3,0,3] [[T],[F]] [] [T]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,3] [[T,T,F,F,T,T,F]] [] [T])] 3)
private def d107_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d107_tl_ok : checkDesubChildren certSigmaS1Tbl h106_st A0 0 F 7 d107_tl = true := rfl
private def d108 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 1 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 3)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d108_ok : checkDesubTree certSigmaS1Tbl h106_st (A0.setP 0 6) d108 = true := rfl
private def d107_l6 : List DesubTree := d108 :: d107_tl
private theorem d107_l6_ok : checkDesubChildren certSigmaS1Tbl h106_st A0 0 F 6 d107_l6 = true := checkDesubChildren_cons_of d108_ok d107_tl_ok
private def d109 : DesubTree := (DR 0)
private theorem d109_ok : checkDesubTree certSigmaS1Tbl h106_st (A0.setP 0 5) d109 = true := rfl
private def d107_l5 : List DesubTree := d109 :: d107_l6
private theorem d107_l5_ok : checkDesubChildren certSigmaS1Tbl h106_st A0 0 F 5 d107_l5 = true := checkDesubChildren_cons_of d109_ok d107_l6_ok
private def d110 : DesubTree := (DR 0)
private theorem d110_ok : checkDesubTree certSigmaS1Tbl h106_st (A0.setP 0 4) d110 = true := rfl
private def d107_l4 : List DesubTree := d110 :: d107_l5
private theorem d107_l4_ok : checkDesubChildren certSigmaS1Tbl h106_st A0 0 F 4 d107_l4 = true := checkDesubChildren_cons_of d110_ok d107_l5_ok
private def d111 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0)])
private theorem d111_ok : checkDesubTree certSigmaS1Tbl h106_st (A0.setP 0 3) d111 = true := rfl
private def d107_l3 : List DesubTree := d111 :: d107_l4
private theorem d107_l3_ok : checkDesubChildren certSigmaS1Tbl h106_st A0 0 F 3 d107_l3 = true := checkDesubChildren_cons_of d111_ok d107_l4_ok
private def d112 : DesubTree := (DR 0)
private theorem d112_ok : checkDesubTree certSigmaS1Tbl h106_st (A0.setP 0 2) d112 = true := rfl
private def d107_l2 : List DesubTree := d112 :: d107_l3
private theorem d107_l2_ok : checkDesubChildren certSigmaS1Tbl h106_st A0 0 F 2 d107_l2 = true := checkDesubChildren_cons_of d112_ok d107_l3_ok
private def d113 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)])])
private theorem d113_ok : checkDesubTree certSigmaS1Tbl h106_st (A0.setP 0 1) d113 = true := rfl
private def d107_l1 : List DesubTree := d113 :: d107_l2
private theorem d107_l1_ok : checkDesubChildren certSigmaS1Tbl h106_st A0 0 F 1 d107_l1 = true := checkDesubChildren_cons_of d113_ok d107_l2_ok
private def d114 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d114_ok : checkDesubTree certSigmaS1Tbl h106_st (A0.setP 0 0) d114 = true := rfl
private def d107_l0 : List DesubTree := d114 :: d107_l1
private theorem d107_l0_ok : checkDesubChildren certSigmaS1Tbl h106_st A0 0 F 0 d107_l0 = true := checkDesubChildren_cons_of d114_ok d107_l1_ok
private def d107 : DesubTree := BP 0 d107_l0
private theorem d107_ok : checkDesubTree certSigmaS1Tbl h106_st A0 d107 = true := checkDesubTree_branchP_of rfl d107_l0_ok
private def h106 : HereWit := HD d107
private theorem h106_ok : checkHereWit certSigmaS1Tbl st_1735 2 [T,F,F,T,T] h106 = true := checkHereWit_deadDesub_of (st' := h106_st) rfl d107_ok
private def h116 : HereWit := (HS (SW 2074 0 1 3 0 [1,0,2,3,4,5,6,7,8]))
private theorem h116_ok : checkHereWit certSigmaS1Tbl st_1735 2 [T,F,F,T,T,F] h116 = true := rfl
private def h118 : HereWit := (DF 1)
private theorem h118_ok : checkHereWit certSigmaS1Tbl st_1735 2 [T,F,F,T,T,F,F] h118 = true := rfl
private def t119 : ShortTree := PF
private theorem t119_ok : checkShortTree certSigmaS1Tbl st_1735 2 T [T,F,F,T,T,F,F,F] t119 = true := rfl
private def h121_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [1,3,1] [[F],[T]] [] [F]),(SF [3,0,3] [[T],[F]] [] [T]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,3] [[T,T,F,F,T,T,F,F,T,F]] [] [T])] 3)
private def d122_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d122_tl_ok : checkDesubChildren certSigmaS1Tbl h121_st A0 0 F 4 d122_tl = true := rfl
private def d123 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0)])
private theorem d123_ok : checkDesubTree certSigmaS1Tbl h121_st (A0.setP 0 3) d123 = true := rfl
private def d122_l3 : List DesubTree := d123 :: d122_tl
private theorem d122_l3_ok : checkDesubChildren certSigmaS1Tbl h121_st A0 0 F 3 d122_l3 = true := checkDesubChildren_cons_of d123_ok d122_tl_ok
private def d124 : DesubTree := (DR 0)
private theorem d124_ok : checkDesubTree certSigmaS1Tbl h121_st (A0.setP 0 2) d124 = true := rfl
private def d122_l2 : List DesubTree := d124 :: d122_l3
private theorem d122_l2_ok : checkDesubChildren certSigmaS1Tbl h121_st A0 0 F 2 d122_l2 = true := checkDesubChildren_cons_of d124_ok d122_l3_ok
private def d125 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)])])
private theorem d125_ok : checkDesubTree certSigmaS1Tbl h121_st (A0.setP 0 1) d125 = true := rfl
private def d122_l1 : List DesubTree := d125 :: d122_l2
private theorem d122_l1_ok : checkDesubChildren certSigmaS1Tbl h121_st A0 0 F 1 d122_l1 = true := checkDesubChildren_cons_of d125_ok d122_l2_ok
private def d126 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 1 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 3)]),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d126_ok : checkDesubTree certSigmaS1Tbl h121_st (A0.setP 0 0) d126 = true := rfl
private def d122_l0 : List DesubTree := d126 :: d122_l1
private theorem d122_l0_ok : checkDesubChildren certSigmaS1Tbl h121_st A0 0 F 0 d122_l0 = true := checkDesubChildren_cons_of d126_ok d122_l1_ok
private def d122 : DesubTree := BP 0 d122_l0
private theorem d122_ok : checkDesubTree certSigmaS1Tbl h121_st A0 d122 = true := checkDesubTree_branchP_of rfl d122_l0_ok
private def h121 : HereWit := HD d122
private theorem h121_ok : checkHereWit certSigmaS1Tbl st_1735 2 [T,F,F,T,T,F,F,T] h121 = true := checkHereWit_deadDesub_of (st' := h121_st) rfl d122_ok
private def h128_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [1,3,1] [[F],[T]] [] [F]),(SF [3,0,3] [[T],[F]] [] [T]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,3] [[T,T,F,F,T,T,F,F,T,F,F]] [] [T])] 3)
private def d129_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d129_tl_ok : checkDesubChildren certSigmaS1Tbl h128_st A0 0 F 4 d129_tl = true := rfl
private def d130 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0)])
private theorem d130_ok : checkDesubTree certSigmaS1Tbl h128_st (A0.setP 0 3) d130 = true := rfl
private def d129_l3 : List DesubTree := d130 :: d129_tl
private theorem d129_l3_ok : checkDesubChildren certSigmaS1Tbl h128_st A0 0 F 3 d129_l3 = true := checkDesubChildren_cons_of d130_ok d129_tl_ok
private def d131 : DesubTree := (DR 0)
private theorem d131_ok : checkDesubTree certSigmaS1Tbl h128_st (A0.setP 0 2) d131 = true := rfl
private def d129_l2 : List DesubTree := d131 :: d129_l3
private theorem d129_l2_ok : checkDesubChildren certSigmaS1Tbl h128_st A0 0 F 2 d129_l2 = true := checkDesubChildren_cons_of d131_ok d129_l3_ok
private def d132 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 1 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 3)]),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)])])
private theorem d132_ok : checkDesubTree certSigmaS1Tbl h128_st (A0.setP 0 1) d132 = true := rfl
private def d129_l1 : List DesubTree := d132 :: d129_l2
private theorem d129_l1_ok : checkDesubChildren certSigmaS1Tbl h128_st A0 0 F 1 d129_l1 = true := checkDesubChildren_cons_of d132_ok d129_l2_ok
private def d133 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d133_ok : checkDesubTree certSigmaS1Tbl h128_st (A0.setP 0 0) d133 = true := rfl
private def d129_l0 : List DesubTree := d133 :: d129_l1
private theorem d129_l0_ok : checkDesubChildren certSigmaS1Tbl h128_st A0 0 F 0 d129_l0 = true := checkDesubChildren_cons_of d133_ok d129_l1_ok
private def d129 : DesubTree := BP 0 d129_l0
private theorem d129_ok : checkDesubTree certSigmaS1Tbl h128_st A0 d129 = true := checkDesubTree_branchP_of rfl d129_l0_ok
private def h128 : HereWit := HD d129
private theorem h128_ok : checkHereWit certSigmaS1Tbl st_1735 2 [T,F,F,T,T,F,F,T,F] h128 = true := checkHereWit_deadDesub_of (st' := h128_st) rfl d129_ok
private def h135 : HereWit := (DF 1)
private theorem h135_ok : checkHereWit certSigmaS1Tbl st_1735 2 [T,F,F,T,T,F,F,T,F,F] h135 = true := rfl
private def t136 : ShortTree := PF
private theorem t136_ok : checkShortTree certSigmaS1Tbl st_1735 2 T [T,F,F,T,T,F,F,T,F,F,F] t136 = true := rfl
private def h138_st : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [1,3,1] [[F],[T]] [] [F]),(SF [3,0,3] [[T],[F]] [] [T]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,3] [[T,T,F,F,T,T,F,F,T,F,F,T,F]] [] [T])] 3)
private def d139_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0)]
private theorem d139_tl_ok : checkDesubChildren certSigmaS1Tbl h138_st A0 0 F 4 d139_tl = true := rfl
private def d140 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 1 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DR 3)]),(DG 0 0)])
private theorem d140_ok : checkDesubTree certSigmaS1Tbl h138_st (A0.setP 0 3) d140 = true := rfl
private def d139_l3 : List DesubTree := d140 :: d139_tl
private theorem d139_l3_ok : checkDesubChildren certSigmaS1Tbl h138_st A0 0 F 3 d139_l3 = true := checkDesubChildren_cons_of d140_ok d139_tl_ok
private def d141 : DesubTree := (DR 0)
private theorem d141_ok : checkDesubTree certSigmaS1Tbl h138_st (A0.setP 0 2) d141 = true := rfl
private def d139_l2 : List DesubTree := d141 :: d139_l3
private theorem d139_l2_ok : checkDesubChildren certSigmaS1Tbl h138_st A0 0 F 2 d139_l2 = true := checkDesubChildren_cons_of d141_ok d139_l3_ok
private def d142 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)])])
private theorem d142_ok : checkDesubTree certSigmaS1Tbl h138_st (A0.setP 0 1) d142 = true := rfl
private def d139_l1 : List DesubTree := d142 :: d139_l2
private theorem d139_l1_ok : checkDesubChildren certSigmaS1Tbl h138_st A0 0 F 1 d139_l1 = true := checkDesubChildren_cons_of d142_ok d139_l2_ok
private def d143 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d143_ok : checkDesubTree certSigmaS1Tbl h138_st (A0.setP 0 0) d143 = true := rfl
private def d139_l0 : List DesubTree := d143 :: d139_l1
private theorem d139_l0_ok : checkDesubChildren certSigmaS1Tbl h138_st A0 0 F 0 d139_l0 = true := checkDesubChildren_cons_of d143_ok d139_l1_ok
private def d139 : DesubTree := BP 0 d139_l0
private theorem d139_ok : checkDesubTree certSigmaS1Tbl h138_st A0 d139 = true := checkDesubTree_branchP_of rfl d139_l0_ok
private def h138 : HereWit := HD d139
private theorem h138_ok : checkHereWit certSigmaS1Tbl st_1735 2 [T,F,F,T,T,F,F,T,F,F,T] h138 = true := checkHereWit_deadDesub_of (st' := h138_st) rfl d139_ok
private def t144 : ShortTree := (SL (DF 1))
private theorem t144_ok : checkShortTree certSigmaS1Tbl st_1735 2 T [T,F,F,T,T,F,F,T,F,F,T,F] t144 = true := rfl
private def t145 : ShortTree := (PL 1 1)
private theorem t145_ok : checkShortTree certSigmaS1Tbl st_1735 2 T [T,F,F,T,T,F,F,T,F,F,T,T] t145 = true := rfl
private def t137 : ShortTree := SN (some h138) t144 t145
private theorem t137_ok : checkShortTree certSigmaS1Tbl st_1735 2 T [T,F,F,T,T,F,F,T,F,F,T] t137 = true := checkShortTree_node_of h138_ok t144_ok t145_ok
private def t134 : ShortTree := SN (some h135) t136 t137
private theorem t134_ok : checkShortTree certSigmaS1Tbl st_1735 2 T [T,F,F,T,T,F,F,T,F,F] t134 = true := checkShortTree_node_of h135_ok t136_ok t137_ok
private def t146 : ShortTree := PF
private theorem t146_ok : checkShortTree certSigmaS1Tbl st_1735 2 T [T,F,F,T,T,F,F,T,F,T] t146 = true := rfl
private def t127 : ShortTree := SN (some h128) t134 t146
private theorem t127_ok : checkShortTree certSigmaS1Tbl st_1735 2 T [T,F,F,T,T,F,F,T,F] t127 = true := checkShortTree_node_of h128_ok t134_ok t146_ok
private def t147 : ShortTree := PF
private theorem t147_ok : checkShortTree certSigmaS1Tbl st_1735 2 T [T,F,F,T,T,F,F,T,T] t147 = true := rfl
private def t120 : ShortTree := SN (some h121) t127 t147
private theorem t120_ok : checkShortTree certSigmaS1Tbl st_1735 2 T [T,F,F,T,T,F,F,T] t120 = true := checkShortTree_node_of h121_ok t127_ok t147_ok
private def t117 : ShortTree := SN (some h118) t119 t120
private theorem t117_ok : checkShortTree certSigmaS1Tbl st_1735 2 T [T,F,F,T,T,F,F] t117 = true := checkShortTree_node_of h118_ok t119_ok t120_ok
private def t148 : ShortTree := PF
private theorem t148_ok : checkShortTree certSigmaS1Tbl st_1735 2 T [T,F,F,T,T,F,T] t148 = true := rfl
private def t115 : ShortTree := SN (some h116) t117 t148
private theorem t115_ok : checkShortTree certSigmaS1Tbl st_1735 2 T [T,F,F,T,T,F] t115 = true := checkShortTree_node_of h116_ok t117_ok t148_ok
private def t149 : ShortTree := PF
private theorem t149_ok : checkShortTree certSigmaS1Tbl st_1735 2 T [T,F,F,T,T,T] t149 = true := rfl
private def t105 : ShortTree := SN (some h106) t115 t149
private theorem t105_ok : checkShortTree certSigmaS1Tbl st_1735 2 T [T,F,F,T,T] t105 = true := checkShortTree_node_of h106_ok t115_ok t149_ok
private def t48 : ShortTree := SN (some h49) t55 t105
private theorem t48_ok : checkShortTree certSigmaS1Tbl st_1735 2 T [T,F,F,T] t48 = true := checkShortTree_node_of h49_ok t55_ok t105_ok
private def t45 : ShortTree := SN (some h46) t47 t48
private theorem t45_ok : checkShortTree certSigmaS1Tbl st_1735 2 T [T,F,F] t45 = true := checkShortTree_node_of h46_ok t47_ok t48_ok
private def t150 : ShortTree := (PL 8 1)
private theorem t150_ok : checkShortTree certSigmaS1Tbl st_1735 2 T [T,F,T] t150 = true := rfl
private def t32 : ShortTree := SN (some h33) t45 t150
private theorem t32_ok : checkShortTree certSigmaS1Tbl st_1735 2 T [T,F] t32 = true := checkShortTree_node_of h33_ok t45_ok t150_ok
private def t151 : ShortTree := (PL 8 1)
private theorem t151_ok : checkShortTree certSigmaS1Tbl st_1735 2 T [T,T] t151 = true := rfl
private def t30 : ShortTree := SN (some h31) t32 t151
private theorem t30_ok : checkShortTree certSigmaS1Tbl st_1735 2 T [T] t30 = true := checkShortTree_node_of h31_ok t32_ok t151_ok
private def t0 : ShortTree := SN none t1 t30
private theorem t0_ok : checkShortTree certSigmaS1Tbl st_1735 2 T [] t0 = true := checkShortTree_node_of rfl t1_ok t30_ok
private theorem st_1735_ok : ∃ st mv, certSigmaS1Tbl.get 1735 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1735) (mv := MF 2 T (LS (SW 2071 0 1 2 3 [0,1,2,3,4,5,6,7,8])) t0) rfl (checkSigmaMove_freeze_of rfl rfl t0_ok)

private def st_1736 : SState := (SS [(SF [0] [] [F,T,T,F] [F,F,T,T,F]),(SF [0,0] [[F,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [F,T,T,F] [F,F,T,T,F]),(SF [2] [] [F,T,T,F] [T,F,T,T,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F,T,T,F]] [] [T])] 1)
private def t153 : ShortTree := (SN (some (DF 2)) (PL 2 1) (SN (some (DF 7)) (PL 7 1) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (HD (BP 0 [(BS 0 [(DL 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SN (some (DF 4)) (PL 7 1) (PL 2 1)) (PL 2 1))) PF) PF)))
private theorem t153_ok : checkShortTree certSigmaS1Tbl st_1736 1 T [F] t153 = true := rfl
private def t154 : ShortTree := (PL 4 0)
private theorem t154_ok : checkShortTree certSigmaS1Tbl st_1736 1 T [T] t154 = true := rfl
private def t152 : ShortTree := SN none t153 t154
private theorem t152_ok : checkShortTree certSigmaS1Tbl st_1736 1 T [] t152 = true := checkShortTree_node_of rfl t153_ok t154_ok
private theorem st_1736_ok : ∃ st mv, certSigmaS1Tbl.get 1736 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1736) (mv := MF 1 T (LD (BP 0 [(BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t152) rfl (checkSigmaMove_freeze_of rfl rfl t152_ok)

private def st_1737 : SState := (SS [(SF [0] [] [F,T,T,F,F] [T,F,T,T,F,F]),(SF [0,0] [[T,F,T,T,F,F]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1] [] [F,T,T,F,F] [F,F,T,T,F,F]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,T,F,F] [F,F,T,T,F,F])] 1)
private def t156 : ShortTree := (PL 4 0)
private theorem t156_ok : checkShortTree certSigmaS1Tbl st_1737 1 T [F] t156 = true := rfl
private def h158 : HereWit := (HS (SW 1741 2 0 0 0 [6,5,0,4,3,1,2]))
private theorem h158_ok : checkHereWit certSigmaS1Tbl st_1737 1 [T] h158 = true := rfl
private def h160 : HereWit := (DF 4)
private theorem h160_ok : checkHereWit certSigmaS1Tbl st_1737 1 [T,F] h160 = true := rfl
private def h162 : HereWit := (DF 2)
private theorem h162_ok : checkHereWit certSigmaS1Tbl st_1737 1 [T,F,F] h162 = true := rfl
private def t163 : ShortTree := PF
private theorem t163_ok : checkShortTree certSigmaS1Tbl st_1737 1 T [T,F,F,F] t163 = true := rfl
private def h165 : HereWit := (DF 4)
private theorem h165_ok : checkHereWit certSigmaS1Tbl st_1737 1 [T,F,F,T] h165 = true := rfl
private def t166 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (HS (SW 1745 2 0 0 0 [6,5,0,4,3,1,2]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)))
private theorem t166_ok : checkShortTree certSigmaS1Tbl st_1737 1 T [T,F,F,T,F] t166 = true := rfl
private def t167 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (PL 4 0))) PF) PF)) PF) PF)
private theorem t167_ok : checkShortTree certSigmaS1Tbl st_1737 1 T [T,F,F,T,T] t167 = true := rfl
private def t164 : ShortTree := SN (some h165) t166 t167
private theorem t164_ok : checkShortTree certSigmaS1Tbl st_1737 1 T [T,F,F,T] t164 = true := checkShortTree_node_of h165_ok t166_ok t167_ok
private def t161 : ShortTree := SN (some h162) t163 t164
private theorem t161_ok : checkShortTree certSigmaS1Tbl st_1737 1 T [T,F,F] t161 = true := checkShortTree_node_of h162_ok t163_ok t164_ok
private def t168 : ShortTree := (PL 2 1)
private theorem t168_ok : checkShortTree certSigmaS1Tbl st_1737 1 T [T,F,T] t168 = true := rfl
private def t159 : ShortTree := SN (some h160) t161 t168
private theorem t159_ok : checkShortTree certSigmaS1Tbl st_1737 1 T [T,F] t159 = true := checkShortTree_node_of h160_ok t161_ok t168_ok
private def t169 : ShortTree := (PL 2 1)
private theorem t169_ok : checkShortTree certSigmaS1Tbl st_1737 1 T [T,T] t169 = true := rfl
private def t157 : ShortTree := SN (some h158) t159 t169
private theorem t157_ok : checkShortTree certSigmaS1Tbl st_1737 1 T [T] t157 = true := checkShortTree_node_of h158_ok t159_ok t169_ok
private def t155 : ShortTree := SN none t156 t157
private theorem t155_ok : checkShortTree certSigmaS1Tbl st_1737 1 T [] t155 = true := checkShortTree_node_of rfl t156_ok t157_ok
private theorem st_1737_ok : ∃ st mv, certSigmaS1Tbl.get 1737 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1737) (mv := MF 1 T (LD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t155) rfl (checkSigmaMove_freeze_of rfl rfl t155_ok)

private def sl0 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 1 T (LS (SW 2075 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (PL 7 1) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 7 1) (PL 2 1)) (PL 2 1))) PF) PF))) (SN (some (DF 4)) (PL 4 0) (PL 7 1))))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS1Tbl 1738 sl0 = true := rfl

private def st_1740 : SState := (SS [(SF [0] [] [T,F] [F,T,F]),(SF [0,0] [[F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F] [F,T,F]),(SF [2] [] [T,F] [T,T,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F]] [] [T])] 1)
private def lst_1740 : SState := ⟨st_1740.frags, setBit4 st_1740.lmask 1⟩
private def d170_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0)]
private theorem d170_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1740 A0 0 F 2 d170_tl = true := rfl
private def d171 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])
private theorem d171_ok : checkDesubTree certSigmaS1Tbl lst_1740 (A0.setP 0 1) d171 = true := rfl
private def d170_l1 : List DesubTree := d171 :: d170_tl
private theorem d170_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1740 A0 0 F 1 d170_l1 = true := checkDesubChildren_cons_of d171_ok d170_tl_ok
private def d172 : DesubTree := (DR 0)
private theorem d172_ok : checkDesubTree certSigmaS1Tbl lst_1740 (A0.setP 0 0) d172 = true := rfl
private def d170_l0 : List DesubTree := d172 :: d170_l1
private theorem d170_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1740 A0 0 F 0 d170_l0 = true := checkDesubChildren_cons_of d172_ok d170_l1_ok
private def d170 : DesubTree := BP 0 d170_l0
private theorem d170_ok : checkDesubTree certSigmaS1Tbl lst_1740 A0 d170 = true := checkDesubTree_branchP_of rfl d170_l0_ok
private def h175 : HereWit := (DF 2)
private theorem h175_ok : checkHereWit certSigmaS1Tbl st_1740 1 [F] h175 = true := rfl
private def t176 : ShortTree := (PL 2 1)
private theorem t176_ok : checkShortTree certSigmaS1Tbl st_1740 1 T [F,F] t176 = true := rfl
private def h178 : HereWit := (DF 4)
private theorem h178_ok : checkHereWit certSigmaS1Tbl st_1740 1 [F,T] h178 = true := rfl
private def t179 : ShortTree := (PL 7 1)
private theorem t179_ok : checkShortTree certSigmaS1Tbl st_1740 1 T [F,T,F] t179 = true := rfl
private def h181 : HereWit := (DF 4)
private theorem h181_ok : checkHereWit certSigmaS1Tbl st_1740 1 [F,T,T] h181 = true := rfl
private def h183 : HereWit := (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0)]))
private theorem h183_ok : checkHereWit certSigmaS1Tbl st_1740 1 [F,T,T,F] h183 = true := rfl
private def t184 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 7)) (PL 7 1) (PL 2 1)) (PL 2 1)))
private theorem t184_ok : checkShortTree certSigmaS1Tbl st_1740 1 T [F,T,T,F,F] t184 = true := rfl
private def t185 : ShortTree := PF
private theorem t185_ok : checkShortTree certSigmaS1Tbl st_1740 1 T [F,T,T,F,T] t185 = true := rfl
private def t182 : ShortTree := SN (some h183) t184 t185
private theorem t182_ok : checkShortTree certSigmaS1Tbl st_1740 1 T [F,T,T,F] t182 = true := checkShortTree_node_of h183_ok t184_ok t185_ok
private def t186 : ShortTree := PF
private theorem t186_ok : checkShortTree certSigmaS1Tbl st_1740 1 T [F,T,T,T] t186 = true := rfl
private def t180 : ShortTree := SN (some h181) t182 t186
private theorem t180_ok : checkShortTree certSigmaS1Tbl st_1740 1 T [F,T,T] t180 = true := checkShortTree_node_of h181_ok t182_ok t186_ok
private def t177 : ShortTree := SN (some h178) t179 t180
private theorem t177_ok : checkShortTree certSigmaS1Tbl st_1740 1 T [F,T] t177 = true := checkShortTree_node_of h178_ok t179_ok t180_ok
private def t174 : ShortTree := SN (some h175) t176 t177
private theorem t174_ok : checkShortTree certSigmaS1Tbl st_1740 1 T [F] t174 = true := checkShortTree_node_of h175_ok t176_ok t177_ok
private def t187 : ShortTree := (SN (some (DF 4)) (PL 4 0) (PL 7 1))
private theorem t187_ok : checkShortTree certSigmaS1Tbl st_1740 1 T [T] t187 = true := rfl
private def t173 : ShortTree := SN none t174 t187
private theorem t173_ok : checkShortTree certSigmaS1Tbl st_1740 1 T [] t173 = true := checkShortTree_node_of rfl t174_ok t187_ok
private theorem st_1740_ok : ∃ st mv, certSigmaS1Tbl.get 1740 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1740) (mv := MF 1 T (LD d170) t173) rfl (checkSigmaMove_freeze_of rfl d170_ok t173_ok)

private def sl1 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS1Tbl 1741 sl1 = true := rfl

private def st_1742 : SState := (SS [(SF [0] [] [T,F,F] [F,T,F,F]),(SF [0,0] [[F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F] [F,T,F,F]),(SF [2] [] [T,F,F] [T,T,F,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F]] [] [T])] 1)
private def h190 : HereWit := (DF 2)
private theorem h190_ok : checkHereWit certSigmaS1Tbl st_1742 1 [F] h190 = true := rfl
private def t191 : ShortTree := (PR 2 2)
private theorem t191_ok : checkShortTree certSigmaS1Tbl st_1742 1 F [F,F] t191 = true := rfl
private def h193 : HereWit := (DF 4)
private theorem h193_ok : checkHereWit certSigmaS1Tbl st_1742 1 [T,F] h193 = true := rfl
private def t194 : ShortTree := (PR 4 0)
private theorem t194_ok : checkShortTree certSigmaS1Tbl st_1742 1 F [F,T,F] t194 = true := rfl
private def h196 : HereWit := (DF 7)
private theorem h196_ok : checkHereWit certSigmaS1Tbl st_1742 1 [T,T,F] h196 = true := rfl
private def h198 : HereWit := (DF 4)
private theorem h198_ok : checkHereWit certSigmaS1Tbl st_1742 1 [F,T,T,F] h198 = true := rfl
private def h200 : HereWit := (DF 2)
private theorem h200_ok : checkHereWit certSigmaS1Tbl st_1742 1 [F,F,T,T,F] h200 = true := rfl
private def t201 : ShortTree := PF
private theorem t201_ok : checkShortTree certSigmaS1Tbl st_1742 1 F [F,F,F,T,T,F] t201 = true := rfl
private def h203 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 2 0),(DL 0),(DG 2 0)]),(DR 0)]))
private theorem h203_ok : checkHereWit certSigmaS1Tbl st_1742 1 [T,F,F,T,T,F] h203 = true := rfl
private def t204 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 7)) (SN (some (DF 4)) (SL (DF 2)) PF) PF))) PF)
private theorem t204_ok : checkShortTree certSigmaS1Tbl st_1742 1 F [F,T,F,F,T,T,F] t204 = true := rfl
private def t205 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 7)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (HD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 2 0),(DL 0),(DG 2 0)]),(DR 0)])))) PF) PF)) PF)
private theorem t205_ok : checkShortTree certSigmaS1Tbl st_1742 1 F [T,T,F,F,T,T,F] t205 = true := rfl
private def t202 : ShortTree := SN (some h203) t204 t205
private theorem t202_ok : checkShortTree certSigmaS1Tbl st_1742 1 F [T,F,F,T,T,F] t202 = true := checkShortTree_node_of h203_ok t204_ok t205_ok
private def t199 : ShortTree := SN (some h200) t201 t202
private theorem t199_ok : checkShortTree certSigmaS1Tbl st_1742 1 F [F,F,T,T,F] t199 = true := checkShortTree_node_of h200_ok t201_ok t202_ok
private def t206 : ShortTree := (PR 4 0)
private theorem t206_ok : checkShortTree certSigmaS1Tbl st_1742 1 F [T,F,T,T,F] t206 = true := rfl
private def t197 : ShortTree := SN (some h198) t199 t206
private theorem t197_ok : checkShortTree certSigmaS1Tbl st_1742 1 F [F,T,T,F] t197 = true := checkShortTree_node_of h198_ok t199_ok t206_ok
private def t207 : ShortTree := PF
private theorem t207_ok : checkShortTree certSigmaS1Tbl st_1742 1 F [T,T,T,F] t207 = true := rfl
private def t195 : ShortTree := SN (some h196) t197 t207
private theorem t195_ok : checkShortTree certSigmaS1Tbl st_1742 1 F [T,T,F] t195 = true := checkShortTree_node_of h196_ok t197_ok t207_ok
private def t192 : ShortTree := SN (some h193) t194 t195
private theorem t192_ok : checkShortTree certSigmaS1Tbl st_1742 1 F [T,F] t192 = true := checkShortTree_node_of h193_ok t194_ok t195_ok
private def t189 : ShortTree := SN (some h190) t191 t192
private theorem t189_ok : checkShortTree certSigmaS1Tbl st_1742 1 F [F] t189 = true := checkShortTree_node_of h190_ok t191_ok t192_ok
private def t208 : ShortTree := (PR 4 0)
private theorem t208_ok : checkShortTree certSigmaS1Tbl st_1742 1 F [T] t208 = true := rfl
private def t188 : ShortTree := SN none t189 t208
private theorem t188_ok : checkShortTree certSigmaS1Tbl st_1742 1 F [] t188 = true := checkShortTree_node_of rfl t189_ok t208_ok
private theorem st_1742_ok : ∃ st mv, certSigmaS1Tbl.get 1742 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1742) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]),(DR 0)])) t188) rfl (checkSigmaMove_freeze_of rfl rfl t188_ok)

private def st_1743 : SState := (SS [(SF [0] [] [T,F,F,T,F] [F,T,F,F,T,F]),(SF [0,0] [[F,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F] [F,T,F,F,T,F]),(SF [2] [] [T,F,F,T,F] [T,T,F,F,T,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,F]] [] [T])] 1)
private def t210 : ShortTree := (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (PL 7 1) (SN (some (DF 4)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0)]),(DR 0)]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 7 1) (PL 2 1)) (PL 2 1))) PF) PF)))
private theorem t210_ok : checkShortTree certSigmaS1Tbl st_1743 1 T [F] t210 = true := rfl
private def t211 : ShortTree := (SN (some (DF 4)) (PL 4 0) (PL 7 1))
private theorem t211_ok : checkShortTree certSigmaS1Tbl st_1743 1 T [T] t211 = true := rfl
private def t209 : ShortTree := SN none t210 t211
private theorem t209_ok : checkShortTree certSigmaS1Tbl st_1743 1 T [] t209 = true := checkShortTree_node_of rfl t210_ok t211_ok
private theorem st_1743_ok : ∃ st mv, certSigmaS1Tbl.get 1743 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1743) (mv := MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)]),(DR 0)])) t209) rfl (checkSigmaMove_freeze_of rfl rfl t209_ok)

private def st_1744 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T,F]),(SF [2] [] [T,F,F,T,F,T,T,F] [T,T,F,F,T,F,T,T,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T,F]] [] [T])] 1)
private def t213 : ShortTree := (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (PL 7 1) (SN (some (DF 4)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0)]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 7 1) (PL 2 1)) (PL 2 1))) PF) PF)))
private theorem t213_ok : checkShortTree certSigmaS1Tbl st_1744 1 T [F] t213 = true := rfl
private def t214 : ShortTree := (PL 4 0)
private theorem t214_ok : checkShortTree certSigmaS1Tbl st_1744 1 T [T] t214 = true := rfl
private def t212 : ShortTree := SN none t213 t214
private theorem t212_ok : checkShortTree certSigmaS1Tbl st_1744 1 T [] t212 = true := checkShortTree_node_of rfl t213_ok t214_ok
private theorem st_1744_ok : ∃ st mv, certSigmaS1Tbl.get 1744 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1744) (mv := MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0)])) t212) rfl (checkSigmaMove_freeze_of rfl rfl t212_ok)

private def sl2 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS1Tbl 1745 sl2 = true := rfl

private def st_1746 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F]),(SF [2] [] [T,F,F,T,F,T,T,F,F] [T,T,F,F,T,F,T,T,F,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F]] [] [T])] 1)
private def t215 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (PL 7 1)) (PL 7 1)))
private theorem t215_ok : checkShortTree certSigmaS1Tbl st_1746 1 T [] t215 = true := rfl
private theorem st_1746_ok : ∃ st mv, certSigmaS1Tbl.get 1746 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1746) (mv := MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]),(DR 0)])) t215) rfl (checkSigmaMove_freeze_of rfl rfl t215_ok)

private def sl3 : List SigmaMove := [
  (MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (PL 7 1) (PL 4 0))) (PL 4 0)))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS1Tbl 1747 sl3 = true := rfl

private def sl4 : List SigmaMove := [
  (MF 1 F (LS (SW 2076 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF))) (PR 4 0)) PF))) (PR 4 0)))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS1Tbl 1748 sl4 = true := rfl

private def sl5 : List SigmaMove := [
  (MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (PL 7 1) (PL 4 0))) (PL 4 0)))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS1Tbl 1749 sl5 = true := rfl

private def st_1750 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F] [F,T,F,F,T,T,F,F]),(SF [2] [] [T,F,F,T,T,F,F] [T,T,F,F,T,T,F,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F]] [] [T])] 1)
private def t216 : ShortTree := (SN none (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (HS (SW 2078 0 2 0 0 [0,2,1,3,4,5,6,7])))) PF) PF)) PF))) (PR 4 0)) PF))) (PR 4 0))
private theorem t216_ok : checkShortTree certSigmaS1Tbl st_1750 1 F [] t216 = true := rfl
private theorem st_1750_ok : ∃ st mv, certSigmaS1Tbl.get 1750 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1750) (mv := MF 1 F (LS (SW 2077 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t216) rfl (checkSigmaMove_freeze_of rfl rfl t216_ok)

private def st_1751 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F] [F,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F] [F,T,F,F,T,T,F,F,T,F]),(SF [2] [] [T,F,F,T,T,F,F,T,F] [T,T,F,F,T,T,F,F,T,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F]] [] [T])] 1)
private def t217 : ShortTree := (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (PL 7 1) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 7 1) (PL 2 1)) (PL 2 1))) PF) PF))) (PL 4 0))
private theorem t217_ok : checkShortTree certSigmaS1Tbl st_1751 1 T [] t217 = true := rfl
private theorem st_1751_ok : ∃ st mv, certSigmaS1Tbl.get 1751 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1751) (mv := MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0)])) t217) rfl (checkSigmaMove_freeze_of rfl rfl t217_ok)

private def sl6 : List SigmaMove := [
  (MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DG 1 0)]),(DR 0)])) (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (PL 7 1)) (PL 7 1))))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS1Tbl 1752 sl6 = true := rfl

private def sl7 : List SigmaMove := [
  (MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DL 0)])) (SN none (PL 4 0) (SN (some (DF 4)) (PL 4 0) (PL 7 1))))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS1Tbl 1753 sl7 = true := rfl

private def st_1754 : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [0,3,0] [[T],[F]] [] [T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,3,2] [[F],[F]] [] [F]),(SF [3,0,3] [[F],[T]] [] [F]),(SF [3,1,3] [[F],[T]] [] [F]),(SF [3,2,3] [[F],[F]] [] [F])] 3)
private def h220 : HereWit := (DF 5)
private theorem h220_ok : checkHereWit certSigmaS1Tbl st_1754 2 [F] h220 = true := rfl
private def t221 : ShortTree := (PL 5 2)
private theorem t221_ok : checkShortTree certSigmaS1Tbl st_1754 2 T [F,F] t221 = true := rfl
private def h223 : HereWit := (DF 1)
private theorem h223_ok : checkHereWit certSigmaS1Tbl st_1754 2 [F,T] h223 = true := rfl
private def t224 : ShortTree := (PL 1 1)
private theorem t224_ok : checkShortTree certSigmaS1Tbl st_1754 2 T [F,T,F] t224 = true := rfl
private def h226 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 3),(DR 3),(DR 3),(DR 0),(DR 0),(DR 3)]))
private theorem h226_ok : checkHereWit certSigmaS1Tbl st_1754 2 [F,T,T] h226 = true := rfl
private def h228 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]),(DR 3),(DR 3),(DR 3),(DR 0),(DR 0),(DR 3)]))
private theorem h228_ok : checkHereWit certSigmaS1Tbl st_1754 2 [F,T,T,F] h228 = true := rfl
private def t229 : ShortTree := (SN (some (DF 1)) PF (SN (some (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0)]),(DR 3),(DR 3),(DR 3),(DR 0),(DR 0),(DR 3)]))) (SN (some (DF 1)) (PL 1 1) (PL 5 2)) (PL 5 2)))
private theorem t229_ok : checkShortTree certSigmaS1Tbl st_1754 2 T [F,T,T,F,F] t229 = true := rfl
private def t230 : ShortTree := PF
private theorem t230_ok : checkShortTree certSigmaS1Tbl st_1754 2 T [F,T,T,F,T] t230 = true := rfl
private def t227 : ShortTree := SN (some h228) t229 t230
private theorem t227_ok : checkShortTree certSigmaS1Tbl st_1754 2 T [F,T,T,F] t227 = true := checkShortTree_node_of h228_ok t229_ok t230_ok
private def t231 : ShortTree := PF
private theorem t231_ok : checkShortTree certSigmaS1Tbl st_1754 2 T [F,T,T,T] t231 = true := rfl
private def t225 : ShortTree := SN (some h226) t227 t231
private theorem t225_ok : checkShortTree certSigmaS1Tbl st_1754 2 T [F,T,T] t225 = true := checkShortTree_node_of h226_ok t227_ok t231_ok
private def t222 : ShortTree := SN (some h223) t224 t225
private theorem t222_ok : checkShortTree certSigmaS1Tbl st_1754 2 T [F,T] t222 = true := checkShortTree_node_of h223_ok t224_ok t225_ok
private def t219 : ShortTree := SN (some h220) t221 t222
private theorem t219_ok : checkShortTree certSigmaS1Tbl st_1754 2 T [F] t219 = true := checkShortTree_node_of h220_ok t221_ok t222_ok
private def h233 : HereWit := (HS (SW 2749 3 0 1 0 [5,8,6,7,3,2,1,0,4]))
private theorem h233_ok : checkHereWit certSigmaS1Tbl st_1754 2 [T] h233 = true := rfl
private def h235_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F]] [] [T]),(SF [0,3,0] [[T],[F]] [] [T]),(SF [0] [] [T,F,F] [T,T,F,F]),(SF [1] [] [T,F,F] [T,T,F,F]),(SF [3] [] [T,F,F] [F,T,F,F]),(SF [3,0,3] [[F],[T]] [] [F]),(SF [3,1,3] [[F],[T]] [] [F]),(SF [3,3] [[F,T,F,F]] [] [F])] 3)
private def d236_tl : List DesubTree := [(DR 3),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]),(DR 3),(DR 0),(DR 0),(DR 3)]
private theorem d236_tl_ok : checkDesubChildren certSigmaS1Tbl h235_st A0 0 F 3 d236_tl = true := rfl
private def d237 : DesubTree := (BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 4),(DG 0 0),(DG 0 0),(DL 4),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d237_ok : checkDesubTree certSigmaS1Tbl h235_st (A0.setP 0 2) d237 = true := rfl
private def d236_l2 : List DesubTree := d237 :: d236_tl
private theorem d236_l2_ok : checkDesubChildren certSigmaS1Tbl h235_st A0 0 F 2 d236_l2 = true := checkDesubChildren_cons_of d237_ok d236_tl_ok
private def d238 : DesubTree := (DR 0)
private theorem d238_ok : checkDesubTree certSigmaS1Tbl h235_st (A0.setP 0 1) d238 = true := rfl
private def d236_l1 : List DesubTree := d238 :: d236_l2
private theorem d236_l1_ok : checkDesubChildren certSigmaS1Tbl h235_st A0 0 F 1 d236_l1 = true := checkDesubChildren_cons_of d238_ok d236_l2_ok
private def d239 : DesubTree := (DR 0)
private theorem d239_ok : checkDesubTree certSigmaS1Tbl h235_st (A0.setP 0 0) d239 = true := rfl
private def d236_l0 : List DesubTree := d239 :: d236_l1
private theorem d236_l0_ok : checkDesubChildren certSigmaS1Tbl h235_st A0 0 F 0 d236_l0 = true := checkDesubChildren_cons_of d239_ok d236_l1_ok
private def d236 : DesubTree := BP 0 d236_l0
private theorem d236_ok : checkDesubTree certSigmaS1Tbl h235_st A0 d236 = true := checkDesubTree_branchP_of rfl d236_l0_ok
private def h235 : HereWit := HD d236
private theorem h235_ok : checkHereWit certSigmaS1Tbl st_1754 2 [T,F] h235 = true := checkHereWit_deadDesub_of (st' := h235_st) rfl d236_ok
private def h241 : HereWit := (DF 1)
private theorem h241_ok : checkHereWit certSigmaS1Tbl st_1754 2 [T,F,F] h241 = true := rfl
private def t242 : ShortTree := PF
private theorem t242_ok : checkShortTree certSigmaS1Tbl st_1754 2 T [T,F,F,F] t242 = true := rfl
private def h244_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F]] [] [T]),(SF [0,3,0] [[T],[F]] [] [T]),(SF [0] [] [T,F,F,T,F] [T,T,F,F,T,F]),(SF [1] [] [T,F,F,T,F] [T,T,F,F,T,F]),(SF [3] [] [T,F,F,T,F] [F,T,F,F,T,F]),(SF [3,0,3] [[F],[T]] [] [F]),(SF [3,1,3] [[F],[T]] [] [F]),(SF [3,3] [[F,T,F,F,T,F]] [] [F])] 3)
private def d245_tl : List DesubTree := [(DR 3),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0)]),(DR 3),(DR 0),(DR 0),(DR 3)]
private theorem d245_tl_ok : checkDesubChildren certSigmaS1Tbl h244_st A0 0 F 3 d245_tl = true := rfl
private def d246 : DesubTree := (BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d246_ok : checkDesubTree certSigmaS1Tbl h244_st (A0.setP 0 2) d246 = true := rfl
private def d245_l2 : List DesubTree := d246 :: d245_tl
private theorem d245_l2_ok : checkDesubChildren certSigmaS1Tbl h244_st A0 0 F 2 d245_l2 = true := checkDesubChildren_cons_of d246_ok d245_tl_ok
private def d247 : DesubTree := (DR 0)
private theorem d247_ok : checkDesubTree certSigmaS1Tbl h244_st (A0.setP 0 1) d247 = true := rfl
private def d245_l1 : List DesubTree := d247 :: d245_l2
private theorem d245_l1_ok : checkDesubChildren certSigmaS1Tbl h244_st A0 0 F 1 d245_l1 = true := checkDesubChildren_cons_of d247_ok d245_l2_ok
private def d248 : DesubTree := (DR 0)
private theorem d248_ok : checkDesubTree certSigmaS1Tbl h244_st (A0.setP 0 0) d248 = true := rfl
private def d245_l0 : List DesubTree := d248 :: d245_l1
private theorem d245_l0_ok : checkDesubChildren certSigmaS1Tbl h244_st A0 0 F 0 d245_l0 = true := checkDesubChildren_cons_of d248_ok d245_l1_ok
private def d245 : DesubTree := BP 0 d245_l0
private theorem d245_ok : checkDesubTree certSigmaS1Tbl h244_st A0 d245 = true := checkDesubTree_branchP_of rfl d245_l0_ok
private def h244 : HereWit := HD d245
private theorem h244_ok : checkHereWit certSigmaS1Tbl st_1754 2 [T,F,F,T] h244 = true := checkHereWit_deadDesub_of (st' := h244_st) rfl d245_ok
private def h250 : HereWit := (DF 5)
private theorem h250_ok : checkHereWit certSigmaS1Tbl st_1754 2 [T,F,F,T,F] h250 = true := rfl
private def t251 : ShortTree := (PL 5 2)
private theorem t251_ok : checkShortTree certSigmaS1Tbl st_1754 2 T [T,F,F,T,F,F] t251 = true := rfl
private def h253 : HereWit := (DF 1)
private theorem h253_ok : checkHereWit certSigmaS1Tbl st_1754 2 [T,F,F,T,F,T] h253 = true := rfl
private def t254 : ShortTree := PF
private theorem t254_ok : checkShortTree certSigmaS1Tbl st_1754 2 T [T,F,F,T,F,T,F] t254 = true := rfl
private def h256 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 3),(DR 3),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 3),(DR 0),(DR 0),(DR 3)]))
private theorem h256_ok : checkHereWit certSigmaS1Tbl st_1754 2 [T,F,F,T,F,T,T] h256 = true := rfl
private def h258 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 3),(DR 3),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]),(DR 3),(DR 0),(DR 0),(DR 3)]))
private theorem h258_ok : checkHereWit certSigmaS1Tbl st_1754 2 [T,F,F,T,F,T,T,F] h258 = true := rfl
private def h260 : HereWit := (DF 1)
private theorem h260_ok : checkHereWit certSigmaS1Tbl st_1754 2 [T,F,F,T,F,T,T,F,F] h260 = true := rfl
private def t261 : ShortTree := PF
private theorem t261_ok : checkShortTree certSigmaS1Tbl st_1754 2 T [T,F,F,T,F,T,T,F,F,F] t261 = true := rfl
private def t262 : ShortTree := (SN (some (DF 1)) (PL 1 1) (SN (some (HD (BS 0 [(DL 3),(DL 3),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 4),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3)]))) (SL (HS (SW 2080 0 1 3 0 [3,1,0,2,4,5,6,7,8]))) PF))
private theorem t262_ok : checkShortTree certSigmaS1Tbl st_1754 2 T [T,F,F,T,F,T,T,F,F,T] t262 = true := rfl
private def t259 : ShortTree := SN (some h260) t261 t262
private theorem t259_ok : checkShortTree certSigmaS1Tbl st_1754 2 T [T,F,F,T,F,T,T,F,F] t259 = true := checkShortTree_node_of h260_ok t261_ok t262_ok
private def t263 : ShortTree := PF
private theorem t263_ok : checkShortTree certSigmaS1Tbl st_1754 2 T [T,F,F,T,F,T,T,F,T] t263 = true := rfl
private def t257 : ShortTree := SN (some h258) t259 t263
private theorem t257_ok : checkShortTree certSigmaS1Tbl st_1754 2 T [T,F,F,T,F,T,T,F] t257 = true := checkShortTree_node_of h258_ok t259_ok t263_ok
private def t264 : ShortTree := PF
private theorem t264_ok : checkShortTree certSigmaS1Tbl st_1754 2 T [T,F,F,T,F,T,T,T] t264 = true := rfl
private def t255 : ShortTree := SN (some h256) t257 t264
private theorem t255_ok : checkShortTree certSigmaS1Tbl st_1754 2 T [T,F,F,T,F,T,T] t255 = true := checkShortTree_node_of h256_ok t257_ok t264_ok
private def t252 : ShortTree := SN (some h253) t254 t255
private theorem t252_ok : checkShortTree certSigmaS1Tbl st_1754 2 T [T,F,F,T,F,T] t252 = true := checkShortTree_node_of h253_ok t254_ok t255_ok
private def t249 : ShortTree := SN (some h250) t251 t252
private theorem t249_ok : checkShortTree certSigmaS1Tbl st_1754 2 T [T,F,F,T,F] t249 = true := checkShortTree_node_of h250_ok t251_ok t252_ok
private def h266 : HereWit := (HD (BS 0 [(DL 3),(DL 3),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 4),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3)]))
private theorem h266_ok : checkHereWit certSigmaS1Tbl st_1754 2 [T,F,F,T,T] h266 = true := rfl
private def h268 : HereWit := (HS (SW 2081 0 1 3 0 [3,1,0,2,4,5,6,7,8]))
private theorem h268_ok : checkHereWit certSigmaS1Tbl st_1754 2 [T,F,F,T,T,F] h268 = true := rfl
private def h270 : HereWit := (DF 1)
private theorem h270_ok : checkHereWit certSigmaS1Tbl st_1754 2 [T,F,F,T,T,F,F] h270 = true := rfl
private def t271 : ShortTree := PF
private theorem t271_ok : checkShortTree certSigmaS1Tbl st_1754 2 T [T,F,F,T,T,F,F,F] t271 = true := rfl
private def h273 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 3),(DR 3),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 3),(DR 0),(DR 0),(DR 3)]))
private theorem h273_ok : checkHereWit certSigmaS1Tbl st_1754 2 [T,F,F,T,T,F,F,T] h273 = true := rfl
private def h275 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 3),(DR 3),(BS 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 1 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]),(DR 3),(DR 0),(DR 0),(DR 3)]))
private theorem h275_ok : checkHereWit certSigmaS1Tbl st_1754 2 [T,F,F,T,T,F,F,T,F] h275 = true := rfl
private def t276 : ShortTree := (SN (some (DF 1)) PF (SN (some (HD (BS 0 [(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(DL 3),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 4),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 3)]))) (SL (DF 1)) (PL 5 2)))
private theorem t276_ok : checkShortTree certSigmaS1Tbl st_1754 2 T [T,F,F,T,T,F,F,T,F,F] t276 = true := rfl
private def t277 : ShortTree := PF
private theorem t277_ok : checkShortTree certSigmaS1Tbl st_1754 2 T [T,F,F,T,T,F,F,T,F,T] t277 = true := rfl
private def t274 : ShortTree := SN (some h275) t276 t277
private theorem t274_ok : checkShortTree certSigmaS1Tbl st_1754 2 T [T,F,F,T,T,F,F,T,F] t274 = true := checkShortTree_node_of h275_ok t276_ok t277_ok
private def t278 : ShortTree := PF
private theorem t278_ok : checkShortTree certSigmaS1Tbl st_1754 2 T [T,F,F,T,T,F,F,T,T] t278 = true := rfl
private def t272 : ShortTree := SN (some h273) t274 t278
private theorem t272_ok : checkShortTree certSigmaS1Tbl st_1754 2 T [T,F,F,T,T,F,F,T] t272 = true := checkShortTree_node_of h273_ok t274_ok t278_ok
private def t269 : ShortTree := SN (some h270) t271 t272
private theorem t269_ok : checkShortTree certSigmaS1Tbl st_1754 2 T [T,F,F,T,T,F,F] t269 = true := checkShortTree_node_of h270_ok t271_ok t272_ok
private def t279 : ShortTree := PF
private theorem t279_ok : checkShortTree certSigmaS1Tbl st_1754 2 T [T,F,F,T,T,F,T] t279 = true := rfl
private def t267 : ShortTree := SN (some h268) t269 t279
private theorem t267_ok : checkShortTree certSigmaS1Tbl st_1754 2 T [T,F,F,T,T,F] t267 = true := checkShortTree_node_of h268_ok t269_ok t279_ok
private def t280 : ShortTree := PF
private theorem t280_ok : checkShortTree certSigmaS1Tbl st_1754 2 T [T,F,F,T,T,T] t280 = true := rfl
private def t265 : ShortTree := SN (some h266) t267 t280
private theorem t265_ok : checkShortTree certSigmaS1Tbl st_1754 2 T [T,F,F,T,T] t265 = true := checkShortTree_node_of h266_ok t267_ok t280_ok
private def t243 : ShortTree := SN (some h244) t249 t265
private theorem t243_ok : checkShortTree certSigmaS1Tbl st_1754 2 T [T,F,F,T] t243 = true := checkShortTree_node_of h244_ok t249_ok t265_ok
private def t240 : ShortTree := SN (some h241) t242 t243
private theorem t240_ok : checkShortTree certSigmaS1Tbl st_1754 2 T [T,F,F] t240 = true := checkShortTree_node_of h241_ok t242_ok t243_ok
private def t281 : ShortTree := (PL 1 1)
private theorem t281_ok : checkShortTree certSigmaS1Tbl st_1754 2 T [T,F,T] t281 = true := rfl
private def t234 : ShortTree := SN (some h235) t240 t281
private theorem t234_ok : checkShortTree certSigmaS1Tbl st_1754 2 T [T,F] t234 = true := checkShortTree_node_of h235_ok t240_ok t281_ok
private def t282 : ShortTree := (PL 1 1)
private theorem t282_ok : checkShortTree certSigmaS1Tbl st_1754 2 T [T,T] t282 = true := rfl
private def t232 : ShortTree := SN (some h233) t234 t282
private theorem t232_ok : checkShortTree certSigmaS1Tbl st_1754 2 T [T] t232 = true := checkShortTree_node_of h233_ok t234_ok t282_ok
private def t218 : ShortTree := SN none t219 t232
private theorem t218_ok : checkShortTree certSigmaS1Tbl st_1754 2 T [] t218 = true := checkShortTree_node_of rfl t219_ok t232_ok
private theorem st_1754_ok : ∃ st mv, certSigmaS1Tbl.get 1754 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1754) (mv := MF 2 T (LS (SW 2079 2 0 1 3 [3,4,5,1,0,2,8,6,7])) t218) rfl (checkSigmaMove_freeze_of rfl rfl t218_ok)

private def st_1755 : SState := (SS [(SF [0,0] [[T,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T]] [] [F])] 1)
private def lst_1755 : SState := ⟨st_1755.frags, setBit4 st_1755.lmask 1⟩
private def d283_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d283_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1755 A0 0 F 6 d283_tl = true := rfl
private def d284 : DesubTree := (BS 1 [(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d284_ok : checkDesubTree certSigmaS1Tbl lst_1755 (A0.setP 0 5) d284 = true := rfl
private def d283_l5 : List DesubTree := d284 :: d283_tl
private theorem d283_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1755 A0 0 F 5 d283_l5 = true := checkDesubChildren_cons_of d284_ok d283_tl_ok
private def d285 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d285_ok : checkDesubTree certSigmaS1Tbl lst_1755 (A0.setP 0 4) d285 = true := rfl
private def d283_l4 : List DesubTree := d285 :: d283_l5
private theorem d283_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1755 A0 0 F 4 d283_l4 = true := checkDesubChildren_cons_of d285_ok d283_l5_ok
private def d286 : DesubTree := (BS 1 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d286_ok : checkDesubTree certSigmaS1Tbl lst_1755 (A0.setP 0 3) d286 = true := rfl
private def d283_l3 : List DesubTree := d286 :: d283_l4
private theorem d283_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1755 A0 0 F 3 d283_l3 = true := checkDesubChildren_cons_of d286_ok d283_l4_ok
private def d287_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 1 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 1),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d287_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1755 (A0.setP 0 2) 1 T 5 d287_tl = true := rfl
private def d288 : DesubTree := (BP 1 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 1),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)])
private theorem d288_ok : checkDesubTree certSigmaS1Tbl lst_1755 ((A0.setP 0 2).setS 1 4) d288 = true := rfl
private def d287_l4 : List DesubTree := d288 :: d287_tl
private theorem d287_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1755 (A0.setP 0 2) 1 T 4 d287_l4 = true := checkDesubChildren_cons_of d288_ok d287_tl_ok
private def d289 : DesubTree := (DG 1 0)
private theorem d289_ok : checkDesubTree certSigmaS1Tbl lst_1755 ((A0.setP 0 2).setS 1 3) d289 = true := rfl
private def d287_l3 : List DesubTree := d289 :: d287_l4
private theorem d287_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1755 (A0.setP 0 2) 1 T 3 d287_l3 = true := checkDesubChildren_cons_of d289_ok d287_l4_ok
private def d290 : DesubTree := (DG 1 0)
private theorem d290_ok : checkDesubTree certSigmaS1Tbl lst_1755 ((A0.setP 0 2).setS 1 2) d290 = true := rfl
private def d287_l2 : List DesubTree := d290 :: d287_l3
private theorem d287_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1755 (A0.setP 0 2) 1 T 2 d287_l2 = true := checkDesubChildren_cons_of d290_ok d287_l3_ok
private def d291 : DesubTree := (DG 1 0)
private theorem d291_ok : checkDesubTree certSigmaS1Tbl lst_1755 ((A0.setP 0 2).setS 1 1) d291 = true := rfl
private def d287_l1 : List DesubTree := d291 :: d287_l2
private theorem d287_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1755 (A0.setP 0 2) 1 T 1 d287_l1 = true := checkDesubChildren_cons_of d291_ok d287_l2_ok
private def d292 : DesubTree := (DG 1 0)
private theorem d292_ok : checkDesubTree certSigmaS1Tbl lst_1755 ((A0.setP 0 2).setS 1 0) d292 = true := rfl
private def d287_l0 : List DesubTree := d292 :: d287_l1
private theorem d287_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1755 (A0.setP 0 2) 1 T 0 d287_l0 = true := checkDesubChildren_cons_of d292_ok d287_l1_ok
private def d287 : DesubTree := BS 1 d287_l0
private theorem d287_ok : checkDesubTree certSigmaS1Tbl lst_1755 (A0.setP 0 2) d287 = true := checkDesubTree_branchS_of rfl d287_l0_ok
private def d283_l2 : List DesubTree := d287 :: d283_l3
private theorem d283_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1755 A0 0 F 2 d283_l2 = true := checkDesubChildren_cons_of d287_ok d283_l3_ok
private def d293 : DesubTree := (DR 0)
private theorem d293_ok : checkDesubTree certSigmaS1Tbl lst_1755 (A0.setP 0 1) d293 = true := rfl
private def d283_l1 : List DesubTree := d293 :: d283_l2
private theorem d283_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1755 A0 0 F 1 d283_l1 = true := checkDesubChildren_cons_of d293_ok d283_l2_ok
private def d294 : DesubTree := (DR 0)
private theorem d294_ok : checkDesubTree certSigmaS1Tbl lst_1755 (A0.setP 0 0) d294 = true := rfl
private def d283_l0 : List DesubTree := d294 :: d283_l1
private theorem d283_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1755 A0 0 F 0 d283_l0 = true := checkDesubChildren_cons_of d294_ok d283_l1_ok
private def d283 : DesubTree := BP 0 d283_l0
private theorem d283_ok : checkDesubTree certSigmaS1Tbl lst_1755 A0 d283 = true := checkDesubTree_branchP_of rfl d283_l0_ok
private def h297 : HereWit := (DF 4)
private theorem h297_ok : checkHereWit certSigmaS1Tbl st_1755 1 [F] h297 = true := rfl
private def t298 : ShortTree := (PL 5 2)
private theorem t298_ok : checkShortTree certSigmaS1Tbl st_1755 1 T [F,F] t298 = true := rfl
private def h300 : HereWit := (DF 1)
private theorem h300_ok : checkHereWit certSigmaS1Tbl st_1755 1 [F,T] h300 = true := rfl
private def t301 : ShortTree := (PL 1 1)
private theorem t301_ok : checkShortTree certSigmaS1Tbl st_1755 1 T [F,T,F] t301 = true := rfl
private def h303 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3),(DR 3),(DR 3),(DR 0),(DR 0),(DR 3)]))
private theorem h303_ok : checkHereWit certSigmaS1Tbl st_1755 1 [F,T,T] h303 = true := rfl
private def t304 : ShortTree := (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3),(DR 3),(DR 3),(DR 0),(DR 0),(DR 3)]))) (SN (some (DF 1)) (PL 1 1) (PL 5 2)) (PL 5 2))) PF)
private theorem t304_ok : checkShortTree certSigmaS1Tbl st_1755 1 T [F,T,T,F] t304 = true := rfl
private def t305 : ShortTree := PF
private theorem t305_ok : checkShortTree certSigmaS1Tbl st_1755 1 T [F,T,T,T] t305 = true := rfl
private def t302 : ShortTree := SN (some h303) t304 t305
private theorem t302_ok : checkShortTree certSigmaS1Tbl st_1755 1 T [F,T,T] t302 = true := checkShortTree_node_of h303_ok t304_ok t305_ok
private def t299 : ShortTree := SN (some h300) t301 t302
private theorem t299_ok : checkShortTree certSigmaS1Tbl st_1755 1 T [F,T] t299 = true := checkShortTree_node_of h300_ok t301_ok t302_ok
private def t296 : ShortTree := SN (some h297) t298 t299
private theorem t296_ok : checkShortTree certSigmaS1Tbl st_1755 1 T [F] t296 = true := checkShortTree_node_of h297_ok t298_ok t299_ok
private def h307 : HereWit := (HS (SW 2754 2 0 0 0 [4,7,6,5,3,2,0,1]))
private theorem h307_ok : checkHereWit certSigmaS1Tbl st_1755 1 [T] h307 = true := rfl
private def h309 : HereWit := (DF 4)
private theorem h309_ok : checkHereWit certSigmaS1Tbl st_1755 1 [T,F] h309 = true := rfl
private def t310 : ShortTree := (SN (some (DF 1)) PF (SN (some (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3),(DR 0),(DR 0),(DR 3)]))) (SN (some (DF 4)) (PL 5 2) (PL 4 1)) (PL 4 1)))
private theorem t310_ok : checkShortTree certSigmaS1Tbl st_1755 1 T [T,F,F] t310 = true := rfl
private def t311 : ShortTree := (PL 1 1)
private theorem t311_ok : checkShortTree certSigmaS1Tbl st_1755 1 T [T,F,T] t311 = true := rfl
private def t308 : ShortTree := SN (some h309) t310 t311
private theorem t308_ok : checkShortTree certSigmaS1Tbl st_1755 1 T [T,F] t308 = true := checkShortTree_node_of h309_ok t310_ok t311_ok
private def t312 : ShortTree := (PL 1 1)
private theorem t312_ok : checkShortTree certSigmaS1Tbl st_1755 1 T [T,T] t312 = true := rfl
private def t306 : ShortTree := SN (some h307) t308 t312
private theorem t306_ok : checkShortTree certSigmaS1Tbl st_1755 1 T [T] t306 = true := checkShortTree_node_of h307_ok t308_ok t312_ok
private def t295 : ShortTree := SN none t296 t306
private theorem t295_ok : checkShortTree certSigmaS1Tbl st_1755 1 T [] t295 = true := checkShortTree_node_of rfl t296_ok t306_ok
private theorem st_1755_ok : ∃ st mv, certSigmaS1Tbl.get 1755 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1755) (mv := MF 1 T (LD d283) t295) rfl (checkSigmaMove_freeze_of rfl d283_ok t295_ok)

private def st_1756 : SState := (SS [(SF [0,0] [[T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,F,T,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,T]] [] [F])] 1)
private def lst_1756 : SState := ⟨st_1756.frags, setBit4 st_1756.lmask 1⟩
private def d313_tl : List DesubTree := [(BS 1 [(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d313_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1756 A0 0 F 5 d313_tl = true := rfl
private def d314 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d314_ok : checkDesubTree certSigmaS1Tbl lst_1756 (A0.setP 0 4) d314 = true := rfl
private def d313_l4 : List DesubTree := d314 :: d313_tl
private theorem d313_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1756 A0 0 F 4 d313_l4 = true := checkDesubChildren_cons_of d314_ok d313_tl_ok
private def d315 : DesubTree := (BS 1 [(DG 1 0),(BP 1 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d315_ok : checkDesubTree certSigmaS1Tbl lst_1756 (A0.setP 0 3) d315 = true := rfl
private def d313_l3 : List DesubTree := d315 :: d313_l4
private theorem d313_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1756 A0 0 F 3 d313_l3 = true := checkDesubChildren_cons_of d315_ok d313_l4_ok
private def d316 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d316_ok : checkDesubTree certSigmaS1Tbl lst_1756 (A0.setP 0 2) d316 = true := rfl
private def d313_l2 : List DesubTree := d316 :: d313_l3
private theorem d313_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1756 A0 0 F 2 d313_l2 = true := checkDesubChildren_cons_of d316_ok d313_l3_ok
private def d317 : DesubTree := (DR 0)
private theorem d317_ok : checkDesubTree certSigmaS1Tbl lst_1756 (A0.setP 0 1) d317 = true := rfl
private def d313_l1 : List DesubTree := d317 :: d313_l2
private theorem d313_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1756 A0 0 F 1 d313_l1 = true := checkDesubChildren_cons_of d317_ok d313_l2_ok
private def d318 : DesubTree := (DR 0)
private theorem d318_ok : checkDesubTree certSigmaS1Tbl lst_1756 (A0.setP 0 0) d318 = true := rfl
private def d313_l0 : List DesubTree := d318 :: d313_l1
private theorem d313_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1756 A0 0 F 0 d313_l0 = true := checkDesubChildren_cons_of d318_ok d313_l1_ok
private def d313 : DesubTree := BP 0 d313_l0
private theorem d313_ok : checkDesubTree certSigmaS1Tbl lst_1756 A0 d313 = true := checkDesubTree_branchP_of rfl d313_l0_ok
private def t319 : ShortTree := (SN none (SN (some (DF 4)) (PL 5 2) (PL 4 1)) (PL 4 1))
private theorem t319_ok : checkShortTree certSigmaS1Tbl st_1756 1 T [] t319 = true := rfl
private theorem st_1756_ok : ∃ st mv, certSigmaS1Tbl.get 1756 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1756) (mv := MF 1 T (LD d313) t319) rfl (checkSigmaMove_freeze_of rfl d313_ok t319_ok)

private def st_1757 : SState := (SS [(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F,T,T,F,F,T]] [] [F])] 1)
private def lst_1757 : SState := ⟨st_1757.frags, setBit4 st_1757.lmask 1⟩
private def d320_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d320_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1757 A0 0 F 6 d320_tl = true := rfl
private def d321 : DesubTree := (BS 1 [(BP 1 [(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d321_ok : checkDesubTree certSigmaS1Tbl lst_1757 (A0.setP 0 5) d321 = true := rfl
private def d320_l5 : List DesubTree := d321 :: d320_tl
private theorem d320_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1757 A0 0 F 5 d320_l5 = true := checkDesubChildren_cons_of d321_ok d320_tl_ok
private def d322 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d322_ok : checkDesubTree certSigmaS1Tbl lst_1757 (A0.setP 0 4) d322 = true := rfl
private def d320_l4 : List DesubTree := d322 :: d320_l5
private theorem d320_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1757 A0 0 F 4 d320_l4 = true := checkDesubChildren_cons_of d322_ok d320_l5_ok
private def d323 : DesubTree := (BS 1 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d323_ok : checkDesubTree certSigmaS1Tbl lst_1757 (A0.setP 0 3) d323 = true := rfl
private def d320_l3 : List DesubTree := d323 :: d320_l4
private theorem d320_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1757 A0 0 F 3 d320_l3 = true := checkDesubChildren_cons_of d323_ok d320_l4_ok
private def d324 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d324_ok : checkDesubTree certSigmaS1Tbl lst_1757 (A0.setP 0 2) d324 = true := rfl
private def d320_l2 : List DesubTree := d324 :: d320_l3
private theorem d320_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1757 A0 0 F 2 d320_l2 = true := checkDesubChildren_cons_of d324_ok d320_l3_ok
private def d325 : DesubTree := (DR 0)
private theorem d325_ok : checkDesubTree certSigmaS1Tbl lst_1757 (A0.setP 0 1) d325 = true := rfl
private def d320_l1 : List DesubTree := d325 :: d320_l2
private theorem d320_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1757 A0 0 F 1 d320_l1 = true := checkDesubChildren_cons_of d325_ok d320_l2_ok
private def d326 : DesubTree := (DR 0)
private theorem d326_ok : checkDesubTree certSigmaS1Tbl lst_1757 (A0.setP 0 0) d326 = true := rfl
private def d320_l0 : List DesubTree := d326 :: d320_l1
private theorem d320_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1757 A0 0 F 0 d320_l0 = true := checkDesubChildren_cons_of d326_ok d320_l1_ok
private def d320 : DesubTree := BP 0 d320_l0
private theorem d320_ok : checkDesubTree certSigmaS1Tbl lst_1757 A0 d320 = true := checkDesubTree_branchP_of rfl d320_l0_ok
private def t327 : ShortTree := (SN none (SN (some (DF 4)) (PL 5 2) (PL 4 1)) (PL 4 1))
private theorem t327_ok : checkShortTree certSigmaS1Tbl st_1757 1 T [] t327 = true := rfl
private theorem st_1757_ok : ∃ st mv, certSigmaS1Tbl.get 1757 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1757) (mv := MF 1 T (LD d320) t327) rfl (checkSigmaMove_freeze_of rfl d320_ok t327_ok)

private def st_1758 : SState := (SS [(SF [0,0] [[T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T]] [] [F])] 1)
private def lst_1758 : SState := ⟨st_1758.frags, setBit4 st_1758.lmask 1⟩
private def d328_tl : List DesubTree := [(BS 1 [(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d328_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1758 A0 0 F 5 d328_tl = true := rfl
private def d329 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d329_ok : checkDesubTree certSigmaS1Tbl lst_1758 (A0.setP 0 4) d329 = true := rfl
private def d328_l4 : List DesubTree := d329 :: d328_tl
private theorem d328_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1758 A0 0 F 4 d328_l4 = true := checkDesubChildren_cons_of d329_ok d328_tl_ok
private def d330 : DesubTree := (BS 1 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d330_ok : checkDesubTree certSigmaS1Tbl lst_1758 (A0.setP 0 3) d330 = true := rfl
private def d328_l3 : List DesubTree := d330 :: d328_l4
private theorem d328_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1758 A0 0 F 3 d328_l3 = true := checkDesubChildren_cons_of d330_ok d328_l4_ok
private def d331_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(BS 0 [(DG 1 1),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d331_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1758 (A0.setP 0 2) 1 T 5 d331_tl = true := rfl
private def d332 : DesubTree := (BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(BS 0 [(DG 1 1),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3)])
private theorem d332_ok : checkDesubTree certSigmaS1Tbl lst_1758 ((A0.setP 0 2).setS 1 4) d332 = true := rfl
private def d331_l4 : List DesubTree := d332 :: d331_tl
private theorem d331_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1758 (A0.setP 0 2) 1 T 4 d331_l4 = true := checkDesubChildren_cons_of d332_ok d331_tl_ok
private def d333 : DesubTree := (DG 1 0)
private theorem d333_ok : checkDesubTree certSigmaS1Tbl lst_1758 ((A0.setP 0 2).setS 1 3) d333 = true := rfl
private def d331_l3 : List DesubTree := d333 :: d331_l4
private theorem d331_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1758 (A0.setP 0 2) 1 T 3 d331_l3 = true := checkDesubChildren_cons_of d333_ok d331_l4_ok
private def d334 : DesubTree := (DG 1 0)
private theorem d334_ok : checkDesubTree certSigmaS1Tbl lst_1758 ((A0.setP 0 2).setS 1 2) d334 = true := rfl
private def d331_l2 : List DesubTree := d334 :: d331_l3
private theorem d331_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1758 (A0.setP 0 2) 1 T 2 d331_l2 = true := checkDesubChildren_cons_of d334_ok d331_l3_ok
private def d335 : DesubTree := (DG 1 0)
private theorem d335_ok : checkDesubTree certSigmaS1Tbl lst_1758 ((A0.setP 0 2).setS 1 1) d335 = true := rfl
private def d331_l1 : List DesubTree := d335 :: d331_l2
private theorem d331_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1758 (A0.setP 0 2) 1 T 1 d331_l1 = true := checkDesubChildren_cons_of d335_ok d331_l2_ok
private def d336 : DesubTree := (DG 1 0)
private theorem d336_ok : checkDesubTree certSigmaS1Tbl lst_1758 ((A0.setP 0 2).setS 1 0) d336 = true := rfl
private def d331_l0 : List DesubTree := d336 :: d331_l1
private theorem d331_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1758 (A0.setP 0 2) 1 T 0 d331_l0 = true := checkDesubChildren_cons_of d336_ok d331_l1_ok
private def d331 : DesubTree := BS 1 d331_l0
private theorem d331_ok : checkDesubTree certSigmaS1Tbl lst_1758 (A0.setP 0 2) d331 = true := checkDesubTree_branchS_of rfl d331_l0_ok
private def d328_l2 : List DesubTree := d331 :: d328_l3
private theorem d328_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1758 A0 0 F 2 d328_l2 = true := checkDesubChildren_cons_of d331_ok d328_l3_ok
private def d337 : DesubTree := (DR 0)
private theorem d337_ok : checkDesubTree certSigmaS1Tbl lst_1758 (A0.setP 0 1) d337 = true := rfl
private def d328_l1 : List DesubTree := d337 :: d328_l2
private theorem d328_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1758 A0 0 F 1 d328_l1 = true := checkDesubChildren_cons_of d337_ok d328_l2_ok
private def d338 : DesubTree := (DR 0)
private theorem d338_ok : checkDesubTree certSigmaS1Tbl lst_1758 (A0.setP 0 0) d338 = true := rfl
private def d328_l0 : List DesubTree := d338 :: d328_l1
private theorem d328_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1758 A0 0 F 0 d328_l0 = true := checkDesubChildren_cons_of d338_ok d328_l1_ok
private def d328 : DesubTree := BP 0 d328_l0
private theorem d328_ok : checkDesubTree certSigmaS1Tbl lst_1758 A0 d328 = true := checkDesubTree_branchP_of rfl d328_l0_ok
private def t340 : ShortTree := (SN (some (DF 4)) (PL 4 1) (SN (some (DF 1)) (PL 1 1) (SN (some (DF 4)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3),(DR 3),(DR 3),(DR 0),(DR 0),(DR 3)]))) (SN (some (DF 1)) PF (SN (some (DF 4)) (SN (some (DF 1)) (PL 1 1) (PL 5 2)) (PL 5 2))) PF) PF)))
private theorem t340_ok : checkShortTree certSigmaS1Tbl st_1758 1 T [F] t340 = true := rfl
private def h342 : HereWit := (DF 4)
private theorem h342_ok : checkHereWit certSigmaS1Tbl st_1758 1 [T] h342 = true := rfl
private def h344 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3),(DR 0),(DR 0),(DR 3)]))
private theorem h344_ok : checkHereWit certSigmaS1Tbl st_1758 1 [T,F] h344 = true := rfl
private def t345 : ShortTree := (SN (some (DF 1)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 5 2) (PL 4 1)) (PL 4 1)))
private theorem t345_ok : checkShortTree certSigmaS1Tbl st_1758 1 T [T,F,F] t345 = true := rfl
private def t346 : ShortTree := (PL 1 1)
private theorem t346_ok : checkShortTree certSigmaS1Tbl st_1758 1 T [T,F,T] t346 = true := rfl
private def t343 : ShortTree := SN (some h344) t345 t346
private theorem t343_ok : checkShortTree certSigmaS1Tbl st_1758 1 T [T,F] t343 = true := checkShortTree_node_of h344_ok t345_ok t346_ok
private def t347 : ShortTree := (PL 1 1)
private theorem t347_ok : checkShortTree certSigmaS1Tbl st_1758 1 T [T,T] t347 = true := rfl
private def t341 : ShortTree := SN (some h342) t343 t347
private theorem t341_ok : checkShortTree certSigmaS1Tbl st_1758 1 T [T] t341 = true := checkShortTree_node_of h342_ok t343_ok t347_ok
private def t339 : ShortTree := SN none t340 t341
private theorem t339_ok : checkShortTree certSigmaS1Tbl st_1758 1 T [] t339 = true := checkShortTree_node_of rfl t340_ok t341_ok
private theorem st_1758_ok : ∃ st mv, certSigmaS1Tbl.get 1758 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1758) (mv := MF 1 T (LD d328) t339) rfl (checkSigmaMove_freeze_of rfl d328_ok t339_ok)

private def st_1759 : SState := (SS [(SF [0,0] [[T,T,F,F,T,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,T]] [] [F])] 1)
private def lst_1759 : SState := ⟨st_1759.frags, setBit4 st_1759.lmask 1⟩
private def d348_tl : List DesubTree := [(BS 1 [(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d348_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1759 A0 0 F 5 d348_tl = true := rfl
private def d349 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d349_ok : checkDesubTree certSigmaS1Tbl lst_1759 (A0.setP 0 4) d349 = true := rfl
private def d348_l4 : List DesubTree := d349 :: d348_tl
private theorem d348_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1759 A0 0 F 4 d348_l4 = true := checkDesubChildren_cons_of d349_ok d348_tl_ok
private def d350 : DesubTree := (BS 1 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d350_ok : checkDesubTree certSigmaS1Tbl lst_1759 (A0.setP 0 3) d350 = true := rfl
private def d348_l3 : List DesubTree := d350 :: d348_l4
private theorem d348_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1759 A0 0 F 3 d348_l3 = true := checkDesubChildren_cons_of d350_ok d348_l4_ok
private def d351 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d351_ok : checkDesubTree certSigmaS1Tbl lst_1759 (A0.setP 0 2) d351 = true := rfl
private def d348_l2 : List DesubTree := d351 :: d348_l3
private theorem d348_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1759 A0 0 F 2 d348_l2 = true := checkDesubChildren_cons_of d351_ok d348_l3_ok
private def d352 : DesubTree := (DR 0)
private theorem d352_ok : checkDesubTree certSigmaS1Tbl lst_1759 (A0.setP 0 1) d352 = true := rfl
private def d348_l1 : List DesubTree := d352 :: d348_l2
private theorem d348_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1759 A0 0 F 1 d348_l1 = true := checkDesubChildren_cons_of d352_ok d348_l2_ok
private def d353 : DesubTree := (DR 0)
private theorem d353_ok : checkDesubTree certSigmaS1Tbl lst_1759 (A0.setP 0 0) d353 = true := rfl
private def d348_l0 : List DesubTree := d353 :: d348_l1
private theorem d348_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1759 A0 0 F 0 d348_l0 = true := checkDesubChildren_cons_of d353_ok d348_l1_ok
private def d348 : DesubTree := BP 0 d348_l0
private theorem d348_ok : checkDesubTree certSigmaS1Tbl lst_1759 A0 d348 = true := checkDesubTree_branchP_of rfl d348_l0_ok
private def t354 : ShortTree := (SN none (SN (some (DF 5)) (PL 5 2) (PL 4 1)) (PL 4 1))
private theorem t354_ok : checkShortTree certSigmaS1Tbl st_1759 1 T [] t354 = true := rfl
private theorem st_1759_ok : ∃ st mv, certSigmaS1Tbl.get 1759 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1759) (mv := MF 1 T (LD d348) t354) rfl (checkSigmaMove_freeze_of rfl d348_ok t354_ok)

private def st_1760 : SState := (SS [(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T]] [] [F])] 1)
private def h357 : HereWit := (DF 4)
private theorem h357_ok : checkHereWit certSigmaS1Tbl st_1760 1 [F] h357 = true := rfl
private def t358 : ShortTree := (PR 1 2)
private theorem t358_ok : checkShortTree certSigmaS1Tbl st_1760 1 F [F,F] t358 = true := rfl
private def h360 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3),(DR 0),(DR 0),(DR 3)]))
private theorem h360_ok : checkHereWit certSigmaS1Tbl st_1760 1 [T,F] h360 = true := rfl
private def t361 : ShortTree := (PR 4 1)
private theorem t361_ok : checkShortTree certSigmaS1Tbl st_1760 1 F [F,T,F] t361 = true := rfl
private def h363 : HereWit := (DF 1)
private theorem h363_ok : checkHereWit certSigmaS1Tbl st_1760 1 [T,T,F] h363 = true := rfl
private def h365 : HereWit := (DF 4)
private theorem h365_ok : checkHereWit certSigmaS1Tbl st_1760 1 [F,T,T,F] h365 = true := rfl
private def t366 : ShortTree := (SN (some (DF 4)) PF (SN (some (HS (SW 2083 0 2 0 0 [3,0,1,2,4,5,7,6]))) (SN (some (DF 1)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SL (DF 4)) PF) PF))) PF) (SN (some (DF 1)) (SN (some (DF 4)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 4)) PF (SL (HS (SW 2084 0 2 0 0 [3,0,1,2,4,5,7,6])))) PF) PF)) PF)))
private theorem t366_ok : checkShortTree certSigmaS1Tbl st_1760 1 F [F,F,T,T,F] t366 = true := rfl
private def t367 : ShortTree := (PR 4 1)
private theorem t367_ok : checkShortTree certSigmaS1Tbl st_1760 1 F [T,F,T,T,F] t367 = true := rfl
private def t364 : ShortTree := SN (some h365) t366 t367
private theorem t364_ok : checkShortTree certSigmaS1Tbl st_1760 1 F [F,T,T,F] t364 = true := checkShortTree_node_of h365_ok t366_ok t367_ok
private def t368 : ShortTree := PF
private theorem t368_ok : checkShortTree certSigmaS1Tbl st_1760 1 F [T,T,T,F] t368 = true := rfl
private def t362 : ShortTree := SN (some h363) t364 t368
private theorem t362_ok : checkShortTree certSigmaS1Tbl st_1760 1 F [T,T,F] t362 = true := checkShortTree_node_of h363_ok t364_ok t368_ok
private def t359 : ShortTree := SN (some h360) t361 t362
private theorem t359_ok : checkShortTree certSigmaS1Tbl st_1760 1 F [T,F] t359 = true := checkShortTree_node_of h360_ok t361_ok t362_ok
private def t356 : ShortTree := SN (some h357) t358 t359
private theorem t356_ok : checkShortTree certSigmaS1Tbl st_1760 1 F [F] t356 = true := checkShortTree_node_of h357_ok t358_ok t359_ok
private def t369 : ShortTree := (PR 4 1)
private theorem t369_ok : checkShortTree certSigmaS1Tbl st_1760 1 F [T] t369 = true := rfl
private def t355 : ShortTree := SN none t356 t369
private theorem t355_ok : checkShortTree certSigmaS1Tbl st_1760 1 F [] t355 = true := checkShortTree_node_of rfl t356_ok t369_ok
private theorem st_1760_ok : ∃ st mv, certSigmaS1Tbl.get 1760 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1760) (mv := MF 1 F (LS (SW 2082 1 0 2 0 [4,3,5,1,0,2,7,6,8])) t355) rfl (checkSigmaMove_freeze_of rfl rfl t355_ok)

private def st_1761 : SState := (SS [(SF [0,0] [[T,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T,T]] [] [F])] 1)
private def lst_1761 : SState := ⟨st_1761.frags, setBit4 st_1761.lmask 1⟩
private def d370_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d370_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1761 A0 0 F 6 d370_tl = true := rfl
private def d371 : DesubTree := (BS 1 [(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d371_ok : checkDesubTree certSigmaS1Tbl lst_1761 (A0.setP 0 5) d371 = true := rfl
private def d370_l5 : List DesubTree := d371 :: d370_tl
private theorem d370_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1761 A0 0 F 5 d370_l5 = true := checkDesubChildren_cons_of d371_ok d370_tl_ok
private def d372 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d372_ok : checkDesubTree certSigmaS1Tbl lst_1761 (A0.setP 0 4) d372 = true := rfl
private def d370_l4 : List DesubTree := d372 :: d370_l5
private theorem d370_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1761 A0 0 F 4 d370_l4 = true := checkDesubChildren_cons_of d372_ok d370_l5_ok
private def d373 : DesubTree := (BS 1 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d373_ok : checkDesubTree certSigmaS1Tbl lst_1761 (A0.setP 0 3) d373 = true := rfl
private def d370_l3 : List DesubTree := d373 :: d370_l4
private theorem d370_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1761 A0 0 F 3 d370_l3 = true := checkDesubChildren_cons_of d373_ok d370_l4_ok
private def d374 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d374_ok : checkDesubTree certSigmaS1Tbl lst_1761 (A0.setP 0 2) d374 = true := rfl
private def d370_l2 : List DesubTree := d374 :: d370_l3
private theorem d370_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1761 A0 0 F 2 d370_l2 = true := checkDesubChildren_cons_of d374_ok d370_l3_ok
private def d375 : DesubTree := (DR 0)
private theorem d375_ok : checkDesubTree certSigmaS1Tbl lst_1761 (A0.setP 0 1) d375 = true := rfl
private def d370_l1 : List DesubTree := d375 :: d370_l2
private theorem d370_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1761 A0 0 F 1 d370_l1 = true := checkDesubChildren_cons_of d375_ok d370_l2_ok
private def d376 : DesubTree := (DR 0)
private theorem d376_ok : checkDesubTree certSigmaS1Tbl lst_1761 (A0.setP 0 0) d376 = true := rfl
private def d370_l0 : List DesubTree := d376 :: d370_l1
private theorem d370_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1761 A0 0 F 0 d370_l0 = true := checkDesubChildren_cons_of d376_ok d370_l1_ok
private def d370 : DesubTree := BP 0 d370_l0
private theorem d370_ok : checkDesubTree certSigmaS1Tbl lst_1761 A0 d370 = true := checkDesubTree_branchP_of rfl d370_l0_ok
private def t377 : ShortTree := (SN none (SN (some (DF 5)) (PL 5 2) (PL 4 1)) (PL 4 1))
private theorem t377_ok : checkShortTree certSigmaS1Tbl st_1761 1 T [] t377 = true := rfl
private theorem st_1761_ok : ∃ st mv, certSigmaS1Tbl.get 1761 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1761) (mv := MF 1 T (LD d370) t377) rfl (checkSigmaMove_freeze_of rfl d370_ok t377_ok)

private def st_1762 : SState := (SS [(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T,T,F,F,T]] [] [F])] 1)
private def lst_1762 : SState := ⟨st_1762.frags, setBit4 st_1762.lmask 1⟩
private def d378_tl : List DesubTree := [(BS 1 [(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d378_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1762 A0 0 F 5 d378_tl = true := rfl
private def d379 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d379_ok : checkDesubTree certSigmaS1Tbl lst_1762 (A0.setP 0 4) d379 = true := rfl
private def d378_l4 : List DesubTree := d379 :: d378_tl
private theorem d378_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1762 A0 0 F 4 d378_l4 = true := checkDesubChildren_cons_of d379_ok d378_tl_ok
private def d380 : DesubTree := (BS 1 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d380_ok : checkDesubTree certSigmaS1Tbl lst_1762 (A0.setP 0 3) d380 = true := rfl
private def d378_l3 : List DesubTree := d380 :: d378_l4
private theorem d378_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1762 A0 0 F 3 d378_l3 = true := checkDesubChildren_cons_of d380_ok d378_l4_ok
private def d381_tl : List DesubTree := [(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0)]
private theorem d381_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1762 (A0.setP 0 2) 1 T 5 d381_tl = true := rfl
private def d382 : DesubTree := (BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3)])
private theorem d382_ok : checkDesubTree certSigmaS1Tbl lst_1762 ((A0.setP 0 2).setS 1 4) d382 = true := rfl
private def d381_l4 : List DesubTree := d382 :: d381_tl
private theorem d381_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1762 (A0.setP 0 2) 1 T 4 d381_l4 = true := checkDesubChildren_cons_of d382_ok d381_tl_ok
private def d383 : DesubTree := (DG 1 0)
private theorem d383_ok : checkDesubTree certSigmaS1Tbl lst_1762 ((A0.setP 0 2).setS 1 3) d383 = true := rfl
private def d381_l3 : List DesubTree := d383 :: d381_l4
private theorem d381_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1762 (A0.setP 0 2) 1 T 3 d381_l3 = true := checkDesubChildren_cons_of d383_ok d381_l4_ok
private def d384 : DesubTree := (DG 1 0)
private theorem d384_ok : checkDesubTree certSigmaS1Tbl lst_1762 ((A0.setP 0 2).setS 1 2) d384 = true := rfl
private def d381_l2 : List DesubTree := d384 :: d381_l3
private theorem d381_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1762 (A0.setP 0 2) 1 T 2 d381_l2 = true := checkDesubChildren_cons_of d384_ok d381_l3_ok
private def d385 : DesubTree := (DG 1 0)
private theorem d385_ok : checkDesubTree certSigmaS1Tbl lst_1762 ((A0.setP 0 2).setS 1 1) d385 = true := rfl
private def d381_l1 : List DesubTree := d385 :: d381_l2
private theorem d381_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1762 (A0.setP 0 2) 1 T 1 d381_l1 = true := checkDesubChildren_cons_of d385_ok d381_l2_ok
private def d386 : DesubTree := (DG 1 0)
private theorem d386_ok : checkDesubTree certSigmaS1Tbl lst_1762 ((A0.setP 0 2).setS 1 0) d386 = true := rfl
private def d381_l0 : List DesubTree := d386 :: d381_l1
private theorem d381_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1762 (A0.setP 0 2) 1 T 0 d381_l0 = true := checkDesubChildren_cons_of d386_ok d381_l1_ok
private def d381 : DesubTree := BS 1 d381_l0
private theorem d381_ok : checkDesubTree certSigmaS1Tbl lst_1762 (A0.setP 0 2) d381 = true := checkDesubTree_branchS_of rfl d381_l0_ok
private def d378_l2 : List DesubTree := d381 :: d378_l3
private theorem d378_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1762 A0 0 F 2 d378_l2 = true := checkDesubChildren_cons_of d381_ok d378_l3_ok
private def d387 : DesubTree := (DR 0)
private theorem d387_ok : checkDesubTree certSigmaS1Tbl lst_1762 (A0.setP 0 1) d387 = true := rfl
private def d378_l1 : List DesubTree := d387 :: d378_l2
private theorem d378_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1762 A0 0 F 1 d378_l1 = true := checkDesubChildren_cons_of d387_ok d378_l2_ok
private def d388 : DesubTree := (DR 0)
private theorem d388_ok : checkDesubTree certSigmaS1Tbl lst_1762 (A0.setP 0 0) d388 = true := rfl
private def d378_l0 : List DesubTree := d388 :: d378_l1
private theorem d378_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1762 A0 0 F 0 d378_l0 = true := checkDesubChildren_cons_of d388_ok d378_l1_ok
private def d378 : DesubTree := BP 0 d378_l0
private theorem d378_ok : checkDesubTree certSigmaS1Tbl lst_1762 A0 d378 = true := checkDesubTree_branchP_of rfl d378_l0_ok
private def t390 : ShortTree := (SN (some (DF 4)) (PL 4 1) (SN (some (DF 1)) (PL 1 1) (SN (some (DF 4)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3),(DR 3),(DR 3),(DR 0),(DR 0),(DR 3)]))) (SN (some (DF 1)) PF (SN (some (DF 4)) (PL 4 1) (PL 5 2))) PF) PF)))
private theorem t390_ok : checkShortTree certSigmaS1Tbl st_1762 1 T [F] t390 = true := rfl
private def h392 : HereWit := (DF 4)
private theorem h392_ok : checkHereWit certSigmaS1Tbl st_1762 1 [T] h392 = true := rfl
private def h394 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3),(DR 0),(DR 0),(DR 3)]))
private theorem h394_ok : checkHereWit certSigmaS1Tbl st_1762 1 [T,F] h394 = true := rfl
private def t395 : ShortTree := (SN (some (DF 1)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 5 2) (PL 4 1)) (PL 4 1)))
private theorem t395_ok : checkShortTree certSigmaS1Tbl st_1762 1 T [T,F,F] t395 = true := rfl
private def t396 : ShortTree := (PL 1 1)
private theorem t396_ok : checkShortTree certSigmaS1Tbl st_1762 1 T [T,F,T] t396 = true := rfl
private def t393 : ShortTree := SN (some h394) t395 t396
private theorem t393_ok : checkShortTree certSigmaS1Tbl st_1762 1 T [T,F] t393 = true := checkShortTree_node_of h394_ok t395_ok t396_ok
private def t397 : ShortTree := (PL 1 1)
private theorem t397_ok : checkShortTree certSigmaS1Tbl st_1762 1 T [T,T] t397 = true := rfl
private def t391 : ShortTree := SN (some h392) t393 t397
private theorem t391_ok : checkShortTree certSigmaS1Tbl st_1762 1 T [T] t391 = true := checkShortTree_node_of h392_ok t393_ok t397_ok
private def t389 : ShortTree := SN none t390 t391
private theorem t389_ok : checkShortTree certSigmaS1Tbl st_1762 1 T [] t389 = true := checkShortTree_node_of rfl t390_ok t391_ok
private theorem st_1762_ok : ∃ st mv, certSigmaS1Tbl.get 1762 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1762) (mv := MF 1 T (LD d378) t389) rfl (checkSigmaMove_freeze_of rfl d378_ok t389_ok)

private def st_1763 : SState := (SS [(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T,T,F,F,T,T]] [] [F])] 1)
private def lst_1763 : SState := ⟨st_1763.frags, setBit4 st_1763.lmask 1⟩
private def d398_tl : List DesubTree := [(BS 1 [(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d398_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1763 A0 0 F 5 d398_tl = true := rfl
private def d399 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d399_ok : checkDesubTree certSigmaS1Tbl lst_1763 (A0.setP 0 4) d399 = true := rfl
private def d398_l4 : List DesubTree := d399 :: d398_tl
private theorem d398_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1763 A0 0 F 4 d398_l4 = true := checkDesubChildren_cons_of d399_ok d398_tl_ok
private def d400 : DesubTree := (BS 1 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d400_ok : checkDesubTree certSigmaS1Tbl lst_1763 (A0.setP 0 3) d400 = true := rfl
private def d398_l3 : List DesubTree := d400 :: d398_l4
private theorem d398_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1763 A0 0 F 3 d398_l3 = true := checkDesubChildren_cons_of d400_ok d398_l4_ok
private def d401 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d401_ok : checkDesubTree certSigmaS1Tbl lst_1763 (A0.setP 0 2) d401 = true := rfl
private def d398_l2 : List DesubTree := d401 :: d398_l3
private theorem d398_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1763 A0 0 F 2 d398_l2 = true := checkDesubChildren_cons_of d401_ok d398_l3_ok
private def d402 : DesubTree := (DR 0)
private theorem d402_ok : checkDesubTree certSigmaS1Tbl lst_1763 (A0.setP 0 1) d402 = true := rfl
private def d398_l1 : List DesubTree := d402 :: d398_l2
private theorem d398_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1763 A0 0 F 1 d398_l1 = true := checkDesubChildren_cons_of d402_ok d398_l2_ok
private def d403 : DesubTree := (DR 0)
private theorem d403_ok : checkDesubTree certSigmaS1Tbl lst_1763 (A0.setP 0 0) d403 = true := rfl
private def d398_l0 : List DesubTree := d403 :: d398_l1
private theorem d398_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1763 A0 0 F 0 d398_l0 = true := checkDesubChildren_cons_of d403_ok d398_l1_ok
private def d398 : DesubTree := BP 0 d398_l0
private theorem d398_ok : checkDesubTree certSigmaS1Tbl lst_1763 A0 d398 = true := checkDesubTree_branchP_of rfl d398_l0_ok
private def t404 : ShortTree := (SN none (SN (some (DF 5)) (PL 5 2) (PL 4 1)) (PL 4 1))
private theorem t404_ok : checkShortTree certSigmaS1Tbl st_1763 1 T [] t404 = true := rfl
private theorem st_1763_ok : ∃ st mv, certSigmaS1Tbl.get 1763 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1763) (mv := MF 1 T (LD d398) t404) rfl (checkSigmaMove_freeze_of rfl d398_ok t404_ok)

private def st_1764 : SState := (SS [(SF [0,0] [[T,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,T,F,F,T]] [] [F])] 1)
private def lst_1764 : SState := ⟨st_1764.frags, setBit4 st_1764.lmask 1⟩
private def d405_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d405_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1764 A0 0 F 6 d405_tl = true := rfl
private def d406 : DesubTree := (BS 1 [(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d406_ok : checkDesubTree certSigmaS1Tbl lst_1764 (A0.setP 0 5) d406 = true := rfl
private def d405_l5 : List DesubTree := d406 :: d405_tl
private theorem d405_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1764 A0 0 F 5 d405_l5 = true := checkDesubChildren_cons_of d406_ok d405_tl_ok
private def d407 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d407_ok : checkDesubTree certSigmaS1Tbl lst_1764 (A0.setP 0 4) d407 = true := rfl
private def d405_l4 : List DesubTree := d407 :: d405_l5
private theorem d405_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1764 A0 0 F 4 d405_l4 = true := checkDesubChildren_cons_of d407_ok d405_l5_ok
private def d408 : DesubTree := (BS 1 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d408_ok : checkDesubTree certSigmaS1Tbl lst_1764 (A0.setP 0 3) d408 = true := rfl
private def d405_l3 : List DesubTree := d408 :: d405_l4
private theorem d405_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1764 A0 0 F 3 d405_l3 = true := checkDesubChildren_cons_of d408_ok d405_l4_ok
private def d409 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d409_ok : checkDesubTree certSigmaS1Tbl lst_1764 (A0.setP 0 2) d409 = true := rfl
private def d405_l2 : List DesubTree := d409 :: d405_l3
private theorem d405_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1764 A0 0 F 2 d405_l2 = true := checkDesubChildren_cons_of d409_ok d405_l3_ok
private def d410 : DesubTree := (DR 0)
private theorem d410_ok : checkDesubTree certSigmaS1Tbl lst_1764 (A0.setP 0 1) d410 = true := rfl
private def d405_l1 : List DesubTree := d410 :: d405_l2
private theorem d405_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1764 A0 0 F 1 d405_l1 = true := checkDesubChildren_cons_of d410_ok d405_l2_ok
private def d411 : DesubTree := (DR 0)
private theorem d411_ok : checkDesubTree certSigmaS1Tbl lst_1764 (A0.setP 0 0) d411 = true := rfl
private def d405_l0 : List DesubTree := d411 :: d405_l1
private theorem d405_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1764 A0 0 F 0 d405_l0 = true := checkDesubChildren_cons_of d411_ok d405_l1_ok
private def d405 : DesubTree := BP 0 d405_l0
private theorem d405_ok : checkDesubTree certSigmaS1Tbl lst_1764 A0 d405 = true := checkDesubTree_branchP_of rfl d405_l0_ok
private def t412 : ShortTree := (SN none (SN (some (DF 5)) (PL 5 2) (PL 4 1)) (PL 4 1))
private theorem t412_ok : checkShortTree certSigmaS1Tbl st_1764 1 T [] t412 = true := rfl
private theorem st_1764_ok : ∃ st mv, certSigmaS1Tbl.get 1764 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1764) (mv := MF 1 T (LD d405) t412) rfl (checkSigmaMove_freeze_of rfl d405_ok t412_ok)

private def st_1765 : SState := (SS [(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,T,F,F,T,F,F,T]] [] [F])] 1)
private def lst_1765 : SState := ⟨st_1765.frags, setBit4 st_1765.lmask 1⟩
private def d413_tl : List DesubTree := [(BS 1 [(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0),(BS 1 [(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d413_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1765 A0 0 F 5 d413_tl = true := rfl
private def d414 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d414_ok : checkDesubTree certSigmaS1Tbl lst_1765 (A0.setP 0 4) d414 = true := rfl
private def d413_l4 : List DesubTree := d414 :: d413_tl
private theorem d413_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1765 A0 0 F 4 d413_l4 = true := checkDesubChildren_cons_of d414_ok d413_tl_ok
private def d415 : DesubTree := (BS 1 [(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d415_ok : checkDesubTree certSigmaS1Tbl lst_1765 (A0.setP 0 3) d415 = true := rfl
private def d413_l3 : List DesubTree := d415 :: d413_l4
private theorem d413_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1765 A0 0 F 3 d413_l3 = true := checkDesubChildren_cons_of d415_ok d413_l4_ok
private def d416 : DesubTree := (BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3)]),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DR 3),(DG 4 0),(DR 3),(DR 3),(DG 4 0),(DG 4 0),(DR 3)]),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d416_ok : checkDesubTree certSigmaS1Tbl lst_1765 (A0.setP 0 2) d416 = true := rfl
private def d413_l2 : List DesubTree := d416 :: d413_l3
private theorem d413_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1765 A0 0 F 2 d413_l2 = true := checkDesubChildren_cons_of d416_ok d413_l3_ok
private def d417 : DesubTree := (DR 0)
private theorem d417_ok : checkDesubTree certSigmaS1Tbl lst_1765 (A0.setP 0 1) d417 = true := rfl
private def d413_l1 : List DesubTree := d417 :: d413_l2
private theorem d413_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1765 A0 0 F 1 d413_l1 = true := checkDesubChildren_cons_of d417_ok d413_l2_ok
private def d418 : DesubTree := (DR 0)
private theorem d418_ok : checkDesubTree certSigmaS1Tbl lst_1765 (A0.setP 0 0) d418 = true := rfl
private def d413_l0 : List DesubTree := d418 :: d413_l1
private theorem d413_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1765 A0 0 F 0 d413_l0 = true := checkDesubChildren_cons_of d418_ok d413_l1_ok
private def d413 : DesubTree := BP 0 d413_l0
private theorem d413_ok : checkDesubTree certSigmaS1Tbl lst_1765 A0 d413 = true := checkDesubTree_branchP_of rfl d413_l0_ok
private def t420 : ShortTree := (SN (some (DF 4)) (PL 4 1) (SN (some (DF 1)) (PL 1 1) (SN (some (DF 4)) (SN (some (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3),(DR 3),(DR 3),(DR 0),(DR 0),(DR 3)]))) (SN (some (DF 1)) PF (SN (some (DF 4)) (SN (some (DF 1)) (PL 1 1) (PL 5 2)) (PL 4 1))) PF) PF)))
private theorem t420_ok : checkShortTree certSigmaS1Tbl st_1765 1 T [F] t420 = true := rfl
private def t421 : ShortTree := (PL 4 1)
private theorem t421_ok : checkShortTree certSigmaS1Tbl st_1765 1 T [T] t421 = true := rfl
private def t419 : ShortTree := SN none t420 t421
private theorem t419_ok : checkShortTree certSigmaS1Tbl st_1765 1 T [] t419 = true := checkShortTree_node_of rfl t420_ok t421_ok
private theorem st_1765_ok : ∃ st mv, certSigmaS1Tbl.get 1765 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1765) (mv := MF 1 T (LD d413) t419) rfl (checkSigmaMove_freeze_of rfl d413_ok t419_ok)

private def st_1766 : SState := (SS [(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F])] 1)
private def t423 : ShortTree := (PL 4 1)
private theorem t423_ok : checkShortTree certSigmaS1Tbl st_1766 1 T [F] t423 = true := rfl
private def h425 : HereWit := (DF 4)
private theorem h425_ok : checkHereWit certSigmaS1Tbl st_1766 1 [T] h425 = true := rfl
private def h427 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3),(BS 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 1 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 3),(DR 0),(DR 0),(DR 3)]))
private theorem h427_ok : checkHereWit certSigmaS1Tbl st_1766 1 [T,F] h427 = true := rfl
private def t428 : ShortTree := (SN (some (DF 1)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 1) (SN (some (DF 1)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 1)) PF (SN (some (DF 1)) (PL 1 1) (SN (some (DF 4)) (SL (HS (SW 2086 0 2 0 0 [3,1,0,2,4,5,6,7]))) PF))) PF) PF))) (PL 4 1)))
private theorem t428_ok : checkShortTree certSigmaS1Tbl st_1766 1 T [T,F,F] t428 = true := rfl
private def t429 : ShortTree := (PL 1 1)
private theorem t429_ok : checkShortTree certSigmaS1Tbl st_1766 1 T [T,F,T] t429 = true := rfl
private def t426 : ShortTree := SN (some h427) t428 t429
private theorem t426_ok : checkShortTree certSigmaS1Tbl st_1766 1 T [T,F] t426 = true := checkShortTree_node_of h427_ok t428_ok t429_ok
private def t430 : ShortTree := (PL 1 1)
private theorem t430_ok : checkShortTree certSigmaS1Tbl st_1766 1 T [T,T] t430 = true := rfl
private def t424 : ShortTree := SN (some h425) t426 t430
private theorem t424_ok : checkShortTree certSigmaS1Tbl st_1766 1 T [T] t424 = true := checkShortTree_node_of h425_ok t426_ok t430_ok
private def t422 : ShortTree := SN none t423 t424
private theorem t422_ok : checkShortTree certSigmaS1Tbl st_1766 1 T [] t422 = true := checkShortTree_node_of rfl t423_ok t424_ok
private theorem st_1766_ok : ∃ st mv, certSigmaS1Tbl.get 1766 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1766) (mv := MF 1 T (LS (SW 2085 1 0 2 0 [4,3,5,1,0,2,7,6,8])) t422) rfl (checkSigmaMove_freeze_of rfl rfl t422_ok)

private def st_1767 : SState := (SS [(SF [0] [] [F,T] [F,F,T]),(SF [0,0] [[F,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [F,T] [F,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [F,T] [T,F,T])] 1)
private def t432 : ShortTree := (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (PL 4 0) (SN (some (HS (SW 1768 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (PL 2 1)) (PL 2 1))) PF) PF)))
private theorem t432_ok : checkShortTree certSigmaS1Tbl st_1767 1 T [F] t432 = true := rfl
private def t433 : ShortTree := (SN (some (HS (SW 1769 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (HS (SW 1770 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 2)) (PL 2 1) (PL 6 1)) (PL 6 1))) (PL 4 0)) (PL 4 0))
private theorem t433_ok : checkShortTree certSigmaS1Tbl st_1767 1 T [T] t433 = true := rfl
private def t431 : ShortTree := SN none t432 t433
private theorem t431_ok : checkShortTree certSigmaS1Tbl st_1767 1 T [] t431 = true := checkShortTree_node_of rfl t432_ok t433_ok
private theorem st_1767_ok : ∃ st mv, certSigmaS1Tbl.get 1767 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1767) (mv := MF 1 T (LD (BP 0 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0)])) t431) rfl (checkSigmaMove_freeze_of rfl rfl t431_ok)

private def sl8 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PL 1 0) (SN (some (DF 0)) (PL 0 0) (PL 3 1))) (PL 1 0))),
  (MF 0 F (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 F (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS1Tbl 1768 sl8 = true := rfl

private def sl9 : List SigmaMove := [
  (MF 1 T (LD (BP 0 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (SN (some (DF 2)) (PL 2 1) (PL 4 0)) (PL 4 0))),
  (MF 1 T (LD (BP 0 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (SN (some (DF 2)) (PL 2 1) (PL 6 1)) (PL 6 1)))
]
private theorem sl9_ok : checkSigmaMoveSlice certSigmaS1Tbl 1771 sl9 = true := rfl

private def st_1773 : SState := (SS [(SF [0] [] [T,F,F,T] [F,T,F,F,T]),(SF [0,0] [[F,T,F,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T] [F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T] [T,T,F,F,T])] 1)
private def t434 : ShortTree := (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (PL 2 1)) (PL 2 1))) PF) PF))) (SN (some (DF 4)) (SN (some (HS (SW 1774 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) (PL 2 1) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0)))
private theorem t434_ok : checkShortTree certSigmaS1Tbl st_1773 1 T [] t434 = true := rfl
private theorem st_1773_ok : ∃ st mv, certSigmaS1Tbl.get 1773 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1773) (mv := MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])) t434) rfl (checkSigmaMove_freeze_of rfl rfl t434_ok)

private def sl10 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 2 1) (PL 1 0)) (PL 1 0)))),
  (MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 2)) (PL 2 1) (PL 4 0)) (PL 4 0)))
]
private theorem sl10_ok : checkSigmaMoveSlice certSigmaS1Tbl 1774 sl10 = true := rfl

private def st_1776 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T]] [] [F])] 1)
private def h437 : HereWit := (DF 1)
private theorem h437_ok : checkHereWit certSigmaS1Tbl st_1776 1 [F] h437 = true := rfl
private def t438 : ShortTree := (PR 1 0)
private theorem t438_ok : checkShortTree certSigmaS1Tbl st_1776 1 F [F,F] t438 = true := rfl
private def h440 : HereWit := (DF 1)
private theorem h440_ok : checkHereWit certSigmaS1Tbl st_1776 1 [T,F] h440 = true := rfl
private def t441 : ShortTree := (PR 1 0)
private theorem t441_ok : checkShortTree certSigmaS1Tbl st_1776 1 F [F,T,F] t441 = true := rfl
private def h443 : HereWit := (DF 1)
private theorem h443_ok : checkHereWit certSigmaS1Tbl st_1776 1 [T,T,F] h443 = true := rfl
private def h445 : HereWit := (DF 1)
private theorem h445_ok : checkHereWit certSigmaS1Tbl st_1776 1 [F,T,T,F] h445 = true := rfl
private def t446 : ShortTree := (SN (some (DF 1)) PF (SN (some (HS (SW 2088 0 2 0 0 [0,1,3,2,4,6,5]))) (SN (some (DF 1)) (SN (some (DF 1)) PF (SN (some (DF 1)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SL (DF 1)) PF) PF))) PF) (SN (some (DF 1)) (SN (some (DF 1)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 1)) PF (SL (HS (SW 2089 0 2 0 0 [0,1,3,2,4,6,5])))) PF) PF)) PF)))
private theorem t446_ok : checkShortTree certSigmaS1Tbl st_1776 1 F [F,F,T,T,F] t446 = true := rfl
private def t447 : ShortTree := (PR 1 0)
private theorem t447_ok : checkShortTree certSigmaS1Tbl st_1776 1 F [T,F,T,T,F] t447 = true := rfl
private def t444 : ShortTree := SN (some h445) t446 t447
private theorem t444_ok : checkShortTree certSigmaS1Tbl st_1776 1 F [F,T,T,F] t444 = true := checkShortTree_node_of h445_ok t446_ok t447_ok
private def t448 : ShortTree := PF
private theorem t448_ok : checkShortTree certSigmaS1Tbl st_1776 1 F [T,T,T,F] t448 = true := rfl
private def t442 : ShortTree := SN (some h443) t444 t448
private theorem t442_ok : checkShortTree certSigmaS1Tbl st_1776 1 F [T,T,F] t442 = true := checkShortTree_node_of h443_ok t444_ok t448_ok
private def t439 : ShortTree := SN (some h440) t441 t442
private theorem t439_ok : checkShortTree certSigmaS1Tbl st_1776 1 F [T,F] t439 = true := checkShortTree_node_of h440_ok t441_ok t442_ok
private def t436 : ShortTree := SN (some h437) t438 t439
private theorem t436_ok : checkShortTree certSigmaS1Tbl st_1776 1 F [F] t436 = true := checkShortTree_node_of h437_ok t438_ok t439_ok
private def t449 : ShortTree := (PR 1 0)
private theorem t449_ok : checkShortTree certSigmaS1Tbl st_1776 1 F [T] t449 = true := rfl
private def t435 : ShortTree := SN none t436 t449
private theorem t435_ok : checkShortTree certSigmaS1Tbl st_1776 1 F [] t435 = true := checkShortTree_node_of rfl t436_ok t449_ok
private theorem st_1776_ok : ∃ st mv, certSigmaS1Tbl.get 1776 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1776) (mv := MF 1 F (LS (SW 2087 1 0 2 0 [1,3,2,4,0,5,7,6,8])) t435) rfl (checkSigmaMove_freeze_of rfl rfl t435_ok)

private def st_1777 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F])] 0)
private def t450 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (HS (SW 2091 1 0 0 0 [1,0,3,2,4]))) PF))) PF) PF))) (PL 2 1))) (PL 0 0)) (PL 0 0)))
private theorem t450_ok : checkShortTree certSigmaS1Tbl st_1777 0 T [] t450 = true := rfl
private theorem st_1777_ok : ∃ st mv, certSigmaS1Tbl.get 1777 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1777) (mv := MF 0 T (LS (SW 2090 0 1 0 0 [0,1,2,3,4,5,6,7])) t450) rfl (checkSigmaMove_freeze_of rfl rfl t450_ok)

private def sl11 : List SigmaMove := [
  (MF 1 T (LD (BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 2)) (PL 2 1) (PL 4 0)) (PL 4 0)))
]
private theorem sl11_ok : checkSigmaMoveSlice certSigmaS1Tbl 1778 sl11 = true := rfl

private def st_1779 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T] [F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T] [F,T,F,F,T,F,T,T,F,F,T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T,T,F,F,T]] [] [F])] 1)
private def t452 : ShortTree := (SN (some (DF 1)) (PL 1 0) (SN (some (DF 1)) (PL 1 0) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 1)) PF (SN (some (DF 1)) (PL 1 0) (PL 4 2))) PF) PF)))
private theorem t452_ok : checkShortTree certSigmaS1Tbl st_1779 1 T [F] t452 = true := rfl
private def t453 : ShortTree := (SN (some (DF 1)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 1)) PF (SN (some (DF 1)) (SN (some (DF 1)) (PL 4 2) (PL 1 0)) (PL 1 0))) (PL 1 0)) (PL 1 0))
private theorem t453_ok : checkShortTree certSigmaS1Tbl st_1779 1 T [T] t453 = true := rfl
private def t451 : ShortTree := SN none t452 t453
private theorem t451_ok : checkShortTree certSigmaS1Tbl st_1779 1 T [] t451 = true := checkShortTree_node_of rfl t452_ok t453_ok
private theorem st_1779_ok : ∃ st mv, certSigmaS1Tbl.get 1779 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1779) (mv := MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DL 1),(DL 1),(DL 1),(DL 1),(DG 2 1),(DL 1),(DL 1),(DG 2 1),(DL 1),(DL 1),(DL 1)]),(DR 0),(DR 0),(DR 0),(DR 0)])) t451) rfl (checkSigmaMove_freeze_of rfl rfl t451_ok)

private def sl12 : List SigmaMove := [
  (MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 2)) (PL 2 1) (PL 4 0)) (PL 4 0))),
  (MF 1 T (LD (BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 2)) (PL 2 1) (PL 4 0)) (PL 4 0)))
]
private theorem sl12_ok : checkSigmaMoveSlice certSigmaS1Tbl 1780 sl12 = true := rfl

private def st_1782 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T] [F,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T] [F,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F,T])] 1)
private def t454 : ShortTree := (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (PL 2 1)) (PL 2 1))) PF) PF))) (PL 6 1))
private theorem t454_ok : checkShortTree certSigmaS1Tbl st_1782 1 T [] t454 = true := rfl
private theorem st_1782_ok : ∃ st mv, certSigmaS1Tbl.get 1782 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1782) (mv := MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])) t454) rfl (checkSigmaMove_freeze_of rfl rfl t454_ok)

private def st_1783 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T])] 1)
private def t455 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) (PL 2 1) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SL (HS (SW 1784 0 2 0 0 [4,0,2,1,3,5,6]))) PF))) PF) PF))) (PL 6 1))) (PL 4 0)) (PL 4 0)))
private theorem t455_ok : checkShortTree certSigmaS1Tbl st_1783 1 T [] t455 = true := rfl
private theorem st_1783_ok : ∃ st mv, certSigmaS1Tbl.get 1783 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1783) (mv := MF 1 T (LS (SW 2092 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t455) rfl (checkSigmaMove_freeze_of rfl rfl t455_ok)

private def sl13 : List SigmaMove := [
  (MF 0 T (LS (SW 2093 0 1 0 0 [0,1,2,3,4,5,6])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 2 1) (PL 3 1))) (PL 0 0)) (PL 0 0))))
]
private theorem sl13_ok : checkSigmaMoveSlice certSigmaS1Tbl 1784 sl13 = true := rfl

private def st_1785 : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [0,3,0] [[T],[F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [1,3,1] [[T],[F]] [] [T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,3,2] [[F],[F]] [] [F])] 3)
private def h458 : HereWit := (DF 8)
private theorem h458_ok : checkHereWit certSigmaS1Tbl st_1785 2 [F] h458 = true := rfl
private def t459 : ShortTree := (PL 8 2)
private theorem t459_ok : checkShortTree certSigmaS1Tbl st_1785 2 T [F,F] t459 = true := rfl
private def h461 : HereWit := (DF 1)
private theorem h461_ok : checkHereWit certSigmaS1Tbl st_1785 2 [F,T] h461 = true := rfl
private def t462 : ShortTree := (PL 1 1)
private theorem t462_ok : checkShortTree certSigmaS1Tbl st_1785 2 T [F,T,F] t462 = true := rfl
private def h464 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6),(DR 6),(DR 0),(DR 0),(DR 6)]))
private theorem h464_ok : checkHereWit certSigmaS1Tbl st_1785 2 [F,T,T] h464 = true := rfl
private def h466 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6),(DR 6),(DR 0),(DR 0),(DR 6)]))
private theorem h466_ok : checkHereWit certSigmaS1Tbl st_1785 2 [F,T,T,F] h466 = true := rfl
private def t467 : ShortTree := (SN (some (DF 1)) PF (SN (some (HD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6),(DR 6),(DR 0),(DR 0),(DR 6)]))) (SN (some (DF 1)) (PL 1 1) (PL 8 2)) (PL 8 2)))
private theorem t467_ok : checkShortTree certSigmaS1Tbl st_1785 2 T [F,T,T,F,F] t467 = true := rfl
private def t468 : ShortTree := PF
private theorem t468_ok : checkShortTree certSigmaS1Tbl st_1785 2 T [F,T,T,F,T] t468 = true := rfl
private def t465 : ShortTree := SN (some h466) t467 t468
private theorem t465_ok : checkShortTree certSigmaS1Tbl st_1785 2 T [F,T,T,F] t465 = true := checkShortTree_node_of h466_ok t467_ok t468_ok
private def t469 : ShortTree := PF
private theorem t469_ok : checkShortTree certSigmaS1Tbl st_1785 2 T [F,T,T,T] t469 = true := rfl
private def t463 : ShortTree := SN (some h464) t465 t469
private theorem t463_ok : checkShortTree certSigmaS1Tbl st_1785 2 T [F,T,T] t463 = true := checkShortTree_node_of h464_ok t465_ok t469_ok
private def t460 : ShortTree := SN (some h461) t462 t463
private theorem t460_ok : checkShortTree certSigmaS1Tbl st_1785 2 T [F,T] t460 = true := checkShortTree_node_of h461_ok t462_ok t463_ok
private def t457 : ShortTree := SN (some h458) t459 t460
private theorem t457_ok : checkShortTree certSigmaS1Tbl st_1785 2 T [F] t457 = true := checkShortTree_node_of h458_ok t459_ok t460_ok
private def h471 : HereWit := (HS (SW 2750 3 0 1 0 [8,6,2,1,0,7,5,3,4]))
private theorem h471_ok : checkHereWit certSigmaS1Tbl st_1785 2 [T] h471 = true := rfl
private def h473_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,0] [[T,T,F,F]] [] [T]),(SF [0,3,0] [[T],[F]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F]] [] [T]),(SF [1,3,1] [[T],[F]] [] [T]),(SF [0] [] [T,F,F] [T,T,F,F]),(SF [1] [] [T,F,F] [T,T,F,F]),(SF [3] [] [T,F,F] [F,T,F,F])] 3)
private def d474_tl : List DesubTree := [(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DR 3),(DR 3),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 1 0),(DG 0 1),(DG 0 1),(DG 1 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 4 0),(DG 4 0),(DG 4 0),(DR 3),(DR 3),(DG 4 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 0),(DR 0),(DR 6)]
private theorem d474_tl_ok : checkDesubChildren certSigmaS1Tbl h473_st A0 0 F 3 d474_tl = true := rfl
private def d475 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d475_ok : checkDesubTree certSigmaS1Tbl h473_st (A0.setP 0 2) d475 = true := rfl
private def d474_l2 : List DesubTree := d475 :: d474_tl
private theorem d474_l2_ok : checkDesubChildren certSigmaS1Tbl h473_st A0 0 F 2 d474_l2 = true := checkDesubChildren_cons_of d475_ok d474_tl_ok
private def d476 : DesubTree := (DR 0)
private theorem d476_ok : checkDesubTree certSigmaS1Tbl h473_st (A0.setP 0 1) d476 = true := rfl
private def d474_l1 : List DesubTree := d476 :: d474_l2
private theorem d474_l1_ok : checkDesubChildren certSigmaS1Tbl h473_st A0 0 F 1 d474_l1 = true := checkDesubChildren_cons_of d476_ok d474_l2_ok
private def d477 : DesubTree := (DR 0)
private theorem d477_ok : checkDesubTree certSigmaS1Tbl h473_st (A0.setP 0 0) d477 = true := rfl
private def d474_l0 : List DesubTree := d477 :: d474_l1
private theorem d474_l0_ok : checkDesubChildren certSigmaS1Tbl h473_st A0 0 F 0 d474_l0 = true := checkDesubChildren_cons_of d477_ok d474_l1_ok
private def d474 : DesubTree := BP 0 d474_l0
private theorem d474_ok : checkDesubTree certSigmaS1Tbl h473_st A0 d474 = true := checkDesubTree_branchP_of rfl d474_l0_ok
private def h473 : HereWit := HD d474
private theorem h473_ok : checkHereWit certSigmaS1Tbl st_1785 2 [T,F] h473 = true := checkHereWit_deadDesub_of (st' := h473_st) rfl d474_ok
private def h479 : HereWit := (DF 1)
private theorem h479_ok : checkHereWit certSigmaS1Tbl st_1785 2 [T,F,F] h479 = true := rfl
private def t480 : ShortTree := PF
private theorem t480_ok : checkShortTree certSigmaS1Tbl st_1785 2 T [T,F,F,F] t480 = true := rfl
private def h482 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 0),(DR 0),(DR 6)]))
private theorem h482_ok : checkHereWit certSigmaS1Tbl st_1785 2 [T,F,F,T] h482 = true := rfl
private def h484 : HereWit := (DF 8)
private theorem h484_ok : checkHereWit certSigmaS1Tbl st_1785 2 [T,F,F,T,F] h484 = true := rfl
private def t485 : ShortTree := (PL 8 2)
private theorem t485_ok : checkShortTree certSigmaS1Tbl st_1785 2 T [T,F,F,T,F,F] t485 = true := rfl
private def h487 : HereWit := (DF 1)
private theorem h487_ok : checkHereWit certSigmaS1Tbl st_1785 2 [T,F,F,T,F,T] h487 = true := rfl
private def t488 : ShortTree := PF
private theorem t488_ok : checkShortTree certSigmaS1Tbl st_1785 2 T [T,F,F,T,F,T,F] t488 = true := rfl
private def h490 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 6),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 0),(DR 0),(DR 6)]))
private theorem h490_ok : checkHereWit certSigmaS1Tbl st_1785 2 [T,F,F,T,F,T,T] h490 = true := rfl
private def h492 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 6),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 0),(DR 0),(DR 6)]))
private theorem h492_ok : checkHereWit certSigmaS1Tbl st_1785 2 [T,F,F,T,F,T,T,F] h492 = true := rfl
private def t493 : ShortTree := (SN (some (DF 1)) PF (SN (some (DF 1)) (PL 1 1) (SN (some (HD (BS 0 [(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))) (SL (HS (SW 2095 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF)))
private theorem t493_ok : checkShortTree certSigmaS1Tbl st_1785 2 T [T,F,F,T,F,T,T,F,F] t493 = true := rfl
private def t494 : ShortTree := PF
private theorem t494_ok : checkShortTree certSigmaS1Tbl st_1785 2 T [T,F,F,T,F,T,T,F,T] t494 = true := rfl
private def t491 : ShortTree := SN (some h492) t493 t494
private theorem t491_ok : checkShortTree certSigmaS1Tbl st_1785 2 T [T,F,F,T,F,T,T,F] t491 = true := checkShortTree_node_of h492_ok t493_ok t494_ok
private def t495 : ShortTree := PF
private theorem t495_ok : checkShortTree certSigmaS1Tbl st_1785 2 T [T,F,F,T,F,T,T,T] t495 = true := rfl
private def t489 : ShortTree := SN (some h490) t491 t495
private theorem t489_ok : checkShortTree certSigmaS1Tbl st_1785 2 T [T,F,F,T,F,T,T] t489 = true := checkShortTree_node_of h490_ok t491_ok t495_ok
private def t486 : ShortTree := SN (some h487) t488 t489
private theorem t486_ok : checkShortTree certSigmaS1Tbl st_1785 2 T [T,F,F,T,F,T] t486 = true := checkShortTree_node_of h487_ok t488_ok t489_ok
private def t483 : ShortTree := SN (some h484) t485 t486
private theorem t483_ok : checkShortTree certSigmaS1Tbl st_1785 2 T [T,F,F,T,F] t483 = true := checkShortTree_node_of h484_ok t485_ok t486_ok
private def h497 : HereWit := (HD (BS 0 [(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6)]))
private theorem h497_ok : checkHereWit certSigmaS1Tbl st_1785 2 [T,F,F,T,T] h497 = true := rfl
private def h499 : HereWit := (HS (SW 2096 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h499_ok : checkHereWit certSigmaS1Tbl st_1785 2 [T,F,F,T,T,F] h499 = true := rfl
private def h501 : HereWit := (DF 1)
private theorem h501_ok : checkHereWit certSigmaS1Tbl st_1785 2 [T,F,F,T,T,F,F] h501 = true := rfl
private def t502 : ShortTree := PF
private theorem t502_ok : checkShortTree certSigmaS1Tbl st_1785 2 T [T,F,F,T,T,F,F,F] t502 = true := rfl
private def h504 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 6),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 0),(DR 0),(DR 6)]))
private theorem h504_ok : checkHereWit certSigmaS1Tbl st_1785 2 [T,F,F,T,T,F,F,T] h504 = true := rfl
private def h506 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(DR 6),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 0),(DR 0),(DR 6)]))
private theorem h506_ok : checkHereWit certSigmaS1Tbl st_1785 2 [T,F,F,T,T,F,F,T,F] h506 = true := rfl
private def t507 : ShortTree := (SN (some (DF 1)) PF (SN (some (HD (BS 0 [(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]))) (SL (DF 1)) (PL 8 2)))
private theorem t507_ok : checkShortTree certSigmaS1Tbl st_1785 2 T [T,F,F,T,T,F,F,T,F,F] t507 = true := rfl
private def t508 : ShortTree := PF
private theorem t508_ok : checkShortTree certSigmaS1Tbl st_1785 2 T [T,F,F,T,T,F,F,T,F,T] t508 = true := rfl
private def t505 : ShortTree := SN (some h506) t507 t508
private theorem t505_ok : checkShortTree certSigmaS1Tbl st_1785 2 T [T,F,F,T,T,F,F,T,F] t505 = true := checkShortTree_node_of h506_ok t507_ok t508_ok
private def t509 : ShortTree := PF
private theorem t509_ok : checkShortTree certSigmaS1Tbl st_1785 2 T [T,F,F,T,T,F,F,T,T] t509 = true := rfl
private def t503 : ShortTree := SN (some h504) t505 t509
private theorem t503_ok : checkShortTree certSigmaS1Tbl st_1785 2 T [T,F,F,T,T,F,F,T] t503 = true := checkShortTree_node_of h504_ok t505_ok t509_ok
private def t500 : ShortTree := SN (some h501) t502 t503
private theorem t500_ok : checkShortTree certSigmaS1Tbl st_1785 2 T [T,F,F,T,T,F,F] t500 = true := checkShortTree_node_of h501_ok t502_ok t503_ok
private def t510 : ShortTree := PF
private theorem t510_ok : checkShortTree certSigmaS1Tbl st_1785 2 T [T,F,F,T,T,F,T] t510 = true := rfl
private def t498 : ShortTree := SN (some h499) t500 t510
private theorem t498_ok : checkShortTree certSigmaS1Tbl st_1785 2 T [T,F,F,T,T,F] t498 = true := checkShortTree_node_of h499_ok t500_ok t510_ok
private def t511 : ShortTree := PF
private theorem t511_ok : checkShortTree certSigmaS1Tbl st_1785 2 T [T,F,F,T,T,T] t511 = true := rfl
private def t496 : ShortTree := SN (some h497) t498 t511
private theorem t496_ok : checkShortTree certSigmaS1Tbl st_1785 2 T [T,F,F,T,T] t496 = true := checkShortTree_node_of h497_ok t498_ok t511_ok
private def t481 : ShortTree := SN (some h482) t483 t496
private theorem t481_ok : checkShortTree certSigmaS1Tbl st_1785 2 T [T,F,F,T] t481 = true := checkShortTree_node_of h482_ok t483_ok t496_ok
private def t478 : ShortTree := SN (some h479) t480 t481
private theorem t478_ok : checkShortTree certSigmaS1Tbl st_1785 2 T [T,F,F] t478 = true := checkShortTree_node_of h479_ok t480_ok t481_ok
private def t512 : ShortTree := (PL 1 1)
private theorem t512_ok : checkShortTree certSigmaS1Tbl st_1785 2 T [T,F,T] t512 = true := rfl
private def t472 : ShortTree := SN (some h473) t478 t512
private theorem t472_ok : checkShortTree certSigmaS1Tbl st_1785 2 T [T,F] t472 = true := checkShortTree_node_of h473_ok t478_ok t512_ok
private def t513 : ShortTree := (PL 1 1)
private theorem t513_ok : checkShortTree certSigmaS1Tbl st_1785 2 T [T,T] t513 = true := rfl
private def t470 : ShortTree := SN (some h471) t472 t513
private theorem t470_ok : checkShortTree certSigmaS1Tbl st_1785 2 T [T] t470 = true := checkShortTree_node_of h471_ok t472_ok t513_ok
private def t456 : ShortTree := SN none t457 t470
private theorem t456_ok : checkShortTree certSigmaS1Tbl st_1785 2 T [] t456 = true := checkShortTree_node_of rfl t457_ok t470_ok
private theorem st_1785_ok : ∃ st mv, certSigmaS1Tbl.get 1785 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1785) (mv := MF 2 T (LS (SW 2094 2 0 1 3 [6,7,8,1,0,2,4,3,5])) t456) rfl (checkSigmaMove_freeze_of rfl rfl t456_ok)

private def st_1786 : SState := (SS [(SF [0] [] [F,T] [T,F,T]),(SF [0,0] [[T,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1] [] [F,T] [F,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T] [F,F,T])] 1)
private def lst_1786 : SState := ⟨st_1786.frags, setBit4 st_1786.lmask 1⟩
private def d514_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d514_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1786 A0 0 F 3 d514_tl = true := rfl
private def d515_tl : List DesubTree := [(DG 2 0),(DG 2 0),(BP 1 [(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 2 1),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DG 6 0),(DR 4),(DR 4)]),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d515_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1786 (A0.setP 0 2) 1 T 5 d515_tl = true := rfl
private def d516 : DesubTree := (BP 1 [(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 2 1),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DG 6 0),(DR 4),(DR 4)])
private theorem d516_ok : checkDesubTree certSigmaS1Tbl lst_1786 ((A0.setP 0 2).setS 1 4) d516 = true := rfl
private def d515_l4 : List DesubTree := d516 :: d515_tl
private theorem d515_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1786 (A0.setP 0 2) 1 T 4 d515_l4 = true := checkDesubChildren_cons_of d516_ok d515_tl_ok
private def d517 : DesubTree := (DG 2 0)
private theorem d517_ok : checkDesubTree certSigmaS1Tbl lst_1786 ((A0.setP 0 2).setS 1 3) d517 = true := rfl
private def d515_l3 : List DesubTree := d517 :: d515_l4
private theorem d515_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1786 (A0.setP 0 2) 1 T 3 d515_l3 = true := checkDesubChildren_cons_of d517_ok d515_l4_ok
private def d518 : DesubTree := (DG 2 0)
private theorem d518_ok : checkDesubTree certSigmaS1Tbl lst_1786 ((A0.setP 0 2).setS 1 2) d518 = true := rfl
private def d515_l2 : List DesubTree := d518 :: d515_l3
private theorem d515_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1786 (A0.setP 0 2) 1 T 2 d515_l2 = true := checkDesubChildren_cons_of d518_ok d515_l3_ok
private def d519 : DesubTree := (DG 2 0)
private theorem d519_ok : checkDesubTree certSigmaS1Tbl lst_1786 ((A0.setP 0 2).setS 1 1) d519 = true := rfl
private def d515_l1 : List DesubTree := d519 :: d515_l2
private theorem d515_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1786 (A0.setP 0 2) 1 T 1 d515_l1 = true := checkDesubChildren_cons_of d519_ok d515_l2_ok
private def d520 : DesubTree := (DG 2 0)
private theorem d520_ok : checkDesubTree certSigmaS1Tbl lst_1786 ((A0.setP 0 2).setS 1 0) d520 = true := rfl
private def d515_l0 : List DesubTree := d520 :: d515_l1
private theorem d515_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1786 (A0.setP 0 2) 1 T 0 d515_l0 = true := checkDesubChildren_cons_of d520_ok d515_l1_ok
private def d515 : DesubTree := BS 1 d515_l0
private theorem d515_ok : checkDesubTree certSigmaS1Tbl lst_1786 (A0.setP 0 2) d515 = true := checkDesubTree_branchS_of rfl d515_l0_ok
private def d514_l2 : List DesubTree := d515 :: d514_tl
private theorem d514_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1786 A0 0 F 2 d514_l2 = true := checkDesubChildren_cons_of d515_ok d514_tl_ok
private def d521 : DesubTree := (DR 0)
private theorem d521_ok : checkDesubTree certSigmaS1Tbl lst_1786 (A0.setP 0 1) d521 = true := rfl
private def d514_l1 : List DesubTree := d521 :: d514_l2
private theorem d514_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1786 A0 0 F 1 d514_l1 = true := checkDesubChildren_cons_of d521_ok d514_l2_ok
private def d522 : DesubTree := (DR 0)
private theorem d522_ok : checkDesubTree certSigmaS1Tbl lst_1786 (A0.setP 0 0) d522 = true := rfl
private def d514_l0 : List DesubTree := d522 :: d514_l1
private theorem d514_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1786 A0 0 F 0 d514_l0 = true := checkDesubChildren_cons_of d522_ok d514_l1_ok
private def d514 : DesubTree := BP 0 d514_l0
private theorem d514_ok : checkDesubTree certSigmaS1Tbl lst_1786 A0 d514 = true := checkDesubTree_branchP_of rfl d514_l0_ok
private def t524 : ShortTree := (SN (some (DF 4)) (PL 7 2) (SN (some (DF 2)) (PL 2 1) (SN (some (HD (BS 0 [(DL 4),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4),(DL 4),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) (PL 2 1) (PL 7 2)) (PL 7 2))) PF) PF)))
private theorem t524_ok : checkShortTree certSigmaS1Tbl st_1786 1 T [F] t524 = true := rfl
private def t525 : ShortTree := (SN (some (HS (SW 2742 2 0 0 0 [6,5,0,4,3,1,2]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (HD (BS 0 [(DL 4),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4),(DL 4),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 4)) (PL 7 2) (PL 6 1)) (PL 6 1))) (PL 2 1)) (PL 2 1))
private theorem t525_ok : checkShortTree certSigmaS1Tbl st_1786 1 T [T] t525 = true := rfl
private def t523 : ShortTree := SN none t524 t525
private theorem t523_ok : checkShortTree certSigmaS1Tbl st_1786 1 T [] t523 = true := checkShortTree_node_of rfl t524_ok t525_ok
private theorem st_1786_ok : ∃ st mv, certSigmaS1Tbl.get 1786 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1786) (mv := MF 1 T (LD d514) t523) rfl (checkSigmaMove_freeze_of rfl d514_ok t523_ok)

private def sl14 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl14_ok : checkSigmaMoveSlice certSigmaS1Tbl 1787 sl14 = true := rfl

private def sl15 : List SigmaMove := [
  (MF 1 T (LD (BP 0 [(BS 0 [(DG 1 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (SN (some (DF 2)) (PL 2 1) (PL 4 0)) (PL 4 0)))
]
private theorem sl15_ok : checkSigmaMoveSlice certSigmaS1Tbl 1789 sl15 = true := rfl

private def st_1790 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,T,F,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [2] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F,T,T,F,F,T]] [] [T])] 1)
private def t526 : ShortTree := (SN none (SN (some (DF 5)) (PL 3 1) (SN (some (DF 5)) (PL 5 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 3)) (PL 5 0) (PL 3 1))) PF) PF))) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 5)) (PL 3 1) (PL 5 0)) (PL 5 0))) (PL 5 0)) (PL 5 0)))
private theorem t526_ok : checkShortTree certSigmaS1Tbl st_1790 2 T [] t526 = true := rfl
private theorem st_1790_ok : ∃ st mv, certSigmaS1Tbl.get 1790 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1790) (mv := MF 2 T (LD (BP 0 [(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DL 5),(DG 3 0),(DL 5),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t526) rfl (checkSigmaMove_freeze_of rfl rfl t526_ok)

private def st_1791 : SState := (SS [(SF [0] [] [T,F,F,T] [T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T] [F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T] [F,T,F,F,T])] 1)
private def t528 : ShortTree := (SN (some (DF 4)) (PL 6 1) (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) (PL 2 1) (PL 7 2)) (PL 7 2))) PF) PF)))
private theorem t528_ok : checkShortTree certSigmaS1Tbl st_1791 1 T [F] t528 = true := rfl
private def t529 : ShortTree := (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 4),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 7 2) (PL 4 0)) (PL 4 0))) (PL 2 1)) (PL 2 1))
private theorem t529_ok : checkShortTree certSigmaS1Tbl st_1791 1 T [T] t529 = true := rfl
private def t527 : ShortTree := SN none t528 t529
private theorem t527_ok : checkShortTree certSigmaS1Tbl st_1791 1 T [] t527 = true := checkShortTree_node_of rfl t528_ok t529_ok
private theorem st_1791_ok : ∃ st mv, certSigmaS1Tbl.get 1791 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1791) (mv := MF 1 T (LD (BP 1 [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(BS 0 [(DG 2 1),(DL 0),(DL 0),(DL 0),(DG 2 1),(DL 0),(DL 0),(DG 2 1),(DL 0),(DL 0),(DL 0)]),(DR 4)])) t527) rfl (checkSigmaMove_freeze_of rfl rfl t527_ok)

private def sl16 : List SigmaMove := [
  (MF 1 T (LD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 2)) (PL 2 1) (PL 4 0)) (PL 4 0)))
]
private theorem sl16_ok : checkSigmaMoveSlice certSigmaS1Tbl 1792 sl16 = true := rfl

private def st_1793 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T])] 1)
private def h532 : HereWit := (DF 4)
private theorem h532_ok : checkHereWit certSigmaS1Tbl st_1793 1 [F] h532 = true := rfl
private def t533 : ShortTree := (PR 2 2)
private theorem t533_ok : checkShortTree certSigmaS1Tbl st_1793 1 F [F,F] t533 = true := rfl
private def h535 : HereWit := (DF 4)
private theorem h535_ok : checkHereWit certSigmaS1Tbl st_1793 1 [T,F] h535 = true := rfl
private def t536 : ShortTree := (PR 4 0)
private theorem t536_ok : checkShortTree certSigmaS1Tbl st_1793 1 F [F,T,F] t536 = true := rfl
private def h538 : HereWit := (DF 2)
private theorem h538_ok : checkHereWit certSigmaS1Tbl st_1793 1 [T,T,F] h538 = true := rfl
private def h540 : HereWit := (DF 4)
private theorem h540_ok : checkHereWit certSigmaS1Tbl st_1793 1 [F,T,T,F] h540 = true := rfl
private def t541 : ShortTree := (SN (some (DF 4)) PF (SN (some (HS (SW 2098 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 4)) PF) PF))) PF) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (HS (SW 2099 0 2 0 0 [0,4,1,2,3,6,5])))) PF) PF)) PF)))
private theorem t541_ok : checkShortTree certSigmaS1Tbl st_1793 1 F [F,F,T,T,F] t541 = true := rfl
private def t542 : ShortTree := (PR 4 0)
private theorem t542_ok : checkShortTree certSigmaS1Tbl st_1793 1 F [T,F,T,T,F] t542 = true := rfl
private def t539 : ShortTree := SN (some h540) t541 t542
private theorem t539_ok : checkShortTree certSigmaS1Tbl st_1793 1 F [F,T,T,F] t539 = true := checkShortTree_node_of h540_ok t541_ok t542_ok
private def t543 : ShortTree := PF
private theorem t543_ok : checkShortTree certSigmaS1Tbl st_1793 1 F [T,T,T,F] t543 = true := rfl
private def t537 : ShortTree := SN (some h538) t539 t543
private theorem t537_ok : checkShortTree certSigmaS1Tbl st_1793 1 F [T,T,F] t537 = true := checkShortTree_node_of h538_ok t539_ok t543_ok
private def t534 : ShortTree := SN (some h535) t536 t537
private theorem t534_ok : checkShortTree certSigmaS1Tbl st_1793 1 F [T,F] t534 = true := checkShortTree_node_of h535_ok t536_ok t537_ok
private def t531 : ShortTree := SN (some h532) t533 t534
private theorem t531_ok : checkShortTree certSigmaS1Tbl st_1793 1 F [F] t531 = true := checkShortTree_node_of h532_ok t533_ok t534_ok
private def t544 : ShortTree := (PR 4 0)
private theorem t544_ok : checkShortTree certSigmaS1Tbl st_1793 1 F [T] t544 = true := rfl
private def t530 : ShortTree := SN none t531 t544
private theorem t530_ok : checkShortTree certSigmaS1Tbl st_1793 1 F [] t530 = true := checkShortTree_node_of rfl t531_ok t544_ok
private theorem st_1793_ok : ∃ st mv, certSigmaS1Tbl.get 1793 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1793) (mv := MF 1 F (LS (SW 2097 1 0 2 0 [4,6,5,7,0,2,1,3,8])) t530) rfl (checkSigmaMove_freeze_of rfl rfl t530_ok)

private def st_1794 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] [F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T])] 0)
private def t545 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (HS (SW 2101 1 0 0 0 [1,0,2]))) PF))) PF) PF))) (PL 3 1))) (PL 0 0)) (PL 0 0)))
private theorem t545_ok : checkShortTree certSigmaS1Tbl st_1794 0 T [] t545 = true := rfl
private theorem st_1794_ok : ∃ st mv, certSigmaS1Tbl.get 1794 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1794) (mv := MF 0 T (LS (SW 2100 0 1 0 0 [0,1,2,3,4,5,6])) t545) rfl (checkSigmaMove_freeze_of rfl rfl t545_ok)

private def sl17 : List SigmaMove := [
  (MF 1 T (LD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 2)) (PL 2 1) (PL 4 0)) (PL 4 0)))
]
private theorem sl17_ok : checkSigmaMoveSlice certSigmaS1Tbl 1795 sl17 = true := rfl

private def st_1796 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T] [F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T] [F,T,F,F,T,F,T,T,F,F,T])] 1)
private def t547 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (PL 7 2))) PF) PF)))
private theorem t547_ok : checkShortTree certSigmaS1Tbl st_1796 1 T [F] t547 = true := rfl
private def t548 : ShortTree := (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 4),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 7 2) (PL 4 0)) (PL 4 0))) (PL 2 1)) (PL 2 1))
private theorem t548_ok : checkShortTree certSigmaS1Tbl st_1796 1 T [T] t548 = true := rfl
private def t546 : ShortTree := SN none t547 t548
private theorem t546_ok : checkShortTree certSigmaS1Tbl st_1796 1 T [] t546 = true := checkShortTree_node_of rfl t547_ok t548_ok
private theorem st_1796_ok : ∃ st mv, certSigmaS1Tbl.get 1796 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1796) (mv := MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) t546) rfl (checkSigmaMove_freeze_of rfl rfl t546_ok)

private def sl18 : List SigmaMove := [
  (MF 1 T (LD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 2)) (PL 2 1) (PL 4 0)) (PL 4 0)))
]
private theorem sl18_ok : checkSigmaMoveSlice certSigmaS1Tbl 1797 sl18 = true := rfl

private def sl19 : List SigmaMove := [
  (MF 1 T (LD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 2)) (PL 2 1) (PL 4 0)) (PL 4 0)))
]
private theorem sl19_ok : checkSigmaMoveSlice certSigmaS1Tbl 1798 sl19 = true := rfl

private def st_1799 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T] [F,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T] [F,T,F,F,T,T,F,F,T,F,F,T]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] [T])] 1)
private def t549 : ShortTree := (SN none (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF))) (PR 4 0)) PF))) (PR 4 0))
private theorem t549_ok : checkShortTree certSigmaS1Tbl st_1799 1 F [] t549 = true := rfl
private theorem st_1799_ok : ∃ st mv, certSigmaS1Tbl.get 1799 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1799) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0)])) t549) rfl (checkSigmaMove_freeze_of rfl rfl t549_ok)

private def st_1800 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 1)
private def t550 : ShortTree := (SN none (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (HS (SW 1794 0 1 0 0 [5,0,3,1,2,6,4]))) (PR 5 0) (SN (some (DF 5)) (SN (some (DF 3)) (PR 3 2) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 3)) PF (SN (some (DF 5)) (SL (DF 5)) PF)) PF) PF)) PF))) PF) (PR 3 2))) (PR 5 0))
private theorem t550_ok : checkShortTree certSigmaS1Tbl st_1800 2 F [] t550 = true := rfl
private theorem st_1800_ok : ∃ st mv, certSigmaS1Tbl.get 1800 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1800) (mv := MF 2 F (LS (SW 2102 0 2 1 0 [0,1,3,2,5,6,8,7,4])) t550) rfl (checkSigmaMove_freeze_of rfl rfl t550_ok)

private def sl20 : List SigmaMove := [
  (MF 0 F (LS (SW 2103 0 1 0 0 [0,1,2,3,4,5,6])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF))) (PR 0 0)) PF))) (PR 0 0)))
]
private theorem sl20_ok : checkSigmaMoveSlice certSigmaS1Tbl 1801 sl20 = true := rfl

private def st_1802 : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [0,3,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [1,3,1] [[T],[T]] [] [T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,3,2] [[F],[T]] [] [F])] 3)
private def h553 : HereWit := (HS (SW 2714 2 0 1 0 [8,6,7,1,2,0,4,3,5]))
private theorem h553_ok : checkHereWit certSigmaS1Tbl st_1802 3 [F] h553 = true := rfl
private def t554 : ShortTree := (PL 8 1)
private theorem t554_ok : checkShortTree certSigmaS1Tbl st_1802 3 T [F,F] t554 = true := rfl
private def h556_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [0,0] [[T,F,T,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [1,1] [[T,F,T,T]] [] [T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,2] [[F,F,T,T]] [] [F])] 3)
private def d557_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DR 3),(DR 3),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 2 0),(DG 0 1),(DG 0 1),(DG 2 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 5 0),(DG 5 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d557_tl_ok : checkDesubChildren certSigmaS1Tbl h556_st A0 0 F 6 d557_tl = true := rfl
private def d558 : DesubTree := (BS 1 [(BP 1 [(DR 3),(DR 3),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 2 0),(DG 0 1),(DG 0 1),(DG 2 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 5 0),(DG 5 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d558_ok : checkDesubTree certSigmaS1Tbl h556_st (A0.setP 0 5) d558 = true := rfl
private def d557_l5 : List DesubTree := d558 :: d557_tl
private theorem d557_l5_ok : checkDesubChildren certSigmaS1Tbl h556_st A0 0 F 5 d557_l5 = true := checkDesubChildren_cons_of d558_ok d557_tl_ok
private def d559 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d559_ok : checkDesubTree certSigmaS1Tbl h556_st (A0.setP 0 4) d559 = true := rfl
private def d557_l4 : List DesubTree := d559 :: d557_l5
private theorem d557_l4_ok : checkDesubChildren certSigmaS1Tbl h556_st A0 0 F 4 d557_l4 = true := checkDesubChildren_cons_of d559_ok d557_l5_ok
private def d560 : DesubTree := (BS 1 [(DG 0 0),(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d560_ok : checkDesubTree certSigmaS1Tbl h556_st (A0.setP 0 3) d560 = true := rfl
private def d557_l3 : List DesubTree := d560 :: d557_l4
private theorem d557_l3_ok : checkDesubChildren certSigmaS1Tbl h556_st A0 0 F 3 d557_l3 = true := checkDesubChildren_cons_of d560_ok d557_l4_ok
private def d561 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 0 0),(DG 0 0),(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d561_ok : checkDesubTree certSigmaS1Tbl h556_st (A0.setP 0 2) d561 = true := rfl
private def d557_l2 : List DesubTree := d561 :: d557_l3
private theorem d557_l2_ok : checkDesubChildren certSigmaS1Tbl h556_st A0 0 F 2 d557_l2 = true := checkDesubChildren_cons_of d561_ok d557_l3_ok
private def d562 : DesubTree := (DR 0)
private theorem d562_ok : checkDesubTree certSigmaS1Tbl h556_st (A0.setP 0 1) d562 = true := rfl
private def d557_l1 : List DesubTree := d562 :: d557_l2
private theorem d557_l1_ok : checkDesubChildren certSigmaS1Tbl h556_st A0 0 F 1 d557_l1 = true := checkDesubChildren_cons_of d562_ok d557_l2_ok
private def d563 : DesubTree := (DR 0)
private theorem d563_ok : checkDesubTree certSigmaS1Tbl h556_st (A0.setP 0 0) d563 = true := rfl
private def d557_l0 : List DesubTree := d563 :: d557_l1
private theorem d557_l0_ok : checkDesubChildren certSigmaS1Tbl h556_st A0 0 F 0 d557_l0 = true := checkDesubChildren_cons_of d563_ok d557_l1_ok
private def d557 : DesubTree := BP 0 d557_l0
private theorem d557_ok : checkDesubTree certSigmaS1Tbl h556_st A0 d557 = true := checkDesubTree_branchP_of rfl d557_l0_ok
private def h556 : HereWit := HD d557
private theorem h556_ok : checkHereWit certSigmaS1Tbl st_1802 3 [F,T] h556 = true := checkHereWit_deadDesub_of (st' := h556_st) rfl d557_ok
private def t564 : ShortTree := (PL 2 1)
private theorem t564_ok : checkShortTree certSigmaS1Tbl st_1802 3 T [F,T,F] t564 = true := rfl
private def t565 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 2105 0 1 2 0 [2,0,1,3,5,4,6,7,8]))) PF (SN (some (DF 8)) (SN (some (DF 8)) (PL 2 1) (PL 8 1)) (PL 8 1))) PF) PF)
private theorem t565_ok : checkShortTree certSigmaS1Tbl st_1802 3 T [F,T,T] t565 = true := rfl
private def t555 : ShortTree := SN (some h556) t564 t565
private theorem t555_ok : checkShortTree certSigmaS1Tbl st_1802 3 T [F,T] t555 = true := checkShortTree_node_of h556_ok t564_ok t565_ok
private def t552 : ShortTree := SN (some h553) t554 t555
private theorem t552_ok : checkShortTree certSigmaS1Tbl st_1802 3 T [F] t552 = true := checkShortTree_node_of h553_ok t554_ok t555_ok
private def h567 : HereWit := (DF 2)
private theorem h567_ok : checkHereWit certSigmaS1Tbl st_1802 3 [T] h567 = true := rfl
private def h569 : HereWit := (DF 2)
private theorem h569_ok : checkHereWit certSigmaS1Tbl st_1802 3 [T,F] h569 = true := rfl
private def h571_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [0,0] [[T,T,F,F,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T]] [] [T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,2] [[F,T,F,F,T]] [] [F])] 3)
private def d572_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DR 3),(DR 3),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 2 0),(DG 0 1),(DG 0 1),(DG 2 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 5 0),(DG 5 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d572_tl_ok : checkDesubChildren certSigmaS1Tbl h571_st A0 0 F 6 d572_tl = true := rfl
private def d573 : DesubTree := (BS 1 [(BP 1 [(DR 3),(DR 3),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 2 0),(DG 0 1),(DG 0 1),(DG 2 0),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 5 0),(DG 5 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d573_ok : checkDesubTree certSigmaS1Tbl h571_st (A0.setP 0 5) d573 = true := rfl
private def d572_l5 : List DesubTree := d573 :: d572_tl
private theorem d572_l5_ok : checkDesubChildren certSigmaS1Tbl h571_st A0 0 F 5 d572_l5 = true := checkDesubChildren_cons_of d573_ok d572_tl_ok
private def d574 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d574_ok : checkDesubTree certSigmaS1Tbl h571_st (A0.setP 0 4) d574 = true := rfl
private def d572_l4 : List DesubTree := d574 :: d572_l5
private theorem d572_l4_ok : checkDesubChildren certSigmaS1Tbl h571_st A0 0 F 4 d572_l4 = true := checkDesubChildren_cons_of d574_ok d572_l5_ok
private def d575 : DesubTree := (BS 1 [(DG 0 0),(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d575_ok : checkDesubTree certSigmaS1Tbl h571_st (A0.setP 0 3) d575 = true := rfl
private def d572_l3 : List DesubTree := d575 :: d572_l4
private theorem d572_l3_ok : checkDesubChildren certSigmaS1Tbl h571_st A0 0 F 3 d572_l3 = true := checkDesubChildren_cons_of d575_ok d572_l4_ok
private def d576_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 5 0),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 2 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d576_tl_ok : checkDesubChildren certSigmaS1Tbl h571_st (A0.setP 0 2) 1 T 5 d576_tl = true := rfl
private def d577 : DesubTree := (BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 5 0),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 2 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 5 0),(DR 3),(DR 3),(DG 5 0)])
private theorem d577_ok : checkDesubTree certSigmaS1Tbl h571_st ((A0.setP 0 2).setS 1 4) d577 = true := rfl
private def d576_l4 : List DesubTree := d577 :: d576_tl
private theorem d576_l4_ok : checkDesubChildren certSigmaS1Tbl h571_st (A0.setP 0 2) 1 T 4 d576_l4 = true := checkDesubChildren_cons_of d577_ok d576_tl_ok
private def d578 : DesubTree := (DG 0 0)
private theorem d578_ok : checkDesubTree certSigmaS1Tbl h571_st ((A0.setP 0 2).setS 1 3) d578 = true := rfl
private def d576_l3 : List DesubTree := d578 :: d576_l4
private theorem d576_l3_ok : checkDesubChildren certSigmaS1Tbl h571_st (A0.setP 0 2) 1 T 3 d576_l3 = true := checkDesubChildren_cons_of d578_ok d576_l4_ok
private def d579 : DesubTree := (DG 0 0)
private theorem d579_ok : checkDesubTree certSigmaS1Tbl h571_st ((A0.setP 0 2).setS 1 2) d579 = true := rfl
private def d576_l2 : List DesubTree := d579 :: d576_l3
private theorem d576_l2_ok : checkDesubChildren certSigmaS1Tbl h571_st (A0.setP 0 2) 1 T 2 d576_l2 = true := checkDesubChildren_cons_of d579_ok d576_l3_ok
private def d580 : DesubTree := (DG 0 0)
private theorem d580_ok : checkDesubTree certSigmaS1Tbl h571_st ((A0.setP 0 2).setS 1 1) d580 = true := rfl
private def d576_l1 : List DesubTree := d580 :: d576_l2
private theorem d576_l1_ok : checkDesubChildren certSigmaS1Tbl h571_st (A0.setP 0 2) 1 T 1 d576_l1 = true := checkDesubChildren_cons_of d580_ok d576_l2_ok
private def d581 : DesubTree := (DG 0 0)
private theorem d581_ok : checkDesubTree certSigmaS1Tbl h571_st ((A0.setP 0 2).setS 1 0) d581 = true := rfl
private def d576_l0 : List DesubTree := d581 :: d576_l1
private theorem d576_l0_ok : checkDesubChildren certSigmaS1Tbl h571_st (A0.setP 0 2) 1 T 0 d576_l0 = true := checkDesubChildren_cons_of d581_ok d576_l1_ok
private def d576 : DesubTree := BS 1 d576_l0
private theorem d576_ok : checkDesubTree certSigmaS1Tbl h571_st (A0.setP 0 2) d576 = true := checkDesubTree_branchS_of rfl d576_l0_ok
private def d572_l2 : List DesubTree := d576 :: d572_l3
private theorem d572_l2_ok : checkDesubChildren certSigmaS1Tbl h571_st A0 0 F 2 d572_l2 = true := checkDesubChildren_cons_of d576_ok d572_l3_ok
private def d582 : DesubTree := (DR 0)
private theorem d582_ok : checkDesubTree certSigmaS1Tbl h571_st (A0.setP 0 1) d582 = true := rfl
private def d572_l1 : List DesubTree := d582 :: d572_l2
private theorem d572_l1_ok : checkDesubChildren certSigmaS1Tbl h571_st A0 0 F 1 d572_l1 = true := checkDesubChildren_cons_of d582_ok d572_l2_ok
private def d583 : DesubTree := (DR 0)
private theorem d583_ok : checkDesubTree certSigmaS1Tbl h571_st (A0.setP 0 0) d583 = true := rfl
private def d572_l0 : List DesubTree := d583 :: d572_l1
private theorem d572_l0_ok : checkDesubChildren certSigmaS1Tbl h571_st A0 0 F 0 d572_l0 = true := checkDesubChildren_cons_of d583_ok d572_l1_ok
private def d572 : DesubTree := BP 0 d572_l0
private theorem d572_ok : checkDesubTree certSigmaS1Tbl h571_st A0 d572 = true := checkDesubTree_branchP_of rfl d572_l0_ok
private def h571 : HereWit := HD d572
private theorem h571_ok : checkHereWit certSigmaS1Tbl st_1802 3 [T,F,F] h571 = true := checkHereWit_deadDesub_of (st' := h571_st) rfl d572_ok
private def t584 : ShortTree := PF
private theorem t584_ok : checkShortTree certSigmaS1Tbl st_1802 3 T [T,F,F,F] t584 = true := rfl
private def h586_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [0,0] [[T,T,F,F,T,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T]] [] [T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,2] [[F,T,F,F,T,T]] [] [F])] 3)
private def d587_tl : List DesubTree := [(BS 1 [(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0),(DR 0),(BS 1 [(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d587_tl_ok : checkDesubChildren certSigmaS1Tbl h586_st A0 0 F 5 d587_tl = true := rfl
private def d588 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d588_ok : checkDesubTree certSigmaS1Tbl h586_st (A0.setP 0 4) d588 = true := rfl
private def d587_l4 : List DesubTree := d588 :: d587_tl
private theorem d587_l4_ok : checkDesubChildren certSigmaS1Tbl h586_st A0 0 F 4 d587_l4 = true := checkDesubChildren_cons_of d588_ok d587_tl_ok
private def d589 : DesubTree := (BS 1 [(DG 0 0),(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 5 0),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 2 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d589_ok : checkDesubTree certSigmaS1Tbl h586_st (A0.setP 0 3) d589 = true := rfl
private def d587_l3 : List DesubTree := d589 :: d587_l4
private theorem d587_l3_ok : checkDesubChildren certSigmaS1Tbl h586_st A0 0 F 3 d587_l3 = true := checkDesubChildren_cons_of d589_ok d587_l4_ok
private def d590 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 0 0),(DG 0 0),(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d590_ok : checkDesubTree certSigmaS1Tbl h586_st (A0.setP 0 2) d590 = true := rfl
private def d587_l2 : List DesubTree := d590 :: d587_l3
private theorem d587_l2_ok : checkDesubChildren certSigmaS1Tbl h586_st A0 0 F 2 d587_l2 = true := checkDesubChildren_cons_of d590_ok d587_l3_ok
private def d591 : DesubTree := (DR 0)
private theorem d591_ok : checkDesubTree certSigmaS1Tbl h586_st (A0.setP 0 1) d591 = true := rfl
private def d587_l1 : List DesubTree := d591 :: d587_l2
private theorem d587_l1_ok : checkDesubChildren certSigmaS1Tbl h586_st A0 0 F 1 d587_l1 = true := checkDesubChildren_cons_of d591_ok d587_l2_ok
private def d592 : DesubTree := (DR 0)
private theorem d592_ok : checkDesubTree certSigmaS1Tbl h586_st (A0.setP 0 0) d592 = true := rfl
private def d587_l0 : List DesubTree := d592 :: d587_l1
private theorem d587_l0_ok : checkDesubChildren certSigmaS1Tbl h586_st A0 0 F 0 d587_l0 = true := checkDesubChildren_cons_of d592_ok d587_l1_ok
private def d587 : DesubTree := BP 0 d587_l0
private theorem d587_ok : checkDesubTree certSigmaS1Tbl h586_st A0 d587 = true := checkDesubTree_branchP_of rfl d587_l0_ok
private def h586 : HereWit := HD d587
private theorem h586_ok : checkHereWit certSigmaS1Tbl st_1802 3 [T,F,F,T] h586 = true := checkHereWit_deadDesub_of (st' := h586_st) rfl d587_ok
private def h594 : HereWit := (HS (SW 2106 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h594_ok : checkHereWit certSigmaS1Tbl st_1802 3 [T,F,F,T,F] h594 = true := rfl
private def t595 : ShortTree := (PL 8 1)
private theorem t595_ok : checkShortTree certSigmaS1Tbl st_1802 3 T [T,F,F,T,F,F] t595 = true := rfl
private def h597_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,T,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T]] [] [T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T,T]] [] [F])] 3)
private def d598_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 5 0),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 2 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d598_tl_ok : checkDesubChildren certSigmaS1Tbl h597_st A0 0 F 6 d598_tl = true := rfl
private def d599 : DesubTree := (BS 1 [(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 5 0),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 2 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d599_ok : checkDesubTree certSigmaS1Tbl h597_st (A0.setP 0 5) d599 = true := rfl
private def d598_l5 : List DesubTree := d599 :: d598_tl
private theorem d598_l5_ok : checkDesubChildren certSigmaS1Tbl h597_st A0 0 F 5 d598_l5 = true := checkDesubChildren_cons_of d599_ok d598_tl_ok
private def d600 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d600_ok : checkDesubTree certSigmaS1Tbl h597_st (A0.setP 0 4) d600 = true := rfl
private def d598_l4 : List DesubTree := d600 :: d598_l5
private theorem d598_l4_ok : checkDesubChildren certSigmaS1Tbl h597_st A0 0 F 4 d598_l4 = true := checkDesubChildren_cons_of d600_ok d598_l5_ok
private def d601 : DesubTree := (BS 1 [(DG 0 0),(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d601_ok : checkDesubTree certSigmaS1Tbl h597_st (A0.setP 0 3) d601 = true := rfl
private def d598_l3 : List DesubTree := d601 :: d598_l4
private theorem d598_l3_ok : checkDesubChildren certSigmaS1Tbl h597_st A0 0 F 3 d598_l3 = true := checkDesubChildren_cons_of d601_ok d598_l4_ok
private def d602 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 0 0),(DG 0 0),(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d602_ok : checkDesubTree certSigmaS1Tbl h597_st (A0.setP 0 2) d602 = true := rfl
private def d598_l2 : List DesubTree := d602 :: d598_l3
private theorem d598_l2_ok : checkDesubChildren certSigmaS1Tbl h597_st A0 0 F 2 d598_l2 = true := checkDesubChildren_cons_of d602_ok d598_l3_ok
private def d603 : DesubTree := (DR 0)
private theorem d603_ok : checkDesubTree certSigmaS1Tbl h597_st (A0.setP 0 1) d603 = true := rfl
private def d598_l1 : List DesubTree := d603 :: d598_l2
private theorem d598_l1_ok : checkDesubChildren certSigmaS1Tbl h597_st A0 0 F 1 d598_l1 = true := checkDesubChildren_cons_of d603_ok d598_l2_ok
private def d604 : DesubTree := (DR 0)
private theorem d604_ok : checkDesubTree certSigmaS1Tbl h597_st (A0.setP 0 0) d604 = true := rfl
private def d598_l0 : List DesubTree := d604 :: d598_l1
private theorem d598_l0_ok : checkDesubChildren certSigmaS1Tbl h597_st A0 0 F 0 d598_l0 = true := checkDesubChildren_cons_of d604_ok d598_l1_ok
private def d598 : DesubTree := BP 0 d598_l0
private theorem d598_ok : checkDesubTree certSigmaS1Tbl h597_st A0 d598 = true := checkDesubTree_branchP_of rfl d598_l0_ok
private def h597 : HereWit := HD d598
private theorem h597_ok : checkHereWit certSigmaS1Tbl st_1802 3 [T,F,F,T,F,T] h597 = true := checkHereWit_deadDesub_of (st' := h597_st) rfl d598_ok
private def t605 : ShortTree := PF
private theorem t605_ok : checkShortTree certSigmaS1Tbl st_1802 3 T [T,F,F,T,F,T,F] t605 = true := rfl
private def h607 : HereWit := (DF 2)
private theorem h607_ok : checkHereWit certSigmaS1Tbl st_1802 3 [T,F,F,T,F,T,T] h607 = true := rfl
private def h609 : HereWit := (DF 2)
private theorem h609_ok : checkHereWit certSigmaS1Tbl st_1802 3 [T,F,F,T,F,T,T,F] h609 = true := rfl
private def h611_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T,T,F,F,T]] [] [F])] 3)
private def d612_tl : List DesubTree := [(BS 1 [(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0),(DR 0),(BS 1 [(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d612_tl_ok : checkDesubChildren certSigmaS1Tbl h611_st A0 0 F 5 d612_tl = true := rfl
private def d613 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d613_ok : checkDesubTree certSigmaS1Tbl h611_st (A0.setP 0 4) d613 = true := rfl
private def d612_l4 : List DesubTree := d613 :: d612_tl
private theorem d612_l4_ok : checkDesubChildren certSigmaS1Tbl h611_st A0 0 F 4 d612_l4 = true := checkDesubChildren_cons_of d613_ok d612_tl_ok
private def d614 : DesubTree := (BS 1 [(DG 0 0),(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d614_ok : checkDesubTree certSigmaS1Tbl h611_st (A0.setP 0 3) d614 = true := rfl
private def d612_l3 : List DesubTree := d614 :: d612_l4
private theorem d612_l3_ok : checkDesubChildren certSigmaS1Tbl h611_st A0 0 F 3 d612_l3 = true := checkDesubChildren_cons_of d614_ok d612_l4_ok
private def d615 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 0 0),(DG 0 0),(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 5 0),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 2 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d615_ok : checkDesubTree certSigmaS1Tbl h611_st (A0.setP 0 2) d615 = true := rfl
private def d612_l2 : List DesubTree := d615 :: d612_l3
private theorem d612_l2_ok : checkDesubChildren certSigmaS1Tbl h611_st A0 0 F 2 d612_l2 = true := checkDesubChildren_cons_of d615_ok d612_l3_ok
private def d616 : DesubTree := (DR 0)
private theorem d616_ok : checkDesubTree certSigmaS1Tbl h611_st (A0.setP 0 1) d616 = true := rfl
private def d612_l1 : List DesubTree := d616 :: d612_l2
private theorem d612_l1_ok : checkDesubChildren certSigmaS1Tbl h611_st A0 0 F 1 d612_l1 = true := checkDesubChildren_cons_of d616_ok d612_l2_ok
private def d617 : DesubTree := (DR 0)
private theorem d617_ok : checkDesubTree certSigmaS1Tbl h611_st (A0.setP 0 0) d617 = true := rfl
private def d612_l0 : List DesubTree := d617 :: d612_l1
private theorem d612_l0_ok : checkDesubChildren certSigmaS1Tbl h611_st A0 0 F 0 d612_l0 = true := checkDesubChildren_cons_of d617_ok d612_l1_ok
private def d612 : DesubTree := BP 0 d612_l0
private theorem d612_ok : checkDesubTree certSigmaS1Tbl h611_st A0 d612 = true := checkDesubTree_branchP_of rfl d612_l0_ok
private def h611 : HereWit := HD d612
private theorem h611_ok : checkHereWit certSigmaS1Tbl st_1802 3 [T,F,F,T,F,T,T,F,F] h611 = true := checkHereWit_deadDesub_of (st' := h611_st) rfl d612_ok
private def t618 : ShortTree := PF
private theorem t618_ok : checkShortTree certSigmaS1Tbl st_1802 3 T [T,F,F,T,F,T,T,F,F,F] t618 = true := rfl
private def h620_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T]] [] [T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,2] [[F,T,F,F,T,F,T,T,F,F,T,T]] [] [F])] 3)
private def d621_tl : List DesubTree := [(BS 1 [(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0),(DR 0),(BS 1 [(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d621_tl_ok : checkDesubChildren certSigmaS1Tbl h620_st A0 0 F 5 d621_tl = true := rfl
private def d622 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d622_ok : checkDesubTree certSigmaS1Tbl h620_st (A0.setP 0 4) d622 = true := rfl
private def d621_l4 : List DesubTree := d622 :: d621_tl
private theorem d621_l4_ok : checkDesubChildren certSigmaS1Tbl h620_st A0 0 F 4 d621_l4 = true := checkDesubChildren_cons_of d622_ok d621_tl_ok
private def d623 : DesubTree := (BS 1 [(DG 0 0),(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 5 0),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 2 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d623_ok : checkDesubTree certSigmaS1Tbl h620_st (A0.setP 0 3) d623 = true := rfl
private def d621_l3 : List DesubTree := d623 :: d621_l4
private theorem d621_l3_ok : checkDesubChildren certSigmaS1Tbl h620_st A0 0 F 3 d621_l3 = true := checkDesubChildren_cons_of d623_ok d621_l4_ok
private def d624 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 0 0),(DG 0 0),(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d624_ok : checkDesubTree certSigmaS1Tbl h620_st (A0.setP 0 2) d624 = true := rfl
private def d621_l2 : List DesubTree := d624 :: d621_l3
private theorem d621_l2_ok : checkDesubChildren certSigmaS1Tbl h620_st A0 0 F 2 d621_l2 = true := checkDesubChildren_cons_of d624_ok d621_l3_ok
private def d625 : DesubTree := (DR 0)
private theorem d625_ok : checkDesubTree certSigmaS1Tbl h620_st (A0.setP 0 1) d625 = true := rfl
private def d621_l1 : List DesubTree := d625 :: d621_l2
private theorem d621_l1_ok : checkDesubChildren certSigmaS1Tbl h620_st A0 0 F 1 d621_l1 = true := checkDesubChildren_cons_of d625_ok d621_l2_ok
private def d626 : DesubTree := (DR 0)
private theorem d626_ok : checkDesubTree certSigmaS1Tbl h620_st (A0.setP 0 0) d626 = true := rfl
private def d621_l0 : List DesubTree := d626 :: d621_l1
private theorem d621_l0_ok : checkDesubChildren certSigmaS1Tbl h620_st A0 0 F 0 d621_l0 = true := checkDesubChildren_cons_of d626_ok d621_l1_ok
private def d621 : DesubTree := BP 0 d621_l0
private theorem d621_ok : checkDesubTree certSigmaS1Tbl h620_st A0 d621 = true := checkDesubTree_branchP_of rfl d621_l0_ok
private def h620 : HereWit := HD d621
private theorem h620_ok : checkHereWit certSigmaS1Tbl st_1802 3 [T,F,F,T,F,T,T,F,F,T] h620 = true := checkHereWit_deadDesub_of (st' := h620_st) rfl d621_ok
private def t627 : ShortTree := (PL 2 1)
private theorem t627_ok : checkShortTree certSigmaS1Tbl st_1802 3 T [T,F,F,T,F,T,T,F,F,T,F] t627 = true := rfl
private def t628 : ShortTree := (SN (some (DF 2)) (SL (DF 2)) PF)
private theorem t628_ok : checkShortTree certSigmaS1Tbl st_1802 3 T [T,F,F,T,F,T,T,F,F,T,T] t628 = true := rfl
private def t619 : ShortTree := SN (some h620) t627 t628
private theorem t619_ok : checkShortTree certSigmaS1Tbl st_1802 3 T [T,F,F,T,F,T,T,F,F,T] t619 = true := checkShortTree_node_of h620_ok t627_ok t628_ok
private def t610 : ShortTree := SN (some h611) t618 t619
private theorem t610_ok : checkShortTree certSigmaS1Tbl st_1802 3 T [T,F,F,T,F,T,T,F,F] t610 = true := checkShortTree_node_of h611_ok t618_ok t619_ok
private def t629 : ShortTree := PF
private theorem t629_ok : checkShortTree certSigmaS1Tbl st_1802 3 T [T,F,F,T,F,T,T,F,T] t629 = true := rfl
private def t608 : ShortTree := SN (some h609) t610 t629
private theorem t608_ok : checkShortTree certSigmaS1Tbl st_1802 3 T [T,F,F,T,F,T,T,F] t608 = true := checkShortTree_node_of h609_ok t610_ok t629_ok
private def t630 : ShortTree := PF
private theorem t630_ok : checkShortTree certSigmaS1Tbl st_1802 3 T [T,F,F,T,F,T,T,T] t630 = true := rfl
private def t606 : ShortTree := SN (some h607) t608 t630
private theorem t606_ok : checkShortTree certSigmaS1Tbl st_1802 3 T [T,F,F,T,F,T,T] t606 = true := checkShortTree_node_of h607_ok t608_ok t630_ok
private def t596 : ShortTree := SN (some h597) t605 t606
private theorem t596_ok : checkShortTree certSigmaS1Tbl st_1802 3 T [T,F,F,T,F,T] t596 = true := checkShortTree_node_of h597_ok t605_ok t606_ok
private def t593 : ShortTree := SN (some h594) t595 t596
private theorem t593_ok : checkShortTree certSigmaS1Tbl st_1802 3 T [T,F,F,T,F] t593 = true := checkShortTree_node_of h594_ok t595_ok t596_ok
private def h632 : HereWit := (DF 2)
private theorem h632_ok : checkHereWit certSigmaS1Tbl st_1802 3 [T,F,F,T,T] h632 = true := rfl
private def h634 : HereWit := (DF 2)
private theorem h634_ok : checkHereWit certSigmaS1Tbl st_1802 3 [T,F,F,T,T,F] h634 = true := rfl
private def h636_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T]] [] [T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,2] [[F,T,F,F,T,T,F,F,T]] [] [F])] 3)
private def d637_tl : List DesubTree := [(DR 0),(DR 0),(BS 1 [(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 5 0),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 2 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d637_tl_ok : checkDesubChildren certSigmaS1Tbl h636_st A0 0 F 6 d637_tl = true := rfl
private def d638 : DesubTree := (BS 1 [(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 5 0),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 2 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d638_ok : checkDesubTree certSigmaS1Tbl h636_st (A0.setP 0 5) d638 = true := rfl
private def d637_l5 : List DesubTree := d638 :: d637_tl
private theorem d637_l5_ok : checkDesubChildren certSigmaS1Tbl h636_st A0 0 F 5 d637_l5 = true := checkDesubChildren_cons_of d638_ok d637_tl_ok
private def d639 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d639_ok : checkDesubTree certSigmaS1Tbl h636_st (A0.setP 0 4) d639 = true := rfl
private def d637_l4 : List DesubTree := d639 :: d637_l5
private theorem d637_l4_ok : checkDesubChildren certSigmaS1Tbl h636_st A0 0 F 4 d637_l4 = true := checkDesubChildren_cons_of d639_ok d637_l5_ok
private def d640 : DesubTree := (BS 1 [(DG 0 0),(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d640_ok : checkDesubTree certSigmaS1Tbl h636_st (A0.setP 0 3) d640 = true := rfl
private def d637_l3 : List DesubTree := d640 :: d637_l4
private theorem d637_l3_ok : checkDesubChildren certSigmaS1Tbl h636_st A0 0 F 3 d637_l3 = true := checkDesubChildren_cons_of d640_ok d637_l4_ok
private def d641 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 0 0),(DG 0 0),(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d641_ok : checkDesubTree certSigmaS1Tbl h636_st (A0.setP 0 2) d641 = true := rfl
private def d637_l2 : List DesubTree := d641 :: d637_l3
private theorem d637_l2_ok : checkDesubChildren certSigmaS1Tbl h636_st A0 0 F 2 d637_l2 = true := checkDesubChildren_cons_of d641_ok d637_l3_ok
private def d642 : DesubTree := (DR 0)
private theorem d642_ok : checkDesubTree certSigmaS1Tbl h636_st (A0.setP 0 1) d642 = true := rfl
private def d637_l1 : List DesubTree := d642 :: d637_l2
private theorem d637_l1_ok : checkDesubChildren certSigmaS1Tbl h636_st A0 0 F 1 d637_l1 = true := checkDesubChildren_cons_of d642_ok d637_l2_ok
private def d643 : DesubTree := (DR 0)
private theorem d643_ok : checkDesubTree certSigmaS1Tbl h636_st (A0.setP 0 0) d643 = true := rfl
private def d637_l0 : List DesubTree := d643 :: d637_l1
private theorem d637_l0_ok : checkDesubChildren certSigmaS1Tbl h636_st A0 0 F 0 d637_l0 = true := checkDesubChildren_cons_of d643_ok d637_l1_ok
private def d637 : DesubTree := BP 0 d637_l0
private theorem d637_ok : checkDesubTree certSigmaS1Tbl h636_st A0 d637 = true := checkDesubTree_branchP_of rfl d637_l0_ok
private def h636 : HereWit := HD d637
private theorem h636_ok : checkHereWit certSigmaS1Tbl st_1802 3 [T,F,F,T,T,F,F] h636 = true := checkHereWit_deadDesub_of (st' := h636_st) rfl d637_ok
private def t644 : ShortTree := PF
private theorem t644_ok : checkShortTree certSigmaS1Tbl st_1802 3 T [T,F,F,T,T,F,F,F] t644 = true := rfl
private def h646 : HereWit := (DF 2)
private theorem h646_ok : checkHereWit certSigmaS1Tbl st_1802 3 [T,F,F,T,T,F,F,T] h646 = true := rfl
private def h648 : HereWit := (DF 2)
private theorem h648_ok : checkHereWit certSigmaS1Tbl st_1802 3 [T,F,F,T,T,F,F,T,F] h648 = true := rfl
private def h650_st : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [2,0,2] [[F],[T]] [] [F]),(SF [2,1,2] [[F],[T]] [] [F]),(SF [2,2] [[F,T,F,F,T,T,F,F,T,F,F,T]] [] [F])] 3)
private def d651_tl : List DesubTree := [(BS 1 [(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 0),(DR 0),(BS 1 [(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d651_tl_ok : checkDesubChildren certSigmaS1Tbl h650_st A0 0 F 5 d651_tl = true := rfl
private def d652 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d652_ok : checkDesubTree certSigmaS1Tbl h650_st (A0.setP 0 4) d652 = true := rfl
private def d651_l4 : List DesubTree := d652 :: d651_tl
private theorem d651_l4_ok : checkDesubChildren certSigmaS1Tbl h650_st A0 0 F 4 d651_l4 = true := checkDesubChildren_cons_of d652_ok d651_tl_ok
private def d653 : DesubTree := (BS 1 [(DG 0 0),(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 5 0),(DG 5 0),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d653_ok : checkDesubTree certSigmaS1Tbl h650_st (A0.setP 0 3) d653 = true := rfl
private def d651_l3 : List DesubTree := d653 :: d651_l4
private theorem d651_l3_ok : checkDesubChildren certSigmaS1Tbl h650_st A0 0 F 3 d651_l3 = true := checkDesubChildren_cons_of d653_ok d651_l4_ok
private def d654_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 5 0),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 2 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 5 0),(DR 3),(DR 3),(DG 5 0)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d654_tl_ok : checkDesubChildren certSigmaS1Tbl h650_st (A0.setP 0 2) 1 T 5 d654_tl = true := rfl
private def d655 : DesubTree := (BP 1 [(DR 3),(DR 3),(DG 5 0),(DG 5 0),(BS 0 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 2 0),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DG 5 0),(DR 3),(DR 3),(DG 5 0)])
private theorem d655_ok : checkDesubTree certSigmaS1Tbl h650_st ((A0.setP 0 2).setS 1 4) d655 = true := rfl
private def d654_l4 : List DesubTree := d655 :: d654_tl
private theorem d654_l4_ok : checkDesubChildren certSigmaS1Tbl h650_st (A0.setP 0 2) 1 T 4 d654_l4 = true := checkDesubChildren_cons_of d655_ok d654_tl_ok
private def d656 : DesubTree := (DG 0 0)
private theorem d656_ok : checkDesubTree certSigmaS1Tbl h650_st ((A0.setP 0 2).setS 1 3) d656 = true := rfl
private def d654_l3 : List DesubTree := d656 :: d654_l4
private theorem d654_l3_ok : checkDesubChildren certSigmaS1Tbl h650_st (A0.setP 0 2) 1 T 3 d654_l3 = true := checkDesubChildren_cons_of d656_ok d654_l4_ok
private def d657 : DesubTree := (DG 0 0)
private theorem d657_ok : checkDesubTree certSigmaS1Tbl h650_st ((A0.setP 0 2).setS 1 2) d657 = true := rfl
private def d654_l2 : List DesubTree := d657 :: d654_l3
private theorem d654_l2_ok : checkDesubChildren certSigmaS1Tbl h650_st (A0.setP 0 2) 1 T 2 d654_l2 = true := checkDesubChildren_cons_of d657_ok d654_l3_ok
private def d658 : DesubTree := (DG 0 0)
private theorem d658_ok : checkDesubTree certSigmaS1Tbl h650_st ((A0.setP 0 2).setS 1 1) d658 = true := rfl
private def d654_l1 : List DesubTree := d658 :: d654_l2
private theorem d654_l1_ok : checkDesubChildren certSigmaS1Tbl h650_st (A0.setP 0 2) 1 T 1 d654_l1 = true := checkDesubChildren_cons_of d658_ok d654_l2_ok
private def d659 : DesubTree := (DG 0 0)
private theorem d659_ok : checkDesubTree certSigmaS1Tbl h650_st ((A0.setP 0 2).setS 1 0) d659 = true := rfl
private def d654_l0 : List DesubTree := d659 :: d654_l1
private theorem d654_l0_ok : checkDesubChildren certSigmaS1Tbl h650_st (A0.setP 0 2) 1 T 0 d654_l0 = true := checkDesubChildren_cons_of d659_ok d654_l1_ok
private def d654 : DesubTree := BS 1 d654_l0
private theorem d654_ok : checkDesubTree certSigmaS1Tbl h650_st (A0.setP 0 2) d654 = true := checkDesubTree_branchS_of rfl d654_l0_ok
private def d651_l2 : List DesubTree := d654 :: d651_l3
private theorem d651_l2_ok : checkDesubChildren certSigmaS1Tbl h650_st A0 0 F 2 d651_l2 = true := checkDesubChildren_cons_of d654_ok d651_l3_ok
private def d660 : DesubTree := (DR 0)
private theorem d660_ok : checkDesubTree certSigmaS1Tbl h650_st (A0.setP 0 1) d660 = true := rfl
private def d651_l1 : List DesubTree := d660 :: d651_l2
private theorem d651_l1_ok : checkDesubChildren certSigmaS1Tbl h650_st A0 0 F 1 d651_l1 = true := checkDesubChildren_cons_of d660_ok d651_l2_ok
private def d661 : DesubTree := (DR 0)
private theorem d661_ok : checkDesubTree certSigmaS1Tbl h650_st (A0.setP 0 0) d661 = true := rfl
private def d651_l0 : List DesubTree := d661 :: d651_l1
private theorem d651_l0_ok : checkDesubChildren certSigmaS1Tbl h650_st A0 0 F 0 d651_l0 = true := checkDesubChildren_cons_of d661_ok d651_l1_ok
private def d651 : DesubTree := BP 0 d651_l0
private theorem d651_ok : checkDesubTree certSigmaS1Tbl h650_st A0 d651 = true := checkDesubTree_branchP_of rfl d651_l0_ok
private def h650 : HereWit := HD d651
private theorem h650_ok : checkHereWit certSigmaS1Tbl st_1802 3 [T,F,F,T,T,F,F,T,F,F] h650 = true := checkHereWit_deadDesub_of (st' := h650_st) rfl d651_ok
private def t662 : ShortTree := PF
private theorem t662_ok : checkShortTree certSigmaS1Tbl st_1802 3 T [T,F,F,T,T,F,F,T,F,F,F] t662 = true := rfl
private def t663 : ShortTree := (SN (some (DF 8)) (SL (HS (SW 2107 0 1 2 0 [2,0,1,3,5,4,6,7,8]))) (PL 8 1))
private theorem t663_ok : checkShortTree certSigmaS1Tbl st_1802 3 T [T,F,F,T,T,F,F,T,F,F,T] t663 = true := rfl
private def t649 : ShortTree := SN (some h650) t662 t663
private theorem t649_ok : checkShortTree certSigmaS1Tbl st_1802 3 T [T,F,F,T,T,F,F,T,F,F] t649 = true := checkShortTree_node_of h650_ok t662_ok t663_ok
private def t664 : ShortTree := PF
private theorem t664_ok : checkShortTree certSigmaS1Tbl st_1802 3 T [T,F,F,T,T,F,F,T,F,T] t664 = true := rfl
private def t647 : ShortTree := SN (some h648) t649 t664
private theorem t647_ok : checkShortTree certSigmaS1Tbl st_1802 3 T [T,F,F,T,T,F,F,T,F] t647 = true := checkShortTree_node_of h648_ok t649_ok t664_ok
private def t665 : ShortTree := PF
private theorem t665_ok : checkShortTree certSigmaS1Tbl st_1802 3 T [T,F,F,T,T,F,F,T,T] t665 = true := rfl
private def t645 : ShortTree := SN (some h646) t647 t665
private theorem t645_ok : checkShortTree certSigmaS1Tbl st_1802 3 T [T,F,F,T,T,F,F,T] t645 = true := checkShortTree_node_of h646_ok t647_ok t665_ok
private def t635 : ShortTree := SN (some h636) t644 t645
private theorem t635_ok : checkShortTree certSigmaS1Tbl st_1802 3 T [T,F,F,T,T,F,F] t635 = true := checkShortTree_node_of h636_ok t644_ok t645_ok
private def t666 : ShortTree := PF
private theorem t666_ok : checkShortTree certSigmaS1Tbl st_1802 3 T [T,F,F,T,T,F,T] t666 = true := rfl
private def t633 : ShortTree := SN (some h634) t635 t666
private theorem t633_ok : checkShortTree certSigmaS1Tbl st_1802 3 T [T,F,F,T,T,F] t633 = true := checkShortTree_node_of h634_ok t635_ok t666_ok
private def t667 : ShortTree := PF
private theorem t667_ok : checkShortTree certSigmaS1Tbl st_1802 3 T [T,F,F,T,T,T] t667 = true := rfl
private def t631 : ShortTree := SN (some h632) t633 t667
private theorem t631_ok : checkShortTree certSigmaS1Tbl st_1802 3 T [T,F,F,T,T] t631 = true := checkShortTree_node_of h632_ok t633_ok t667_ok
private def t585 : ShortTree := SN (some h586) t593 t631
private theorem t585_ok : checkShortTree certSigmaS1Tbl st_1802 3 T [T,F,F,T] t585 = true := checkShortTree_node_of h586_ok t593_ok t631_ok
private def t570 : ShortTree := SN (some h571) t584 t585
private theorem t570_ok : checkShortTree certSigmaS1Tbl st_1802 3 T [T,F,F] t570 = true := checkShortTree_node_of h571_ok t584_ok t585_ok
private def t668 : ShortTree := (PL 2 1)
private theorem t668_ok : checkShortTree certSigmaS1Tbl st_1802 3 T [T,F,T] t668 = true := rfl
private def t568 : ShortTree := SN (some h569) t570 t668
private theorem t568_ok : checkShortTree certSigmaS1Tbl st_1802 3 T [T,F] t568 = true := checkShortTree_node_of h569_ok t570_ok t668_ok
private def t669 : ShortTree := (PL 2 1)
private theorem t669_ok : checkShortTree certSigmaS1Tbl st_1802 3 T [T,T] t669 = true := rfl
private def t566 : ShortTree := SN (some h567) t568 t669
private theorem t566_ok : checkShortTree certSigmaS1Tbl st_1802 3 T [T] t566 = true := checkShortTree_node_of h567_ok t568_ok t669_ok
private def t551 : ShortTree := SN none t552 t566
private theorem t551_ok : checkShortTree certSigmaS1Tbl st_1802 3 T [] t551 = true := checkShortTree_node_of rfl t552_ok t566_ok
private theorem st_1802_ok : ∃ st mv, certSigmaS1Tbl.get 1802 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1802) (mv := MF 3 T (LS (SW 2104 0 1 3 2 [0,2,1,3,5,4,6,7,8])) t551) rfl (checkSigmaMove_freeze_of rfl rfl t551_ok)

private def st_1803 : SState := (SS [(SF [0] [] [F,T] [T,F,T]),(SF [0,0] [[T,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T] [F,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [F,T] [T,F,T])] 1)
private def h672 : HereWit := (DF 8)
private theorem h672_ok : checkHereWit certSigmaS1Tbl st_1803 2 [F] h672 = true := rfl
private def h674 : HereWit := (DF 7)
private theorem h674_ok : checkHereWit certSigmaS1Tbl st_1803 2 [F,F] h674 = true := rfl
private def t675 : ShortTree := PF
private theorem t675_ok : checkShortTree certSigmaS1Tbl st_1803 2 F [F,F,F] t675 = true := rfl
private def h677 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h677_ok : checkHereWit certSigmaS1Tbl st_1803 2 [T,F,F] h677 = true := rfl
private def h679 : HereWit := (DF 3)
private theorem h679_ok : checkHereWit certSigmaS1Tbl st_1803 2 [F,T,F,F] h679 = true := rfl
private def h681 : HereWit := (DF 7)
private theorem h681_ok : checkHereWit certSigmaS1Tbl st_1803 2 [F,F,T,F,F] h681 = true := rfl
private def t682 : ShortTree := PF
private theorem t682_ok : checkShortTree certSigmaS1Tbl st_1803 2 F [F,F,F,T,F,F] t682 = true := rfl
private def h684 : HereWit := (DF 7)
private theorem h684_ok : checkHereWit certSigmaS1Tbl st_1803 2 [T,F,F,T,F,F] h684 = true := rfl
private def t685 : ShortTree := PF
private theorem t685_ok : checkShortTree certSigmaS1Tbl st_1803 2 F [F,T,F,F,T,F,F] t685 = true := rfl
private def t686 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SN (some (DF 3)) (SL (DF 7)) PF) (SN (some (DF 3)) (SL (DF 7)) PF))) PF) PF)
private theorem t686_ok : checkShortTree certSigmaS1Tbl st_1803 2 F [T,T,F,F,T,F,F] t686 = true := rfl
private def t683 : ShortTree := SN (some h684) t685 t686
private theorem t683_ok : checkShortTree certSigmaS1Tbl st_1803 2 F [T,F,F,T,F,F] t683 = true := checkShortTree_node_of h684_ok t685_ok t686_ok
private def t680 : ShortTree := SN (some h681) t682 t683
private theorem t680_ok : checkShortTree certSigmaS1Tbl st_1803 2 F [F,F,T,F,F] t680 = true := checkShortTree_node_of h681_ok t682_ok t683_ok
private def t687 : ShortTree := PF
private theorem t687_ok : checkShortTree certSigmaS1Tbl st_1803 2 F [T,F,T,F,F] t687 = true := rfl
private def t678 : ShortTree := SN (some h679) t680 t687
private theorem t678_ok : checkShortTree certSigmaS1Tbl st_1803 2 F [F,T,F,F] t678 = true := checkShortTree_node_of h679_ok t680_ok t687_ok
private def h689 : HereWit := (DF 3)
private theorem h689_ok : checkHereWit certSigmaS1Tbl st_1803 2 [T,T,F,F] h689 = true := rfl
private def h691 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 3 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h691_ok : checkHereWit certSigmaS1Tbl st_1803 2 [F,T,T,F,F] h691 = true := rfl
private def t692 : ShortTree := (PR 8 0)
private theorem t692_ok : checkShortTree certSigmaS1Tbl st_1803 2 F [F,F,T,T,F,F] t692 = true := rfl
private def t693 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 8)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SL (DF 7))) PF) (PR 8 0))) PF) PF)
private theorem t693_ok : checkShortTree certSigmaS1Tbl st_1803 2 F [T,F,T,T,F,F] t693 = true := rfl
private def t690 : ShortTree := SN (some h691) t692 t693
private theorem t690_ok : checkShortTree certSigmaS1Tbl st_1803 2 F [F,T,T,F,F] t690 = true := checkShortTree_node_of h691_ok t692_ok t693_ok
private def t694 : ShortTree := PF
private theorem t694_ok : checkShortTree certSigmaS1Tbl st_1803 2 F [T,T,T,F,F] t694 = true := rfl
private def t688 : ShortTree := SN (some h689) t690 t694
private theorem t688_ok : checkShortTree certSigmaS1Tbl st_1803 2 F [T,T,F,F] t688 = true := checkShortTree_node_of h689_ok t690_ok t694_ok
private def t676 : ShortTree := SN (some h677) t678 t688
private theorem t676_ok : checkShortTree certSigmaS1Tbl st_1803 2 F [T,F,F] t676 = true := checkShortTree_node_of h677_ok t678_ok t688_ok
private def t673 : ShortTree := SN (some h674) t675 t676
private theorem t673_ok : checkShortTree certSigmaS1Tbl st_1803 2 F [F,F] t673 = true := checkShortTree_node_of h674_ok t675_ok t676_ok
private def t695 : ShortTree := (PR 8 0)
private theorem t695_ok : checkShortTree certSigmaS1Tbl st_1803 2 F [T,F] t695 = true := rfl
private def t671 : ShortTree := SN (some h672) t673 t695
private theorem t671_ok : checkShortTree certSigmaS1Tbl st_1803 2 F [F] t671 = true := checkShortTree_node_of h672_ok t673_ok t695_ok
private def t696 : ShortTree := (PR 8 0)
private theorem t696_ok : checkShortTree certSigmaS1Tbl st_1803 2 F [T] t696 = true := rfl
private def t670 : ShortTree := SN none t671 t696
private theorem t670_ok : checkShortTree certSigmaS1Tbl st_1803 2 F [] t670 = true := checkShortTree_node_of rfl t671_ok t696_ok
private theorem st_1803_ok : ∃ st mv, certSigmaS1Tbl.get 1803 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1803) (mv := MF 2 F (LD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 8),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t670) rfl (checkSigmaMove_freeze_of rfl rfl t670_ok)

private def sl21 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl21_ok : checkSigmaMoveSlice certSigmaS1Tbl 1804 sl21 = true := rfl

private def sl22 : List SigmaMove := [
  (MF 2 T (LD (BP 0 [(DR 0),(DR 0),(BS 0 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 8),(DG 3 1),(DG 3 1),(DR 8)]),(DG 1 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (SN (some (DF 8)) (PL 7 1) (PL 8 0)) (PL 8 0)))
]
private theorem sl22_ok : checkSigmaMoveSlice certSigmaS1Tbl 1806 sl22 = true := rfl

private def sl23 : List SigmaMove := [
  (MF 2 T (LS (SW 2108 0 2 1 0 [0,1,3,2,8,4,5,7,6])) (SN none (SN (some (DF 8)) (PL 7 1) (SN (some (DF 8)) (PL 3 1) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 7)) (PL 8 0) (PL 7 1))) PF) PF))) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 8)) (PL 7 1) (PL 8 0)) (PL 8 0))) (PL 3 1)) (PL 3 1))))
]
private theorem sl23_ok : checkSigmaMoveSlice certSigmaS1Tbl 1807 sl23 = true := rfl

private def st_1808 : SState := (SS [(SF [0] [] [T,F,F,T] [T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T] [F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T] [T,T,F,F,T])] 1)
private def lst_1808 : SState := ⟨st_1808.frags, setBit4 st_1808.lmask 2⟩
private def d697_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d697_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1808 A0 0 F 5 d697_tl = true := rfl
private def d698_tl : List DesubTree := [(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 8),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d698_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1808 (A0.setP 0 4) 0 T 5 d698_tl = true := rfl
private def d699 : DesubTree := (BP 2 [(DG 3 1),(DG 3 1),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 8),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)])
private theorem d699_ok : checkDesubTree certSigmaS1Tbl lst_1808 ((A0.setP 0 4).setS 0 4) d699 = true := rfl
private def d698_l4 : List DesubTree := d699 :: d698_tl
private theorem d698_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1808 (A0.setP 0 4) 0 T 4 d698_l4 = true := checkDesubChildren_cons_of d699_ok d698_tl_ok
private def d700 : DesubTree := (DL 0)
private theorem d700_ok : checkDesubTree certSigmaS1Tbl lst_1808 ((A0.setP 0 4).setS 0 3) d700 = true := rfl
private def d698_l3 : List DesubTree := d700 :: d698_l4
private theorem d698_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1808 (A0.setP 0 4) 0 T 3 d698_l3 = true := checkDesubChildren_cons_of d700_ok d698_l4_ok
private def d701 : DesubTree := (DL 0)
private theorem d701_ok : checkDesubTree certSigmaS1Tbl lst_1808 ((A0.setP 0 4).setS 0 2) d701 = true := rfl
private def d698_l2 : List DesubTree := d701 :: d698_l3
private theorem d698_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1808 (A0.setP 0 4) 0 T 2 d698_l2 = true := checkDesubChildren_cons_of d701_ok d698_l3_ok
private def d702 : DesubTree := (DL 0)
private theorem d702_ok : checkDesubTree certSigmaS1Tbl lst_1808 ((A0.setP 0 4).setS 0 1) d702 = true := rfl
private def d698_l1 : List DesubTree := d702 :: d698_l2
private theorem d698_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1808 (A0.setP 0 4) 0 T 1 d698_l1 = true := checkDesubChildren_cons_of d702_ok d698_l2_ok
private def d703 : DesubTree := (DG 1 0)
private theorem d703_ok : checkDesubTree certSigmaS1Tbl lst_1808 ((A0.setP 0 4).setS 0 0) d703 = true := rfl
private def d698_l0 : List DesubTree := d703 :: d698_l1
private theorem d698_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1808 (A0.setP 0 4) 0 T 0 d698_l0 = true := checkDesubChildren_cons_of d703_ok d698_l1_ok
private def d698 : DesubTree := BS 0 d698_l0
private theorem d698_ok : checkDesubTree certSigmaS1Tbl lst_1808 (A0.setP 0 4) d698 = true := checkDesubTree_branchS_of rfl d698_l0_ok
private def d697_l4 : List DesubTree := d698 :: d697_tl
private theorem d697_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1808 A0 0 F 4 d697_l4 = true := checkDesubChildren_cons_of d698_ok d697_tl_ok
private def d704 : DesubTree := (DR 0)
private theorem d704_ok : checkDesubTree certSigmaS1Tbl lst_1808 (A0.setP 0 3) d704 = true := rfl
private def d697_l3 : List DesubTree := d704 :: d697_l4
private theorem d697_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1808 A0 0 F 3 d697_l3 = true := checkDesubChildren_cons_of d704_ok d697_l4_ok
private def d705 : DesubTree := (BS 0 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 8),(DG 3 1),(DG 3 1),(DR 8)]),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)])
private theorem d705_ok : checkDesubTree certSigmaS1Tbl lst_1808 (A0.setP 0 2) d705 = true := rfl
private def d697_l2 : List DesubTree := d705 :: d697_l3
private theorem d697_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1808 A0 0 F 2 d697_l2 = true := checkDesubChildren_cons_of d705_ok d697_l3_ok
private def d706 : DesubTree := (DR 0)
private theorem d706_ok : checkDesubTree certSigmaS1Tbl lst_1808 (A0.setP 0 1) d706 = true := rfl
private def d697_l1 : List DesubTree := d706 :: d697_l2
private theorem d697_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1808 A0 0 F 1 d697_l1 = true := checkDesubChildren_cons_of d706_ok d697_l2_ok
private def d707 : DesubTree := (DR 0)
private theorem d707_ok : checkDesubTree certSigmaS1Tbl lst_1808 (A0.setP 0 0) d707 = true := rfl
private def d697_l0 : List DesubTree := d707 :: d697_l1
private theorem d697_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1808 A0 0 F 0 d697_l0 = true := checkDesubChildren_cons_of d707_ok d697_l1_ok
private def d697 : DesubTree := BP 0 d697_l0
private theorem d697_ok : checkDesubTree certSigmaS1Tbl lst_1808 A0 d697 = true := checkDesubTree_branchP_of rfl d697_l0_ok
private def h710 : HereWit := (HS (SW 2805 1 0 0 0 [4,7,6,5,0,2,3,1]))
private theorem h710_ok : checkHereWit certSigmaS1Tbl st_1808 2 [F] h710 = true := rfl
private def t711 : ShortTree := (PL 7 1)
private theorem t711_ok : checkShortTree certSigmaS1Tbl st_1808 2 T [F,F] t711 = true := rfl
private def h713 : HereWit := (DF 8)
private theorem h713_ok : checkHereWit certSigmaS1Tbl st_1808 2 [F,T] h713 = true := rfl
private def t714 : ShortTree := (PL 3 1)
private theorem t714_ok : checkShortTree certSigmaS1Tbl st_1808 2 T [F,T,F] t714 = true := rfl
private def h716 : HereWit := (DF 3)
private theorem h716_ok : checkHereWit certSigmaS1Tbl st_1808 2 [F,T,T] h716 = true := rfl
private def h718 : HereWit := (DF 3)
private theorem h718_ok : checkHereWit certSigmaS1Tbl st_1808 2 [F,T,T,F] h718 = true := rfl
private def t719 : ShortTree := (SN (some (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]))) PF (SN (some (DF 7)) (SN (some (DF 7)) (PL 3 1) (PL 7 1)) (PL 7 1)))
private theorem t719_ok : checkShortTree certSigmaS1Tbl st_1808 2 T [F,T,T,F,F] t719 = true := rfl
private def t720 : ShortTree := PF
private theorem t720_ok : checkShortTree certSigmaS1Tbl st_1808 2 T [F,T,T,F,T] t720 = true := rfl
private def t717 : ShortTree := SN (some h718) t719 t720
private theorem t717_ok : checkShortTree certSigmaS1Tbl st_1808 2 T [F,T,T,F] t717 = true := checkShortTree_node_of h718_ok t719_ok t720_ok
private def t721 : ShortTree := PF
private theorem t721_ok : checkShortTree certSigmaS1Tbl st_1808 2 T [F,T,T,T] t721 = true := rfl
private def t715 : ShortTree := SN (some h716) t717 t721
private theorem t715_ok : checkShortTree certSigmaS1Tbl st_1808 2 T [F,T,T] t715 = true := checkShortTree_node_of h716_ok t717_ok t721_ok
private def t712 : ShortTree := SN (some h713) t714 t715
private theorem t712_ok : checkShortTree certSigmaS1Tbl st_1808 2 T [F,T] t712 = true := checkShortTree_node_of h713_ok t714_ok t715_ok
private def t709 : ShortTree := SN (some h710) t711 t712
private theorem t709_ok : checkShortTree certSigmaS1Tbl st_1808 2 T [F] t709 = true := checkShortTree_node_of h710_ok t711_ok t712_ok
private def t722 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 8)) (PL 7 1) (PL 8 0)) (PL 8 0))) (PL 3 1)) (PL 3 1))
private theorem t722_ok : checkShortTree certSigmaS1Tbl st_1808 2 T [T] t722 = true := rfl
private def t708 : ShortTree := SN none t709 t722
private theorem t708_ok : checkShortTree certSigmaS1Tbl st_1808 2 T [] t708 = true := checkShortTree_node_of rfl t709_ok t722_ok
private theorem st_1808_ok : ∃ st mv, certSigmaS1Tbl.get 1808 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1808) (mv := MF 2 T (LD d697) t708) rfl (checkSigmaMove_freeze_of rfl d697_ok t708_ok)

private def sl24 : List SigmaMove := [
  (MF 2 T (LD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 8),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 8)) (PL 7 1) (PL 8 0)) (PL 8 0)))
]
private theorem sl24_ok : checkSigmaMoveSlice certSigmaS1Tbl 1809 sl24 = true := rfl

theorem sigmaS1P17_ok :
    ∀ i, 1735 ≤ i → i < 1810 →
      ∃ st mv, certSigmaS1Tbl.get i = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 1771
  · 
    by_cases h1 : i < 1752
    · 
      by_cases h2 : i < 1744
      · 
        by_cases h3 : i < 1740
        · 
          by_cases h4 : i < 1737
          · 
            by_cases h5 : i < 1736
            · exact (by omega : 1735 = i) ▸ st_1735_ok
            · exact (by omega : 1736 = i) ▸ st_1736_ok
          · 
            by_cases h6 : i < 1738
            · exact (by omega : 1737 = i) ▸ st_1737_ok
            · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 1740; omega)
        · 
          by_cases h7 : i < 1742
          · 
            by_cases h8 : i < 1741
            · exact (by omega : 1740 = i) ▸ st_1740_ok
            · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 1742; omega)
          · 
            by_cases h9 : i < 1743
            · exact (by omega : 1742 = i) ▸ st_1742_ok
            · exact (by omega : 1743 = i) ▸ st_1743_ok
      · 
        by_cases h10 : i < 1748
        · 
          by_cases h11 : i < 1746
          · 
            by_cases h12 : i < 1745
            · exact (by omega : 1744 = i) ▸ st_1744_ok
            · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 1746; omega)
          · 
            by_cases h13 : i < 1747
            · exact (by omega : 1746 = i) ▸ st_1746_ok
            · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 1748; omega)
        · 
          by_cases h14 : i < 1750
          · 
            by_cases h15 : i < 1749
            · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 1749; omega)
            · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 1750; omega)
          · 
            by_cases h16 : i < 1751
            · exact (by omega : 1750 = i) ▸ st_1750_ok
            · exact (by omega : 1751 = i) ▸ st_1751_ok
    · 
      by_cases h17 : i < 1760
      · 
        by_cases h18 : i < 1756
        · 
          by_cases h19 : i < 1754
          · 
            by_cases h20 : i < 1753
            · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 1753; omega)
            · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 1754; omega)
          · 
            by_cases h21 : i < 1755
            · exact (by omega : 1754 = i) ▸ st_1754_ok
            · exact (by omega : 1755 = i) ▸ st_1755_ok
        · 
          by_cases h22 : i < 1758
          · 
            by_cases h23 : i < 1757
            · exact (by omega : 1756 = i) ▸ st_1756_ok
            · exact (by omega : 1757 = i) ▸ st_1757_ok
          · 
            by_cases h24 : i < 1759
            · exact (by omega : 1758 = i) ▸ st_1758_ok
            · exact (by omega : 1759 = i) ▸ st_1759_ok
      · 
        by_cases h25 : i < 1764
        · 
          by_cases h26 : i < 1762
          · 
            by_cases h27 : i < 1761
            · exact (by omega : 1760 = i) ▸ st_1760_ok
            · exact (by omega : 1761 = i) ▸ st_1761_ok
          · 
            by_cases h28 : i < 1763
            · exact (by omega : 1762 = i) ▸ st_1762_ok
            · exact (by omega : 1763 = i) ▸ st_1763_ok
        · 
          by_cases h29 : i < 1766
          · 
            by_cases h30 : i < 1765
            · exact (by omega : 1764 = i) ▸ st_1764_ok
            · exact (by omega : 1765 = i) ▸ st_1765_ok
          · 
            by_cases h31 : i < 1767
            · exact (by omega : 1766 = i) ▸ st_1766_ok
            · 
              by_cases h32 : i < 1768
              · exact (by omega : 1767 = i) ▸ st_1767_ok
              · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 1771; omega)
  · 
    by_cases h33 : i < 1792
    · 
      by_cases h34 : i < 1782
      · 
        by_cases h35 : i < 1777
        · 
          by_cases h36 : i < 1774
          · 
            by_cases h37 : i < 1773
            · exact sigma_step_of_checkMoveSlice sl9_ok i (by omega) (by change i < 1773; omega)
            · exact (by omega : 1773 = i) ▸ st_1773_ok
          · 
            by_cases h38 : i < 1776
            · exact sigma_step_of_checkMoveSlice sl10_ok i (by omega) (by change i < 1776; omega)
            · exact (by omega : 1776 = i) ▸ st_1776_ok
        · 
          by_cases h39 : i < 1779
          · 
            by_cases h40 : i < 1778
            · exact (by omega : 1777 = i) ▸ st_1777_ok
            · exact sigma_step_of_checkMoveSlice sl11_ok i (by omega) (by change i < 1779; omega)
          · 
            by_cases h41 : i < 1780
            · exact (by omega : 1779 = i) ▸ st_1779_ok
            · exact sigma_step_of_checkMoveSlice sl12_ok i (by omega) (by change i < 1782; omega)
      · 
        by_cases h42 : i < 1786
        · 
          by_cases h43 : i < 1784
          · 
            by_cases h44 : i < 1783
            · exact (by omega : 1782 = i) ▸ st_1782_ok
            · exact (by omega : 1783 = i) ▸ st_1783_ok
          · 
            by_cases h45 : i < 1785
            · exact sigma_step_of_checkMoveSlice sl13_ok i (by omega) (by change i < 1785; omega)
            · exact (by omega : 1785 = i) ▸ st_1785_ok
        · 
          by_cases h46 : i < 1789
          · 
            by_cases h47 : i < 1787
            · exact (by omega : 1786 = i) ▸ st_1786_ok
            · exact sigma_step_of_checkMoveSlice sl14_ok i (by omega) (by change i < 1789; omega)
          · 
            by_cases h48 : i < 1790
            · exact sigma_step_of_checkMoveSlice sl15_ok i (by omega) (by change i < 1790; omega)
            · 
              by_cases h49 : i < 1791
              · exact (by omega : 1790 = i) ▸ st_1790_ok
              · exact (by omega : 1791 = i) ▸ st_1791_ok
    · 
      by_cases h50 : i < 1800
      · 
        by_cases h51 : i < 1796
        · 
          by_cases h52 : i < 1794
          · 
            by_cases h53 : i < 1793
            · exact sigma_step_of_checkMoveSlice sl16_ok i (by omega) (by change i < 1793; omega)
            · exact (by omega : 1793 = i) ▸ st_1793_ok
          · 
            by_cases h54 : i < 1795
            · exact (by omega : 1794 = i) ▸ st_1794_ok
            · exact sigma_step_of_checkMoveSlice sl17_ok i (by omega) (by change i < 1796; omega)
        · 
          by_cases h55 : i < 1798
          · 
            by_cases h56 : i < 1797
            · exact (by omega : 1796 = i) ▸ st_1796_ok
            · exact sigma_step_of_checkMoveSlice sl18_ok i (by omega) (by change i < 1798; omega)
          · 
            by_cases h57 : i < 1799
            · exact sigma_step_of_checkMoveSlice sl19_ok i (by omega) (by change i < 1799; omega)
            · exact (by omega : 1799 = i) ▸ st_1799_ok
      · 
        by_cases h58 : i < 1804
        · 
          by_cases h59 : i < 1802
          · 
            by_cases h60 : i < 1801
            · exact (by omega : 1800 = i) ▸ st_1800_ok
            · exact sigma_step_of_checkMoveSlice sl20_ok i (by omega) (by change i < 1802; omega)
          · 
            by_cases h61 : i < 1803
            · exact (by omega : 1802 = i) ▸ st_1802_ok
            · exact (by omega : 1803 = i) ▸ st_1803_ok
        · 
          by_cases h62 : i < 1807
          · 
            by_cases h63 : i < 1806
            · exact sigma_step_of_checkMoveSlice sl21_ok i (by omega) (by change i < 1806; omega)
            · exact sigma_step_of_checkMoveSlice sl22_ok i (by omega) (by change i < 1807; omega)
          · 
            by_cases h64 : i < 1808
            · exact sigma_step_of_checkMoveSlice sl23_ok i (by omega) (by change i < 1808; omega)
            · 
              by_cases h65 : i < 1809
              · exact (by omega : 1808 = i) ▸ st_1808_ok
              · exact sigma_step_of_checkMoveSlice sl24_ok i (by omega) (by change i < 1810; omega)

end SigmaS1P17

end XYXAvoid
