/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.MaxLeanSigmaHelpers
public import XYXAvoid.MaxLeanSigmaS1Tbl

public import XYXAvoid.MaxLeanSigmaS1P5A
import Mathlib.Tactic

/-!
# Pure-Kernel `W_sigma` Verification Part 5 for `S1` (states 503..503)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS1P5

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

private abbrev st_503 : SState := sigmaS1P5_st_503
private def h2274 : HereWit := (HS (SW 619 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h2274_ok : checkHereWit certSigmaS1Tbl st_503 3 [T] h2274 = true := rfl
private def h2276_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F]] [] [])] 7)
private def d2277_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d2277_tl_ok : checkDesubChildren certSigmaS1Tbl h2276_st A0 0 F 8 d2277_tl = true := rfl
private def d2278 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2278_ok : checkDesubTree certSigmaS1Tbl h2276_st (A0.setP 0 7) d2278 = true := rfl
private def d2277_l7 : List DesubTree := d2278 :: d2277_tl
private theorem d2277_l7_ok : checkDesubChildren certSigmaS1Tbl h2276_st A0 0 F 7 d2277_l7 = true := checkDesubChildren_cons_of d2278_ok d2277_tl_ok
private def d2279 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2279_ok : checkDesubTree certSigmaS1Tbl h2276_st (A0.setP 0 6) d2279 = true := rfl
private def d2277_l6 : List DesubTree := d2279 :: d2277_l7
private theorem d2277_l6_ok : checkDesubChildren certSigmaS1Tbl h2276_st A0 0 F 6 d2277_l6 = true := checkDesubChildren_cons_of d2279_ok d2277_l7_ok
private def d2280 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2280_ok : checkDesubTree certSigmaS1Tbl h2276_st (A0.setP 0 5) d2280 = true := rfl
private def d2277_l5 : List DesubTree := d2280 :: d2277_l6
private theorem d2277_l5_ok : checkDesubChildren certSigmaS1Tbl h2276_st A0 0 F 5 d2277_l5 = true := checkDesubChildren_cons_of d2280_ok d2277_l6_ok
private def d2281 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d2281_ok : checkDesubTree certSigmaS1Tbl h2276_st (A0.setP 0 4) d2281 = true := rfl
private def d2277_l4 : List DesubTree := d2281 :: d2277_l5
private theorem d2277_l4_ok : checkDesubChildren certSigmaS1Tbl h2276_st A0 0 F 4 d2277_l4 = true := checkDesubChildren_cons_of d2281_ok d2277_l5_ok
private def d2282_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2282_tl_ok : checkDesubChildren certSigmaS1Tbl h2276_st (A0.setP 0 3) 1 T 5 d2282_tl = true := rfl
private def d2283 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2283_ok : checkDesubTree certSigmaS1Tbl h2276_st ((A0.setP 0 3).setS 1 4) d2283 = true := rfl
private def d2282_l4 : List DesubTree := d2283 :: d2282_tl
private theorem d2282_l4_ok : checkDesubChildren certSigmaS1Tbl h2276_st (A0.setP 0 3) 1 T 4 d2282_l4 = true := checkDesubChildren_cons_of d2283_ok d2282_tl_ok
private def d2284 : DesubTree := (DG 0 0)
private theorem d2284_ok : checkDesubTree certSigmaS1Tbl h2276_st ((A0.setP 0 3).setS 1 3) d2284 = true := rfl
private def d2282_l3 : List DesubTree := d2284 :: d2282_l4
private theorem d2282_l3_ok : checkDesubChildren certSigmaS1Tbl h2276_st (A0.setP 0 3) 1 T 3 d2282_l3 = true := checkDesubChildren_cons_of d2284_ok d2282_l4_ok
private def d2285 : DesubTree := (DG 0 0)
private theorem d2285_ok : checkDesubTree certSigmaS1Tbl h2276_st ((A0.setP 0 3).setS 1 2) d2285 = true := rfl
private def d2282_l2 : List DesubTree := d2285 :: d2282_l3
private theorem d2282_l2_ok : checkDesubChildren certSigmaS1Tbl h2276_st (A0.setP 0 3) 1 T 2 d2282_l2 = true := checkDesubChildren_cons_of d2285_ok d2282_l3_ok
private def d2286 : DesubTree := (DG 0 0)
private theorem d2286_ok : checkDesubTree certSigmaS1Tbl h2276_st ((A0.setP 0 3).setS 1 1) d2286 = true := rfl
private def d2282_l1 : List DesubTree := d2286 :: d2282_l2
private theorem d2282_l1_ok : checkDesubChildren certSigmaS1Tbl h2276_st (A0.setP 0 3) 1 T 1 d2282_l1 = true := checkDesubChildren_cons_of d2286_ok d2282_l2_ok
private def d2287 : DesubTree := (DG 0 0)
private theorem d2287_ok : checkDesubTree certSigmaS1Tbl h2276_st ((A0.setP 0 3).setS 1 0) d2287 = true := rfl
private def d2282_l0 : List DesubTree := d2287 :: d2282_l1
private theorem d2282_l0_ok : checkDesubChildren certSigmaS1Tbl h2276_st (A0.setP 0 3) 1 T 0 d2282_l0 = true := checkDesubChildren_cons_of d2287_ok d2282_l1_ok
private def d2282 : DesubTree := BS 1 d2282_l0
private theorem d2282_ok : checkDesubTree certSigmaS1Tbl h2276_st (A0.setP 0 3) d2282 = true := checkDesubTree_branchS_of rfl d2282_l0_ok
private def d2277_l3 : List DesubTree := d2282 :: d2277_l4
private theorem d2277_l3_ok : checkDesubChildren certSigmaS1Tbl h2276_st A0 0 F 3 d2277_l3 = true := checkDesubChildren_cons_of d2282_ok d2277_l4_ok
private def d2288_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d2288_tl_ok : checkDesubChildren certSigmaS1Tbl h2276_st (A0.setP 0 2) 1 T 6 d2288_tl = true := rfl
private def d2289 : DesubTree := (DG 0 0)
private theorem d2289_ok : checkDesubTree certSigmaS1Tbl h2276_st ((A0.setP 0 2).setS 1 5) d2289 = true := rfl
private def d2288_l5 : List DesubTree := d2289 :: d2288_tl
private theorem d2288_l5_ok : checkDesubChildren certSigmaS1Tbl h2276_st (A0.setP 0 2) 1 T 5 d2288_l5 = true := checkDesubChildren_cons_of d2289_ok d2288_tl_ok
private def d2290 : DesubTree := (DG 0 0)
private theorem d2290_ok : checkDesubTree certSigmaS1Tbl h2276_st ((A0.setP 0 2).setS 1 4) d2290 = true := rfl
private def d2288_l4 : List DesubTree := d2290 :: d2288_l5
private theorem d2288_l4_ok : checkDesubChildren certSigmaS1Tbl h2276_st (A0.setP 0 2) 1 T 4 d2288_l4 = true := checkDesubChildren_cons_of d2290_ok d2288_l5_ok
private def d2291 : DesubTree := (DG 0 0)
private theorem d2291_ok : checkDesubTree certSigmaS1Tbl h2276_st ((A0.setP 0 2).setS 1 3) d2291 = true := rfl
private def d2288_l3 : List DesubTree := d2291 :: d2288_l4
private theorem d2288_l3_ok : checkDesubChildren certSigmaS1Tbl h2276_st (A0.setP 0 2) 1 T 3 d2288_l3 = true := checkDesubChildren_cons_of d2291_ok d2288_l4_ok
private def d2292 : DesubTree := (DG 0 0)
private theorem d2292_ok : checkDesubTree certSigmaS1Tbl h2276_st ((A0.setP 0 2).setS 1 2) d2292 = true := rfl
private def d2288_l2 : List DesubTree := d2292 :: d2288_l3
private theorem d2288_l2_ok : checkDesubChildren certSigmaS1Tbl h2276_st (A0.setP 0 2) 1 T 2 d2288_l2 = true := checkDesubChildren_cons_of d2292_ok d2288_l3_ok
private def d2293 : DesubTree := (DG 0 0)
private theorem d2293_ok : checkDesubTree certSigmaS1Tbl h2276_st ((A0.setP 0 2).setS 1 1) d2293 = true := rfl
private def d2288_l1 : List DesubTree := d2293 :: d2288_l2
private theorem d2288_l1_ok : checkDesubChildren certSigmaS1Tbl h2276_st (A0.setP 0 2) 1 T 1 d2288_l1 = true := checkDesubChildren_cons_of d2293_ok d2288_l2_ok
private def d2294 : DesubTree := (DG 0 0)
private theorem d2294_ok : checkDesubTree certSigmaS1Tbl h2276_st ((A0.setP 0 2).setS 1 0) d2294 = true := rfl
private def d2288_l0 : List DesubTree := d2294 :: d2288_l1
private theorem d2288_l0_ok : checkDesubChildren certSigmaS1Tbl h2276_st (A0.setP 0 2) 1 T 0 d2288_l0 = true := checkDesubChildren_cons_of d2294_ok d2288_l1_ok
private def d2288 : DesubTree := BS 1 d2288_l0
private theorem d2288_ok : checkDesubTree certSigmaS1Tbl h2276_st (A0.setP 0 2) d2288 = true := checkDesubTree_branchS_of rfl d2288_l0_ok
private def d2277_l2 : List DesubTree := d2288 :: d2277_l3
private theorem d2277_l2_ok : checkDesubChildren certSigmaS1Tbl h2276_st A0 0 F 2 d2277_l2 = true := checkDesubChildren_cons_of d2288_ok d2277_l3_ok
private def d2295_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2295_tl_ok : checkDesubChildren certSigmaS1Tbl h2276_st (A0.setP 0 1) 1 T 4 d2295_tl = true := rfl
private def d2296 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2296_ok : checkDesubTree certSigmaS1Tbl h2276_st ((A0.setP 0 1).setS 1 3) d2296 = true := rfl
private def d2295_l3 : List DesubTree := d2296 :: d2295_tl
private theorem d2295_l3_ok : checkDesubChildren certSigmaS1Tbl h2276_st (A0.setP 0 1) 1 T 3 d2295_l3 = true := checkDesubChildren_cons_of d2296_ok d2295_tl_ok
private def d2297 : DesubTree := (DG 0 0)
private theorem d2297_ok : checkDesubTree certSigmaS1Tbl h2276_st ((A0.setP 0 1).setS 1 2) d2297 = true := rfl
private def d2295_l2 : List DesubTree := d2297 :: d2295_l3
private theorem d2295_l2_ok : checkDesubChildren certSigmaS1Tbl h2276_st (A0.setP 0 1) 1 T 2 d2295_l2 = true := checkDesubChildren_cons_of d2297_ok d2295_l3_ok
private def d2298 : DesubTree := (DG 0 0)
private theorem d2298_ok : checkDesubTree certSigmaS1Tbl h2276_st ((A0.setP 0 1).setS 1 1) d2298 = true := rfl
private def d2295_l1 : List DesubTree := d2298 :: d2295_l2
private theorem d2295_l1_ok : checkDesubChildren certSigmaS1Tbl h2276_st (A0.setP 0 1) 1 T 1 d2295_l1 = true := checkDesubChildren_cons_of d2298_ok d2295_l2_ok
private def d2299 : DesubTree := (DG 0 0)
private theorem d2299_ok : checkDesubTree certSigmaS1Tbl h2276_st ((A0.setP 0 1).setS 1 0) d2299 = true := rfl
private def d2295_l0 : List DesubTree := d2299 :: d2295_l1
private theorem d2295_l0_ok : checkDesubChildren certSigmaS1Tbl h2276_st (A0.setP 0 1) 1 T 0 d2295_l0 = true := checkDesubChildren_cons_of d2299_ok d2295_l1_ok
private def d2295 : DesubTree := BS 1 d2295_l0
private theorem d2295_ok : checkDesubTree certSigmaS1Tbl h2276_st (A0.setP 0 1) d2295 = true := checkDesubTree_branchS_of rfl d2295_l0_ok
private def d2277_l1 : List DesubTree := d2295 :: d2277_l2
private theorem d2277_l1_ok : checkDesubChildren certSigmaS1Tbl h2276_st A0 0 F 1 d2277_l1 = true := checkDesubChildren_cons_of d2295_ok d2277_l2_ok
private def d2300 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2300_ok : checkDesubTree certSigmaS1Tbl h2276_st (A0.setP 0 0) d2300 = true := rfl
private def d2277_l0 : List DesubTree := d2300 :: d2277_l1
private theorem d2277_l0_ok : checkDesubChildren certSigmaS1Tbl h2276_st A0 0 F 0 d2277_l0 = true := checkDesubChildren_cons_of d2300_ok d2277_l1_ok
private def d2277 : DesubTree := BP 0 d2277_l0
private theorem d2277_ok : checkDesubTree certSigmaS1Tbl h2276_st A0 d2277 = true := checkDesubTree_branchP_of rfl d2277_l0_ok
private def h2276 : HereWit := HD d2277
private theorem h2276_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,F] h2276 = true := checkHereWit_deadDesub_of (st' := h2276_st) rfl d2277_ok
private def h2302_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F]] [] [])] 7)
private def d2303_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d2303_tl_ok : checkDesubChildren certSigmaS1Tbl h2302_st A0 0 F 8 d2303_tl = true := rfl
private def d2304 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2304_ok : checkDesubTree certSigmaS1Tbl h2302_st (A0.setP 0 7) d2304 = true := rfl
private def d2303_l7 : List DesubTree := d2304 :: d2303_tl
private theorem d2303_l7_ok : checkDesubChildren certSigmaS1Tbl h2302_st A0 0 F 7 d2303_l7 = true := checkDesubChildren_cons_of d2304_ok d2303_tl_ok
private def d2305 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2305_ok : checkDesubTree certSigmaS1Tbl h2302_st (A0.setP 0 6) d2305 = true := rfl
private def d2303_l6 : List DesubTree := d2305 :: d2303_l7
private theorem d2303_l6_ok : checkDesubChildren certSigmaS1Tbl h2302_st A0 0 F 6 d2303_l6 = true := checkDesubChildren_cons_of d2305_ok d2303_l7_ok
private def d2306 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2306_ok : checkDesubTree certSigmaS1Tbl h2302_st (A0.setP 0 5) d2306 = true := rfl
private def d2303_l5 : List DesubTree := d2306 :: d2303_l6
private theorem d2303_l5_ok : checkDesubChildren certSigmaS1Tbl h2302_st A0 0 F 5 d2303_l5 = true := checkDesubChildren_cons_of d2306_ok d2303_l6_ok
private def d2307 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d2307_ok : checkDesubTree certSigmaS1Tbl h2302_st (A0.setP 0 4) d2307 = true := rfl
private def d2303_l4 : List DesubTree := d2307 :: d2303_l5
private theorem d2303_l4_ok : checkDesubChildren certSigmaS1Tbl h2302_st A0 0 F 4 d2303_l4 = true := checkDesubChildren_cons_of d2307_ok d2303_l5_ok
private def d2308_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2308_tl_ok : checkDesubChildren certSigmaS1Tbl h2302_st (A0.setP 0 3) 1 T 5 d2308_tl = true := rfl
private def d2309 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2309_ok : checkDesubTree certSigmaS1Tbl h2302_st ((A0.setP 0 3).setS 1 4) d2309 = true := rfl
private def d2308_l4 : List DesubTree := d2309 :: d2308_tl
private theorem d2308_l4_ok : checkDesubChildren certSigmaS1Tbl h2302_st (A0.setP 0 3) 1 T 4 d2308_l4 = true := checkDesubChildren_cons_of d2309_ok d2308_tl_ok
private def d2310 : DesubTree := (DG 0 0)
private theorem d2310_ok : checkDesubTree certSigmaS1Tbl h2302_st ((A0.setP 0 3).setS 1 3) d2310 = true := rfl
private def d2308_l3 : List DesubTree := d2310 :: d2308_l4
private theorem d2308_l3_ok : checkDesubChildren certSigmaS1Tbl h2302_st (A0.setP 0 3) 1 T 3 d2308_l3 = true := checkDesubChildren_cons_of d2310_ok d2308_l4_ok
private def d2311 : DesubTree := (DG 0 0)
private theorem d2311_ok : checkDesubTree certSigmaS1Tbl h2302_st ((A0.setP 0 3).setS 1 2) d2311 = true := rfl
private def d2308_l2 : List DesubTree := d2311 :: d2308_l3
private theorem d2308_l2_ok : checkDesubChildren certSigmaS1Tbl h2302_st (A0.setP 0 3) 1 T 2 d2308_l2 = true := checkDesubChildren_cons_of d2311_ok d2308_l3_ok
private def d2312 : DesubTree := (DG 0 0)
private theorem d2312_ok : checkDesubTree certSigmaS1Tbl h2302_st ((A0.setP 0 3).setS 1 1) d2312 = true := rfl
private def d2308_l1 : List DesubTree := d2312 :: d2308_l2
private theorem d2308_l1_ok : checkDesubChildren certSigmaS1Tbl h2302_st (A0.setP 0 3) 1 T 1 d2308_l1 = true := checkDesubChildren_cons_of d2312_ok d2308_l2_ok
private def d2313 : DesubTree := (DG 0 0)
private theorem d2313_ok : checkDesubTree certSigmaS1Tbl h2302_st ((A0.setP 0 3).setS 1 0) d2313 = true := rfl
private def d2308_l0 : List DesubTree := d2313 :: d2308_l1
private theorem d2308_l0_ok : checkDesubChildren certSigmaS1Tbl h2302_st (A0.setP 0 3) 1 T 0 d2308_l0 = true := checkDesubChildren_cons_of d2313_ok d2308_l1_ok
private def d2308 : DesubTree := BS 1 d2308_l0
private theorem d2308_ok : checkDesubTree certSigmaS1Tbl h2302_st (A0.setP 0 3) d2308 = true := checkDesubTree_branchS_of rfl d2308_l0_ok
private def d2303_l3 : List DesubTree := d2308 :: d2303_l4
private theorem d2303_l3_ok : checkDesubChildren certSigmaS1Tbl h2302_st A0 0 F 3 d2303_l3 = true := checkDesubChildren_cons_of d2308_ok d2303_l4_ok
private def d2314_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d2314_tl_ok : checkDesubChildren certSigmaS1Tbl h2302_st (A0.setP 0 2) 1 T 6 d2314_tl = true := rfl
private def d2315 : DesubTree := (DG 0 0)
private theorem d2315_ok : checkDesubTree certSigmaS1Tbl h2302_st ((A0.setP 0 2).setS 1 5) d2315 = true := rfl
private def d2314_l5 : List DesubTree := d2315 :: d2314_tl
private theorem d2314_l5_ok : checkDesubChildren certSigmaS1Tbl h2302_st (A0.setP 0 2) 1 T 5 d2314_l5 = true := checkDesubChildren_cons_of d2315_ok d2314_tl_ok
private def d2316 : DesubTree := (DG 0 0)
private theorem d2316_ok : checkDesubTree certSigmaS1Tbl h2302_st ((A0.setP 0 2).setS 1 4) d2316 = true := rfl
private def d2314_l4 : List DesubTree := d2316 :: d2314_l5
private theorem d2314_l4_ok : checkDesubChildren certSigmaS1Tbl h2302_st (A0.setP 0 2) 1 T 4 d2314_l4 = true := checkDesubChildren_cons_of d2316_ok d2314_l5_ok
private def d2317 : DesubTree := (DG 0 0)
private theorem d2317_ok : checkDesubTree certSigmaS1Tbl h2302_st ((A0.setP 0 2).setS 1 3) d2317 = true := rfl
private def d2314_l3 : List DesubTree := d2317 :: d2314_l4
private theorem d2314_l3_ok : checkDesubChildren certSigmaS1Tbl h2302_st (A0.setP 0 2) 1 T 3 d2314_l3 = true := checkDesubChildren_cons_of d2317_ok d2314_l4_ok
private def d2318 : DesubTree := (DG 0 0)
private theorem d2318_ok : checkDesubTree certSigmaS1Tbl h2302_st ((A0.setP 0 2).setS 1 2) d2318 = true := rfl
private def d2314_l2 : List DesubTree := d2318 :: d2314_l3
private theorem d2314_l2_ok : checkDesubChildren certSigmaS1Tbl h2302_st (A0.setP 0 2) 1 T 2 d2314_l2 = true := checkDesubChildren_cons_of d2318_ok d2314_l3_ok
private def d2319 : DesubTree := (DG 0 0)
private theorem d2319_ok : checkDesubTree certSigmaS1Tbl h2302_st ((A0.setP 0 2).setS 1 1) d2319 = true := rfl
private def d2314_l1 : List DesubTree := d2319 :: d2314_l2
private theorem d2314_l1_ok : checkDesubChildren certSigmaS1Tbl h2302_st (A0.setP 0 2) 1 T 1 d2314_l1 = true := checkDesubChildren_cons_of d2319_ok d2314_l2_ok
private def d2320 : DesubTree := (DG 0 0)
private theorem d2320_ok : checkDesubTree certSigmaS1Tbl h2302_st ((A0.setP 0 2).setS 1 0) d2320 = true := rfl
private def d2314_l0 : List DesubTree := d2320 :: d2314_l1
private theorem d2314_l0_ok : checkDesubChildren certSigmaS1Tbl h2302_st (A0.setP 0 2) 1 T 0 d2314_l0 = true := checkDesubChildren_cons_of d2320_ok d2314_l1_ok
private def d2314 : DesubTree := BS 1 d2314_l0
private theorem d2314_ok : checkDesubTree certSigmaS1Tbl h2302_st (A0.setP 0 2) d2314 = true := checkDesubTree_branchS_of rfl d2314_l0_ok
private def d2303_l2 : List DesubTree := d2314 :: d2303_l3
private theorem d2303_l2_ok : checkDesubChildren certSigmaS1Tbl h2302_st A0 0 F 2 d2303_l2 = true := checkDesubChildren_cons_of d2314_ok d2303_l3_ok
private def d2321_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2321_tl_ok : checkDesubChildren certSigmaS1Tbl h2302_st (A0.setP 0 1) 1 T 4 d2321_tl = true := rfl
private def d2322 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2322_ok : checkDesubTree certSigmaS1Tbl h2302_st ((A0.setP 0 1).setS 1 3) d2322 = true := rfl
private def d2321_l3 : List DesubTree := d2322 :: d2321_tl
private theorem d2321_l3_ok : checkDesubChildren certSigmaS1Tbl h2302_st (A0.setP 0 1) 1 T 3 d2321_l3 = true := checkDesubChildren_cons_of d2322_ok d2321_tl_ok
private def d2323 : DesubTree := (DG 0 0)
private theorem d2323_ok : checkDesubTree certSigmaS1Tbl h2302_st ((A0.setP 0 1).setS 1 2) d2323 = true := rfl
private def d2321_l2 : List DesubTree := d2323 :: d2321_l3
private theorem d2321_l2_ok : checkDesubChildren certSigmaS1Tbl h2302_st (A0.setP 0 1) 1 T 2 d2321_l2 = true := checkDesubChildren_cons_of d2323_ok d2321_l3_ok
private def d2324 : DesubTree := (DG 0 0)
private theorem d2324_ok : checkDesubTree certSigmaS1Tbl h2302_st ((A0.setP 0 1).setS 1 1) d2324 = true := rfl
private def d2321_l1 : List DesubTree := d2324 :: d2321_l2
private theorem d2321_l1_ok : checkDesubChildren certSigmaS1Tbl h2302_st (A0.setP 0 1) 1 T 1 d2321_l1 = true := checkDesubChildren_cons_of d2324_ok d2321_l2_ok
private def d2325 : DesubTree := (DG 0 0)
private theorem d2325_ok : checkDesubTree certSigmaS1Tbl h2302_st ((A0.setP 0 1).setS 1 0) d2325 = true := rfl
private def d2321_l0 : List DesubTree := d2325 :: d2321_l1
private theorem d2321_l0_ok : checkDesubChildren certSigmaS1Tbl h2302_st (A0.setP 0 1) 1 T 0 d2321_l0 = true := checkDesubChildren_cons_of d2325_ok d2321_l1_ok
private def d2321 : DesubTree := BS 1 d2321_l0
private theorem d2321_ok : checkDesubTree certSigmaS1Tbl h2302_st (A0.setP 0 1) d2321 = true := checkDesubTree_branchS_of rfl d2321_l0_ok
private def d2303_l1 : List DesubTree := d2321 :: d2303_l2
private theorem d2303_l1_ok : checkDesubChildren certSigmaS1Tbl h2302_st A0 0 F 1 d2303_l1 = true := checkDesubChildren_cons_of d2321_ok d2303_l2_ok
private def d2326 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2326_ok : checkDesubTree certSigmaS1Tbl h2302_st (A0.setP 0 0) d2326 = true := rfl
private def d2303_l0 : List DesubTree := d2326 :: d2303_l1
private theorem d2303_l0_ok : checkDesubChildren certSigmaS1Tbl h2302_st A0 0 F 0 d2303_l0 = true := checkDesubChildren_cons_of d2326_ok d2303_l1_ok
private def d2303 : DesubTree := BP 0 d2303_l0
private theorem d2303_ok : checkDesubTree certSigmaS1Tbl h2302_st A0 d2303 = true := checkDesubTree_branchP_of rfl d2303_l0_ok
private def h2302 : HereWit := HD d2303
private theorem h2302_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,F,F] h2302 = true := checkHereWit_deadDesub_of (st' := h2302_st) rfl d2303_ok
private def t2327 : ShortTree := PF
private theorem t2327_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,F] t2327 = true := rfl
private def h2329_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T]] [] [])] 7)
private def d2330_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d2330_tl_ok : checkDesubChildren certSigmaS1Tbl h2329_st A0 0 F 8 d2330_tl = true := rfl
private def d2331 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2331_ok : checkDesubTree certSigmaS1Tbl h2329_st (A0.setP 0 7) d2331 = true := rfl
private def d2330_l7 : List DesubTree := d2331 :: d2330_tl
private theorem d2330_l7_ok : checkDesubChildren certSigmaS1Tbl h2329_st A0 0 F 7 d2330_l7 = true := checkDesubChildren_cons_of d2331_ok d2330_tl_ok
private def d2332 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2332_ok : checkDesubTree certSigmaS1Tbl h2329_st (A0.setP 0 6) d2332 = true := rfl
private def d2330_l6 : List DesubTree := d2332 :: d2330_l7
private theorem d2330_l6_ok : checkDesubChildren certSigmaS1Tbl h2329_st A0 0 F 6 d2330_l6 = true := checkDesubChildren_cons_of d2332_ok d2330_l7_ok
private def d2333 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2333_ok : checkDesubTree certSigmaS1Tbl h2329_st (A0.setP 0 5) d2333 = true := rfl
private def d2330_l5 : List DesubTree := d2333 :: d2330_l6
private theorem d2330_l5_ok : checkDesubChildren certSigmaS1Tbl h2329_st A0 0 F 5 d2330_l5 = true := checkDesubChildren_cons_of d2333_ok d2330_l6_ok
private def d2334 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d2334_ok : checkDesubTree certSigmaS1Tbl h2329_st (A0.setP 0 4) d2334 = true := rfl
private def d2330_l4 : List DesubTree := d2334 :: d2330_l5
private theorem d2330_l4_ok : checkDesubChildren certSigmaS1Tbl h2329_st A0 0 F 4 d2330_l4 = true := checkDesubChildren_cons_of d2334_ok d2330_l5_ok
private def d2335_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2335_tl_ok : checkDesubChildren certSigmaS1Tbl h2329_st (A0.setP 0 3) 1 T 5 d2335_tl = true := rfl
private def d2336 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2336_ok : checkDesubTree certSigmaS1Tbl h2329_st ((A0.setP 0 3).setS 1 4) d2336 = true := rfl
private def d2335_l4 : List DesubTree := d2336 :: d2335_tl
private theorem d2335_l4_ok : checkDesubChildren certSigmaS1Tbl h2329_st (A0.setP 0 3) 1 T 4 d2335_l4 = true := checkDesubChildren_cons_of d2336_ok d2335_tl_ok
private def d2337 : DesubTree := (DG 0 0)
private theorem d2337_ok : checkDesubTree certSigmaS1Tbl h2329_st ((A0.setP 0 3).setS 1 3) d2337 = true := rfl
private def d2335_l3 : List DesubTree := d2337 :: d2335_l4
private theorem d2335_l3_ok : checkDesubChildren certSigmaS1Tbl h2329_st (A0.setP 0 3) 1 T 3 d2335_l3 = true := checkDesubChildren_cons_of d2337_ok d2335_l4_ok
private def d2338 : DesubTree := (DG 0 0)
private theorem d2338_ok : checkDesubTree certSigmaS1Tbl h2329_st ((A0.setP 0 3).setS 1 2) d2338 = true := rfl
private def d2335_l2 : List DesubTree := d2338 :: d2335_l3
private theorem d2335_l2_ok : checkDesubChildren certSigmaS1Tbl h2329_st (A0.setP 0 3) 1 T 2 d2335_l2 = true := checkDesubChildren_cons_of d2338_ok d2335_l3_ok
private def d2339 : DesubTree := (DG 0 0)
private theorem d2339_ok : checkDesubTree certSigmaS1Tbl h2329_st ((A0.setP 0 3).setS 1 1) d2339 = true := rfl
private def d2335_l1 : List DesubTree := d2339 :: d2335_l2
private theorem d2335_l1_ok : checkDesubChildren certSigmaS1Tbl h2329_st (A0.setP 0 3) 1 T 1 d2335_l1 = true := checkDesubChildren_cons_of d2339_ok d2335_l2_ok
private def d2340 : DesubTree := (DG 0 0)
private theorem d2340_ok : checkDesubTree certSigmaS1Tbl h2329_st ((A0.setP 0 3).setS 1 0) d2340 = true := rfl
private def d2335_l0 : List DesubTree := d2340 :: d2335_l1
private theorem d2335_l0_ok : checkDesubChildren certSigmaS1Tbl h2329_st (A0.setP 0 3) 1 T 0 d2335_l0 = true := checkDesubChildren_cons_of d2340_ok d2335_l1_ok
private def d2335 : DesubTree := BS 1 d2335_l0
private theorem d2335_ok : checkDesubTree certSigmaS1Tbl h2329_st (A0.setP 0 3) d2335 = true := checkDesubTree_branchS_of rfl d2335_l0_ok
private def d2330_l3 : List DesubTree := d2335 :: d2330_l4
private theorem d2330_l3_ok : checkDesubChildren certSigmaS1Tbl h2329_st A0 0 F 3 d2330_l3 = true := checkDesubChildren_cons_of d2335_ok d2330_l4_ok
private def d2341_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d2341_tl_ok : checkDesubChildren certSigmaS1Tbl h2329_st (A0.setP 0 2) 1 T 6 d2341_tl = true := rfl
private def d2342 : DesubTree := (DG 0 0)
private theorem d2342_ok : checkDesubTree certSigmaS1Tbl h2329_st ((A0.setP 0 2).setS 1 5) d2342 = true := rfl
private def d2341_l5 : List DesubTree := d2342 :: d2341_tl
private theorem d2341_l5_ok : checkDesubChildren certSigmaS1Tbl h2329_st (A0.setP 0 2) 1 T 5 d2341_l5 = true := checkDesubChildren_cons_of d2342_ok d2341_tl_ok
private def d2343 : DesubTree := (DG 0 0)
private theorem d2343_ok : checkDesubTree certSigmaS1Tbl h2329_st ((A0.setP 0 2).setS 1 4) d2343 = true := rfl
private def d2341_l4 : List DesubTree := d2343 :: d2341_l5
private theorem d2341_l4_ok : checkDesubChildren certSigmaS1Tbl h2329_st (A0.setP 0 2) 1 T 4 d2341_l4 = true := checkDesubChildren_cons_of d2343_ok d2341_l5_ok
private def d2344 : DesubTree := (DG 0 0)
private theorem d2344_ok : checkDesubTree certSigmaS1Tbl h2329_st ((A0.setP 0 2).setS 1 3) d2344 = true := rfl
private def d2341_l3 : List DesubTree := d2344 :: d2341_l4
private theorem d2341_l3_ok : checkDesubChildren certSigmaS1Tbl h2329_st (A0.setP 0 2) 1 T 3 d2341_l3 = true := checkDesubChildren_cons_of d2344_ok d2341_l4_ok
private def d2345 : DesubTree := (DG 0 0)
private theorem d2345_ok : checkDesubTree certSigmaS1Tbl h2329_st ((A0.setP 0 2).setS 1 2) d2345 = true := rfl
private def d2341_l2 : List DesubTree := d2345 :: d2341_l3
private theorem d2341_l2_ok : checkDesubChildren certSigmaS1Tbl h2329_st (A0.setP 0 2) 1 T 2 d2341_l2 = true := checkDesubChildren_cons_of d2345_ok d2341_l3_ok
private def d2346 : DesubTree := (DG 0 0)
private theorem d2346_ok : checkDesubTree certSigmaS1Tbl h2329_st ((A0.setP 0 2).setS 1 1) d2346 = true := rfl
private def d2341_l1 : List DesubTree := d2346 :: d2341_l2
private theorem d2341_l1_ok : checkDesubChildren certSigmaS1Tbl h2329_st (A0.setP 0 2) 1 T 1 d2341_l1 = true := checkDesubChildren_cons_of d2346_ok d2341_l2_ok
private def d2347 : DesubTree := (DG 0 0)
private theorem d2347_ok : checkDesubTree certSigmaS1Tbl h2329_st ((A0.setP 0 2).setS 1 0) d2347 = true := rfl
private def d2341_l0 : List DesubTree := d2347 :: d2341_l1
private theorem d2341_l0_ok : checkDesubChildren certSigmaS1Tbl h2329_st (A0.setP 0 2) 1 T 0 d2341_l0 = true := checkDesubChildren_cons_of d2347_ok d2341_l1_ok
private def d2341 : DesubTree := BS 1 d2341_l0
private theorem d2341_ok : checkDesubTree certSigmaS1Tbl h2329_st (A0.setP 0 2) d2341 = true := checkDesubTree_branchS_of rfl d2341_l0_ok
private def d2330_l2 : List DesubTree := d2341 :: d2330_l3
private theorem d2330_l2_ok : checkDesubChildren certSigmaS1Tbl h2329_st A0 0 F 2 d2330_l2 = true := checkDesubChildren_cons_of d2341_ok d2330_l3_ok
private def d2348_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2348_tl_ok : checkDesubChildren certSigmaS1Tbl h2329_st (A0.setP 0 1) 1 T 4 d2348_tl = true := rfl
private def d2349 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2349_ok : checkDesubTree certSigmaS1Tbl h2329_st ((A0.setP 0 1).setS 1 3) d2349 = true := rfl
private def d2348_l3 : List DesubTree := d2349 :: d2348_tl
private theorem d2348_l3_ok : checkDesubChildren certSigmaS1Tbl h2329_st (A0.setP 0 1) 1 T 3 d2348_l3 = true := checkDesubChildren_cons_of d2349_ok d2348_tl_ok
private def d2350 : DesubTree := (DG 0 0)
private theorem d2350_ok : checkDesubTree certSigmaS1Tbl h2329_st ((A0.setP 0 1).setS 1 2) d2350 = true := rfl
private def d2348_l2 : List DesubTree := d2350 :: d2348_l3
private theorem d2348_l2_ok : checkDesubChildren certSigmaS1Tbl h2329_st (A0.setP 0 1) 1 T 2 d2348_l2 = true := checkDesubChildren_cons_of d2350_ok d2348_l3_ok
private def d2351 : DesubTree := (DG 0 0)
private theorem d2351_ok : checkDesubTree certSigmaS1Tbl h2329_st ((A0.setP 0 1).setS 1 1) d2351 = true := rfl
private def d2348_l1 : List DesubTree := d2351 :: d2348_l2
private theorem d2348_l1_ok : checkDesubChildren certSigmaS1Tbl h2329_st (A0.setP 0 1) 1 T 1 d2348_l1 = true := checkDesubChildren_cons_of d2351_ok d2348_l2_ok
private def d2352 : DesubTree := (DG 0 0)
private theorem d2352_ok : checkDesubTree certSigmaS1Tbl h2329_st ((A0.setP 0 1).setS 1 0) d2352 = true := rfl
private def d2348_l0 : List DesubTree := d2352 :: d2348_l1
private theorem d2348_l0_ok : checkDesubChildren certSigmaS1Tbl h2329_st (A0.setP 0 1) 1 T 0 d2348_l0 = true := checkDesubChildren_cons_of d2352_ok d2348_l1_ok
private def d2348 : DesubTree := BS 1 d2348_l0
private theorem d2348_ok : checkDesubTree certSigmaS1Tbl h2329_st (A0.setP 0 1) d2348 = true := checkDesubTree_branchS_of rfl d2348_l0_ok
private def d2330_l1 : List DesubTree := d2348 :: d2330_l2
private theorem d2330_l1_ok : checkDesubChildren certSigmaS1Tbl h2329_st A0 0 F 1 d2330_l1 = true := checkDesubChildren_cons_of d2348_ok d2330_l2_ok
private def d2353 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2353_ok : checkDesubTree certSigmaS1Tbl h2329_st (A0.setP 0 0) d2353 = true := rfl
private def d2330_l0 : List DesubTree := d2353 :: d2330_l1
private theorem d2330_l0_ok : checkDesubChildren certSigmaS1Tbl h2329_st A0 0 F 0 d2330_l0 = true := checkDesubChildren_cons_of d2353_ok d2330_l1_ok
private def d2330 : DesubTree := BP 0 d2330_l0
private theorem d2330_ok : checkDesubTree certSigmaS1Tbl h2329_st A0 d2330 = true := checkDesubTree_branchP_of rfl d2330_l0_ok
private def h2329 : HereWit := HD d2330
private theorem h2329_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,F,F,T] h2329 = true := checkHereWit_deadDesub_of (st' := h2329_st) rfl d2330_ok
private def h2355_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F]] [] [])] 7)
private def d2356_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d2356_tl_ok : checkDesubChildren certSigmaS1Tbl h2355_st A0 0 F 8 d2356_tl = true := rfl
private def d2357 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2357_ok : checkDesubTree certSigmaS1Tbl h2355_st (A0.setP 0 7) d2357 = true := rfl
private def d2356_l7 : List DesubTree := d2357 :: d2356_tl
private theorem d2356_l7_ok : checkDesubChildren certSigmaS1Tbl h2355_st A0 0 F 7 d2356_l7 = true := checkDesubChildren_cons_of d2357_ok d2356_tl_ok
private def d2358 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2358_ok : checkDesubTree certSigmaS1Tbl h2355_st (A0.setP 0 6) d2358 = true := rfl
private def d2356_l6 : List DesubTree := d2358 :: d2356_l7
private theorem d2356_l6_ok : checkDesubChildren certSigmaS1Tbl h2355_st A0 0 F 6 d2356_l6 = true := checkDesubChildren_cons_of d2358_ok d2356_l7_ok
private def d2359 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2359_ok : checkDesubTree certSigmaS1Tbl h2355_st (A0.setP 0 5) d2359 = true := rfl
private def d2356_l5 : List DesubTree := d2359 :: d2356_l6
private theorem d2356_l5_ok : checkDesubChildren certSigmaS1Tbl h2355_st A0 0 F 5 d2356_l5 = true := checkDesubChildren_cons_of d2359_ok d2356_l6_ok
private def d2360 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d2360_ok : checkDesubTree certSigmaS1Tbl h2355_st (A0.setP 0 4) d2360 = true := rfl
private def d2356_l4 : List DesubTree := d2360 :: d2356_l5
private theorem d2356_l4_ok : checkDesubChildren certSigmaS1Tbl h2355_st A0 0 F 4 d2356_l4 = true := checkDesubChildren_cons_of d2360_ok d2356_l5_ok
private def d2361_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2361_tl_ok : checkDesubChildren certSigmaS1Tbl h2355_st (A0.setP 0 3) 1 T 5 d2361_tl = true := rfl
private def d2362 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2362_ok : checkDesubTree certSigmaS1Tbl h2355_st ((A0.setP 0 3).setS 1 4) d2362 = true := rfl
private def d2361_l4 : List DesubTree := d2362 :: d2361_tl
private theorem d2361_l4_ok : checkDesubChildren certSigmaS1Tbl h2355_st (A0.setP 0 3) 1 T 4 d2361_l4 = true := checkDesubChildren_cons_of d2362_ok d2361_tl_ok
private def d2363 : DesubTree := (DG 0 0)
private theorem d2363_ok : checkDesubTree certSigmaS1Tbl h2355_st ((A0.setP 0 3).setS 1 3) d2363 = true := rfl
private def d2361_l3 : List DesubTree := d2363 :: d2361_l4
private theorem d2361_l3_ok : checkDesubChildren certSigmaS1Tbl h2355_st (A0.setP 0 3) 1 T 3 d2361_l3 = true := checkDesubChildren_cons_of d2363_ok d2361_l4_ok
private def d2364 : DesubTree := (DG 0 0)
private theorem d2364_ok : checkDesubTree certSigmaS1Tbl h2355_st ((A0.setP 0 3).setS 1 2) d2364 = true := rfl
private def d2361_l2 : List DesubTree := d2364 :: d2361_l3
private theorem d2361_l2_ok : checkDesubChildren certSigmaS1Tbl h2355_st (A0.setP 0 3) 1 T 2 d2361_l2 = true := checkDesubChildren_cons_of d2364_ok d2361_l3_ok
private def d2365 : DesubTree := (DG 0 0)
private theorem d2365_ok : checkDesubTree certSigmaS1Tbl h2355_st ((A0.setP 0 3).setS 1 1) d2365 = true := rfl
private def d2361_l1 : List DesubTree := d2365 :: d2361_l2
private theorem d2361_l1_ok : checkDesubChildren certSigmaS1Tbl h2355_st (A0.setP 0 3) 1 T 1 d2361_l1 = true := checkDesubChildren_cons_of d2365_ok d2361_l2_ok
private def d2366 : DesubTree := (DG 0 0)
private theorem d2366_ok : checkDesubTree certSigmaS1Tbl h2355_st ((A0.setP 0 3).setS 1 0) d2366 = true := rfl
private def d2361_l0 : List DesubTree := d2366 :: d2361_l1
private theorem d2361_l0_ok : checkDesubChildren certSigmaS1Tbl h2355_st (A0.setP 0 3) 1 T 0 d2361_l0 = true := checkDesubChildren_cons_of d2366_ok d2361_l1_ok
private def d2361 : DesubTree := BS 1 d2361_l0
private theorem d2361_ok : checkDesubTree certSigmaS1Tbl h2355_st (A0.setP 0 3) d2361 = true := checkDesubTree_branchS_of rfl d2361_l0_ok
private def d2356_l3 : List DesubTree := d2361 :: d2356_l4
private theorem d2356_l3_ok : checkDesubChildren certSigmaS1Tbl h2355_st A0 0 F 3 d2356_l3 = true := checkDesubChildren_cons_of d2361_ok d2356_l4_ok
private def d2367_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d2367_tl_ok : checkDesubChildren certSigmaS1Tbl h2355_st (A0.setP 0 2) 1 T 6 d2367_tl = true := rfl
private def d2368 : DesubTree := (DG 0 0)
private theorem d2368_ok : checkDesubTree certSigmaS1Tbl h2355_st ((A0.setP 0 2).setS 1 5) d2368 = true := rfl
private def d2367_l5 : List DesubTree := d2368 :: d2367_tl
private theorem d2367_l5_ok : checkDesubChildren certSigmaS1Tbl h2355_st (A0.setP 0 2) 1 T 5 d2367_l5 = true := checkDesubChildren_cons_of d2368_ok d2367_tl_ok
private def d2369 : DesubTree := (DG 0 0)
private theorem d2369_ok : checkDesubTree certSigmaS1Tbl h2355_st ((A0.setP 0 2).setS 1 4) d2369 = true := rfl
private def d2367_l4 : List DesubTree := d2369 :: d2367_l5
private theorem d2367_l4_ok : checkDesubChildren certSigmaS1Tbl h2355_st (A0.setP 0 2) 1 T 4 d2367_l4 = true := checkDesubChildren_cons_of d2369_ok d2367_l5_ok
private def d2370 : DesubTree := (DG 0 0)
private theorem d2370_ok : checkDesubTree certSigmaS1Tbl h2355_st ((A0.setP 0 2).setS 1 3) d2370 = true := rfl
private def d2367_l3 : List DesubTree := d2370 :: d2367_l4
private theorem d2367_l3_ok : checkDesubChildren certSigmaS1Tbl h2355_st (A0.setP 0 2) 1 T 3 d2367_l3 = true := checkDesubChildren_cons_of d2370_ok d2367_l4_ok
private def d2371 : DesubTree := (DG 0 0)
private theorem d2371_ok : checkDesubTree certSigmaS1Tbl h2355_st ((A0.setP 0 2).setS 1 2) d2371 = true := rfl
private def d2367_l2 : List DesubTree := d2371 :: d2367_l3
private theorem d2367_l2_ok : checkDesubChildren certSigmaS1Tbl h2355_st (A0.setP 0 2) 1 T 2 d2367_l2 = true := checkDesubChildren_cons_of d2371_ok d2367_l3_ok
private def d2372 : DesubTree := (DG 0 0)
private theorem d2372_ok : checkDesubTree certSigmaS1Tbl h2355_st ((A0.setP 0 2).setS 1 1) d2372 = true := rfl
private def d2367_l1 : List DesubTree := d2372 :: d2367_l2
private theorem d2367_l1_ok : checkDesubChildren certSigmaS1Tbl h2355_st (A0.setP 0 2) 1 T 1 d2367_l1 = true := checkDesubChildren_cons_of d2372_ok d2367_l2_ok
private def d2373 : DesubTree := (DG 0 0)
private theorem d2373_ok : checkDesubTree certSigmaS1Tbl h2355_st ((A0.setP 0 2).setS 1 0) d2373 = true := rfl
private def d2367_l0 : List DesubTree := d2373 :: d2367_l1
private theorem d2367_l0_ok : checkDesubChildren certSigmaS1Tbl h2355_st (A0.setP 0 2) 1 T 0 d2367_l0 = true := checkDesubChildren_cons_of d2373_ok d2367_l1_ok
private def d2367 : DesubTree := BS 1 d2367_l0
private theorem d2367_ok : checkDesubTree certSigmaS1Tbl h2355_st (A0.setP 0 2) d2367 = true := checkDesubTree_branchS_of rfl d2367_l0_ok
private def d2356_l2 : List DesubTree := d2367 :: d2356_l3
private theorem d2356_l2_ok : checkDesubChildren certSigmaS1Tbl h2355_st A0 0 F 2 d2356_l2 = true := checkDesubChildren_cons_of d2367_ok d2356_l3_ok
private def d2374_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2374_tl_ok : checkDesubChildren certSigmaS1Tbl h2355_st (A0.setP 0 1) 1 T 4 d2374_tl = true := rfl
private def d2375 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2375_ok : checkDesubTree certSigmaS1Tbl h2355_st ((A0.setP 0 1).setS 1 3) d2375 = true := rfl
private def d2374_l3 : List DesubTree := d2375 :: d2374_tl
private theorem d2374_l3_ok : checkDesubChildren certSigmaS1Tbl h2355_st (A0.setP 0 1) 1 T 3 d2374_l3 = true := checkDesubChildren_cons_of d2375_ok d2374_tl_ok
private def d2376 : DesubTree := (DG 0 0)
private theorem d2376_ok : checkDesubTree certSigmaS1Tbl h2355_st ((A0.setP 0 1).setS 1 2) d2376 = true := rfl
private def d2374_l2 : List DesubTree := d2376 :: d2374_l3
private theorem d2374_l2_ok : checkDesubChildren certSigmaS1Tbl h2355_st (A0.setP 0 1) 1 T 2 d2374_l2 = true := checkDesubChildren_cons_of d2376_ok d2374_l3_ok
private def d2377 : DesubTree := (DG 0 0)
private theorem d2377_ok : checkDesubTree certSigmaS1Tbl h2355_st ((A0.setP 0 1).setS 1 1) d2377 = true := rfl
private def d2374_l1 : List DesubTree := d2377 :: d2374_l2
private theorem d2374_l1_ok : checkDesubChildren certSigmaS1Tbl h2355_st (A0.setP 0 1) 1 T 1 d2374_l1 = true := checkDesubChildren_cons_of d2377_ok d2374_l2_ok
private def d2378 : DesubTree := (DG 0 0)
private theorem d2378_ok : checkDesubTree certSigmaS1Tbl h2355_st ((A0.setP 0 1).setS 1 0) d2378 = true := rfl
private def d2374_l0 : List DesubTree := d2378 :: d2374_l1
private theorem d2374_l0_ok : checkDesubChildren certSigmaS1Tbl h2355_st (A0.setP 0 1) 1 T 0 d2374_l0 = true := checkDesubChildren_cons_of d2378_ok d2374_l1_ok
private def d2374 : DesubTree := BS 1 d2374_l0
private theorem d2374_ok : checkDesubTree certSigmaS1Tbl h2355_st (A0.setP 0 1) d2374 = true := checkDesubTree_branchS_of rfl d2374_l0_ok
private def d2356_l1 : List DesubTree := d2374 :: d2356_l2
private theorem d2356_l1_ok : checkDesubChildren certSigmaS1Tbl h2355_st A0 0 F 1 d2356_l1 = true := checkDesubChildren_cons_of d2374_ok d2356_l2_ok
private def d2379 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2379_ok : checkDesubTree certSigmaS1Tbl h2355_st (A0.setP 0 0) d2379 = true := rfl
private def d2356_l0 : List DesubTree := d2379 :: d2356_l1
private theorem d2356_l0_ok : checkDesubChildren certSigmaS1Tbl h2355_st A0 0 F 0 d2356_l0 = true := checkDesubChildren_cons_of d2379_ok d2356_l1_ok
private def d2356 : DesubTree := BP 0 d2356_l0
private theorem d2356_ok : checkDesubTree certSigmaS1Tbl h2355_st A0 d2356 = true := checkDesubTree_branchP_of rfl d2356_l0_ok
private def h2355 : HereWit := HD d2356
private theorem h2355_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,F,F,T,F] h2355 = true := checkHereWit_deadDesub_of (st' := h2355_st) rfl d2356_ok
private def h2381_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,F,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,F]] [] [])] 7)
private def d2382_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d2382_tl_ok : checkDesubChildren certSigmaS1Tbl h2381_st A0 0 F 8 d2382_tl = true := rfl
private def d2383 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2383_ok : checkDesubTree certSigmaS1Tbl h2381_st (A0.setP 0 7) d2383 = true := rfl
private def d2382_l7 : List DesubTree := d2383 :: d2382_tl
private theorem d2382_l7_ok : checkDesubChildren certSigmaS1Tbl h2381_st A0 0 F 7 d2382_l7 = true := checkDesubChildren_cons_of d2383_ok d2382_tl_ok
private def d2384 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2384_ok : checkDesubTree certSigmaS1Tbl h2381_st (A0.setP 0 6) d2384 = true := rfl
private def d2382_l6 : List DesubTree := d2384 :: d2382_l7
private theorem d2382_l6_ok : checkDesubChildren certSigmaS1Tbl h2381_st A0 0 F 6 d2382_l6 = true := checkDesubChildren_cons_of d2384_ok d2382_l7_ok
private def d2385 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2385_ok : checkDesubTree certSigmaS1Tbl h2381_st (A0.setP 0 5) d2385 = true := rfl
private def d2382_l5 : List DesubTree := d2385 :: d2382_l6
private theorem d2382_l5_ok : checkDesubChildren certSigmaS1Tbl h2381_st A0 0 F 5 d2382_l5 = true := checkDesubChildren_cons_of d2385_ok d2382_l6_ok
private def d2386 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d2386_ok : checkDesubTree certSigmaS1Tbl h2381_st (A0.setP 0 4) d2386 = true := rfl
private def d2382_l4 : List DesubTree := d2386 :: d2382_l5
private theorem d2382_l4_ok : checkDesubChildren certSigmaS1Tbl h2381_st A0 0 F 4 d2382_l4 = true := checkDesubChildren_cons_of d2386_ok d2382_l5_ok
private def d2387_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2387_tl_ok : checkDesubChildren certSigmaS1Tbl h2381_st (A0.setP 0 3) 1 T 5 d2387_tl = true := rfl
private def d2388 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2388_ok : checkDesubTree certSigmaS1Tbl h2381_st ((A0.setP 0 3).setS 1 4) d2388 = true := rfl
private def d2387_l4 : List DesubTree := d2388 :: d2387_tl
private theorem d2387_l4_ok : checkDesubChildren certSigmaS1Tbl h2381_st (A0.setP 0 3) 1 T 4 d2387_l4 = true := checkDesubChildren_cons_of d2388_ok d2387_tl_ok
private def d2389 : DesubTree := (DG 0 0)
private theorem d2389_ok : checkDesubTree certSigmaS1Tbl h2381_st ((A0.setP 0 3).setS 1 3) d2389 = true := rfl
private def d2387_l3 : List DesubTree := d2389 :: d2387_l4
private theorem d2387_l3_ok : checkDesubChildren certSigmaS1Tbl h2381_st (A0.setP 0 3) 1 T 3 d2387_l3 = true := checkDesubChildren_cons_of d2389_ok d2387_l4_ok
private def d2390 : DesubTree := (DG 0 0)
private theorem d2390_ok : checkDesubTree certSigmaS1Tbl h2381_st ((A0.setP 0 3).setS 1 2) d2390 = true := rfl
private def d2387_l2 : List DesubTree := d2390 :: d2387_l3
private theorem d2387_l2_ok : checkDesubChildren certSigmaS1Tbl h2381_st (A0.setP 0 3) 1 T 2 d2387_l2 = true := checkDesubChildren_cons_of d2390_ok d2387_l3_ok
private def d2391 : DesubTree := (DG 0 0)
private theorem d2391_ok : checkDesubTree certSigmaS1Tbl h2381_st ((A0.setP 0 3).setS 1 1) d2391 = true := rfl
private def d2387_l1 : List DesubTree := d2391 :: d2387_l2
private theorem d2387_l1_ok : checkDesubChildren certSigmaS1Tbl h2381_st (A0.setP 0 3) 1 T 1 d2387_l1 = true := checkDesubChildren_cons_of d2391_ok d2387_l2_ok
private def d2392 : DesubTree := (DG 0 0)
private theorem d2392_ok : checkDesubTree certSigmaS1Tbl h2381_st ((A0.setP 0 3).setS 1 0) d2392 = true := rfl
private def d2387_l0 : List DesubTree := d2392 :: d2387_l1
private theorem d2387_l0_ok : checkDesubChildren certSigmaS1Tbl h2381_st (A0.setP 0 3) 1 T 0 d2387_l0 = true := checkDesubChildren_cons_of d2392_ok d2387_l1_ok
private def d2387 : DesubTree := BS 1 d2387_l0
private theorem d2387_ok : checkDesubTree certSigmaS1Tbl h2381_st (A0.setP 0 3) d2387 = true := checkDesubTree_branchS_of rfl d2387_l0_ok
private def d2382_l3 : List DesubTree := d2387 :: d2382_l4
private theorem d2382_l3_ok : checkDesubChildren certSigmaS1Tbl h2381_st A0 0 F 3 d2382_l3 = true := checkDesubChildren_cons_of d2387_ok d2382_l4_ok
private def d2393_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d2393_tl_ok : checkDesubChildren certSigmaS1Tbl h2381_st (A0.setP 0 2) 1 T 6 d2393_tl = true := rfl
private def d2394 : DesubTree := (DG 0 0)
private theorem d2394_ok : checkDesubTree certSigmaS1Tbl h2381_st ((A0.setP 0 2).setS 1 5) d2394 = true := rfl
private def d2393_l5 : List DesubTree := d2394 :: d2393_tl
private theorem d2393_l5_ok : checkDesubChildren certSigmaS1Tbl h2381_st (A0.setP 0 2) 1 T 5 d2393_l5 = true := checkDesubChildren_cons_of d2394_ok d2393_tl_ok
private def d2395 : DesubTree := (DG 0 0)
private theorem d2395_ok : checkDesubTree certSigmaS1Tbl h2381_st ((A0.setP 0 2).setS 1 4) d2395 = true := rfl
private def d2393_l4 : List DesubTree := d2395 :: d2393_l5
private theorem d2393_l4_ok : checkDesubChildren certSigmaS1Tbl h2381_st (A0.setP 0 2) 1 T 4 d2393_l4 = true := checkDesubChildren_cons_of d2395_ok d2393_l5_ok
private def d2396 : DesubTree := (DG 0 0)
private theorem d2396_ok : checkDesubTree certSigmaS1Tbl h2381_st ((A0.setP 0 2).setS 1 3) d2396 = true := rfl
private def d2393_l3 : List DesubTree := d2396 :: d2393_l4
private theorem d2393_l3_ok : checkDesubChildren certSigmaS1Tbl h2381_st (A0.setP 0 2) 1 T 3 d2393_l3 = true := checkDesubChildren_cons_of d2396_ok d2393_l4_ok
private def d2397 : DesubTree := (DG 0 0)
private theorem d2397_ok : checkDesubTree certSigmaS1Tbl h2381_st ((A0.setP 0 2).setS 1 2) d2397 = true := rfl
private def d2393_l2 : List DesubTree := d2397 :: d2393_l3
private theorem d2393_l2_ok : checkDesubChildren certSigmaS1Tbl h2381_st (A0.setP 0 2) 1 T 2 d2393_l2 = true := checkDesubChildren_cons_of d2397_ok d2393_l3_ok
private def d2398 : DesubTree := (DG 0 0)
private theorem d2398_ok : checkDesubTree certSigmaS1Tbl h2381_st ((A0.setP 0 2).setS 1 1) d2398 = true := rfl
private def d2393_l1 : List DesubTree := d2398 :: d2393_l2
private theorem d2393_l1_ok : checkDesubChildren certSigmaS1Tbl h2381_st (A0.setP 0 2) 1 T 1 d2393_l1 = true := checkDesubChildren_cons_of d2398_ok d2393_l2_ok
private def d2399 : DesubTree := (DG 0 0)
private theorem d2399_ok : checkDesubTree certSigmaS1Tbl h2381_st ((A0.setP 0 2).setS 1 0) d2399 = true := rfl
private def d2393_l0 : List DesubTree := d2399 :: d2393_l1
private theorem d2393_l0_ok : checkDesubChildren certSigmaS1Tbl h2381_st (A0.setP 0 2) 1 T 0 d2393_l0 = true := checkDesubChildren_cons_of d2399_ok d2393_l1_ok
private def d2393 : DesubTree := BS 1 d2393_l0
private theorem d2393_ok : checkDesubTree certSigmaS1Tbl h2381_st (A0.setP 0 2) d2393 = true := checkDesubTree_branchS_of rfl d2393_l0_ok
private def d2382_l2 : List DesubTree := d2393 :: d2382_l3
private theorem d2382_l2_ok : checkDesubChildren certSigmaS1Tbl h2381_st A0 0 F 2 d2382_l2 = true := checkDesubChildren_cons_of d2393_ok d2382_l3_ok
private def d2400_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2400_tl_ok : checkDesubChildren certSigmaS1Tbl h2381_st (A0.setP 0 1) 1 T 4 d2400_tl = true := rfl
private def d2401 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2401_ok : checkDesubTree certSigmaS1Tbl h2381_st ((A0.setP 0 1).setS 1 3) d2401 = true := rfl
private def d2400_l3 : List DesubTree := d2401 :: d2400_tl
private theorem d2400_l3_ok : checkDesubChildren certSigmaS1Tbl h2381_st (A0.setP 0 1) 1 T 3 d2400_l3 = true := checkDesubChildren_cons_of d2401_ok d2400_tl_ok
private def d2402 : DesubTree := (DG 0 0)
private theorem d2402_ok : checkDesubTree certSigmaS1Tbl h2381_st ((A0.setP 0 1).setS 1 2) d2402 = true := rfl
private def d2400_l2 : List DesubTree := d2402 :: d2400_l3
private theorem d2400_l2_ok : checkDesubChildren certSigmaS1Tbl h2381_st (A0.setP 0 1) 1 T 2 d2400_l2 = true := checkDesubChildren_cons_of d2402_ok d2400_l3_ok
private def d2403 : DesubTree := (DG 0 0)
private theorem d2403_ok : checkDesubTree certSigmaS1Tbl h2381_st ((A0.setP 0 1).setS 1 1) d2403 = true := rfl
private def d2400_l1 : List DesubTree := d2403 :: d2400_l2
private theorem d2400_l1_ok : checkDesubChildren certSigmaS1Tbl h2381_st (A0.setP 0 1) 1 T 1 d2400_l1 = true := checkDesubChildren_cons_of d2403_ok d2400_l2_ok
private def d2404 : DesubTree := (DG 0 0)
private theorem d2404_ok : checkDesubTree certSigmaS1Tbl h2381_st ((A0.setP 0 1).setS 1 0) d2404 = true := rfl
private def d2400_l0 : List DesubTree := d2404 :: d2400_l1
private theorem d2400_l0_ok : checkDesubChildren certSigmaS1Tbl h2381_st (A0.setP 0 1) 1 T 0 d2400_l0 = true := checkDesubChildren_cons_of d2404_ok d2400_l1_ok
private def d2400 : DesubTree := BS 1 d2400_l0
private theorem d2400_ok : checkDesubTree certSigmaS1Tbl h2381_st (A0.setP 0 1) d2400 = true := checkDesubTree_branchS_of rfl d2400_l0_ok
private def d2382_l1 : List DesubTree := d2400 :: d2382_l2
private theorem d2382_l1_ok : checkDesubChildren certSigmaS1Tbl h2381_st A0 0 F 1 d2382_l1 = true := checkDesubChildren_cons_of d2400_ok d2382_l2_ok
private def d2405 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2405_ok : checkDesubTree certSigmaS1Tbl h2381_st (A0.setP 0 0) d2405 = true := rfl
private def d2382_l0 : List DesubTree := d2405 :: d2382_l1
private theorem d2382_l0_ok : checkDesubChildren certSigmaS1Tbl h2381_st A0 0 F 0 d2382_l0 = true := checkDesubChildren_cons_of d2405_ok d2382_l1_ok
private def d2382 : DesubTree := BP 0 d2382_l0
private theorem d2382_ok : checkDesubTree certSigmaS1Tbl h2381_st A0 d2382 = true := checkDesubTree_branchP_of rfl d2382_l0_ok
private def h2381 : HereWit := HD d2382
private theorem h2381_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,F,F,T,F,F] h2381 = true := checkHereWit_deadDesub_of (st' := h2381_st) rfl d2382_ok
private def t2406 : ShortTree := PF
private theorem t2406_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,F,F,F] t2406 = true := rfl
private def h2408 : HereWit := (HS (SW 544 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h2408_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,F,F,T,F,F,T] h2408 = true := rfl
private def h2410_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,F,F,T,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,F,T,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,F,T,F]] [] [])] 7)
private def d2411_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d2411_tl_ok : checkDesubChildren certSigmaS1Tbl h2410_st A0 0 F 8 d2411_tl = true := rfl
private def d2412 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2412_ok : checkDesubTree certSigmaS1Tbl h2410_st (A0.setP 0 7) d2412 = true := rfl
private def d2411_l7 : List DesubTree := d2412 :: d2411_tl
private theorem d2411_l7_ok : checkDesubChildren certSigmaS1Tbl h2410_st A0 0 F 7 d2411_l7 = true := checkDesubChildren_cons_of d2412_ok d2411_tl_ok
private def d2413 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2413_ok : checkDesubTree certSigmaS1Tbl h2410_st (A0.setP 0 6) d2413 = true := rfl
private def d2411_l6 : List DesubTree := d2413 :: d2411_l7
private theorem d2411_l6_ok : checkDesubChildren certSigmaS1Tbl h2410_st A0 0 F 6 d2411_l6 = true := checkDesubChildren_cons_of d2413_ok d2411_l7_ok
private def d2414 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2414_ok : checkDesubTree certSigmaS1Tbl h2410_st (A0.setP 0 5) d2414 = true := rfl
private def d2411_l5 : List DesubTree := d2414 :: d2411_l6
private theorem d2411_l5_ok : checkDesubChildren certSigmaS1Tbl h2410_st A0 0 F 5 d2411_l5 = true := checkDesubChildren_cons_of d2414_ok d2411_l6_ok
private def d2415 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d2415_ok : checkDesubTree certSigmaS1Tbl h2410_st (A0.setP 0 4) d2415 = true := rfl
private def d2411_l4 : List DesubTree := d2415 :: d2411_l5
private theorem d2411_l4_ok : checkDesubChildren certSigmaS1Tbl h2410_st A0 0 F 4 d2411_l4 = true := checkDesubChildren_cons_of d2415_ok d2411_l5_ok
private def d2416_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2416_tl_ok : checkDesubChildren certSigmaS1Tbl h2410_st (A0.setP 0 3) 1 T 5 d2416_tl = true := rfl
private def d2417 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2417_ok : checkDesubTree certSigmaS1Tbl h2410_st ((A0.setP 0 3).setS 1 4) d2417 = true := rfl
private def d2416_l4 : List DesubTree := d2417 :: d2416_tl
private theorem d2416_l4_ok : checkDesubChildren certSigmaS1Tbl h2410_st (A0.setP 0 3) 1 T 4 d2416_l4 = true := checkDesubChildren_cons_of d2417_ok d2416_tl_ok
private def d2418 : DesubTree := (DG 0 0)
private theorem d2418_ok : checkDesubTree certSigmaS1Tbl h2410_st ((A0.setP 0 3).setS 1 3) d2418 = true := rfl
private def d2416_l3 : List DesubTree := d2418 :: d2416_l4
private theorem d2416_l3_ok : checkDesubChildren certSigmaS1Tbl h2410_st (A0.setP 0 3) 1 T 3 d2416_l3 = true := checkDesubChildren_cons_of d2418_ok d2416_l4_ok
private def d2419 : DesubTree := (DG 0 0)
private theorem d2419_ok : checkDesubTree certSigmaS1Tbl h2410_st ((A0.setP 0 3).setS 1 2) d2419 = true := rfl
private def d2416_l2 : List DesubTree := d2419 :: d2416_l3
private theorem d2416_l2_ok : checkDesubChildren certSigmaS1Tbl h2410_st (A0.setP 0 3) 1 T 2 d2416_l2 = true := checkDesubChildren_cons_of d2419_ok d2416_l3_ok
private def d2420 : DesubTree := (DG 0 0)
private theorem d2420_ok : checkDesubTree certSigmaS1Tbl h2410_st ((A0.setP 0 3).setS 1 1) d2420 = true := rfl
private def d2416_l1 : List DesubTree := d2420 :: d2416_l2
private theorem d2416_l1_ok : checkDesubChildren certSigmaS1Tbl h2410_st (A0.setP 0 3) 1 T 1 d2416_l1 = true := checkDesubChildren_cons_of d2420_ok d2416_l2_ok
private def d2421 : DesubTree := (DG 0 0)
private theorem d2421_ok : checkDesubTree certSigmaS1Tbl h2410_st ((A0.setP 0 3).setS 1 0) d2421 = true := rfl
private def d2416_l0 : List DesubTree := d2421 :: d2416_l1
private theorem d2416_l0_ok : checkDesubChildren certSigmaS1Tbl h2410_st (A0.setP 0 3) 1 T 0 d2416_l0 = true := checkDesubChildren_cons_of d2421_ok d2416_l1_ok
private def d2416 : DesubTree := BS 1 d2416_l0
private theorem d2416_ok : checkDesubTree certSigmaS1Tbl h2410_st (A0.setP 0 3) d2416 = true := checkDesubTree_branchS_of rfl d2416_l0_ok
private def d2411_l3 : List DesubTree := d2416 :: d2411_l4
private theorem d2411_l3_ok : checkDesubChildren certSigmaS1Tbl h2410_st A0 0 F 3 d2411_l3 = true := checkDesubChildren_cons_of d2416_ok d2411_l4_ok
private def d2422_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d2422_tl_ok : checkDesubChildren certSigmaS1Tbl h2410_st (A0.setP 0 2) 1 T 6 d2422_tl = true := rfl
private def d2423 : DesubTree := (DG 0 0)
private theorem d2423_ok : checkDesubTree certSigmaS1Tbl h2410_st ((A0.setP 0 2).setS 1 5) d2423 = true := rfl
private def d2422_l5 : List DesubTree := d2423 :: d2422_tl
private theorem d2422_l5_ok : checkDesubChildren certSigmaS1Tbl h2410_st (A0.setP 0 2) 1 T 5 d2422_l5 = true := checkDesubChildren_cons_of d2423_ok d2422_tl_ok
private def d2424 : DesubTree := (DG 0 0)
private theorem d2424_ok : checkDesubTree certSigmaS1Tbl h2410_st ((A0.setP 0 2).setS 1 4) d2424 = true := rfl
private def d2422_l4 : List DesubTree := d2424 :: d2422_l5
private theorem d2422_l4_ok : checkDesubChildren certSigmaS1Tbl h2410_st (A0.setP 0 2) 1 T 4 d2422_l4 = true := checkDesubChildren_cons_of d2424_ok d2422_l5_ok
private def d2425 : DesubTree := (DG 0 0)
private theorem d2425_ok : checkDesubTree certSigmaS1Tbl h2410_st ((A0.setP 0 2).setS 1 3) d2425 = true := rfl
private def d2422_l3 : List DesubTree := d2425 :: d2422_l4
private theorem d2422_l3_ok : checkDesubChildren certSigmaS1Tbl h2410_st (A0.setP 0 2) 1 T 3 d2422_l3 = true := checkDesubChildren_cons_of d2425_ok d2422_l4_ok
private def d2426 : DesubTree := (DG 0 0)
private theorem d2426_ok : checkDesubTree certSigmaS1Tbl h2410_st ((A0.setP 0 2).setS 1 2) d2426 = true := rfl
private def d2422_l2 : List DesubTree := d2426 :: d2422_l3
private theorem d2422_l2_ok : checkDesubChildren certSigmaS1Tbl h2410_st (A0.setP 0 2) 1 T 2 d2422_l2 = true := checkDesubChildren_cons_of d2426_ok d2422_l3_ok
private def d2427 : DesubTree := (DG 0 0)
private theorem d2427_ok : checkDesubTree certSigmaS1Tbl h2410_st ((A0.setP 0 2).setS 1 1) d2427 = true := rfl
private def d2422_l1 : List DesubTree := d2427 :: d2422_l2
private theorem d2422_l1_ok : checkDesubChildren certSigmaS1Tbl h2410_st (A0.setP 0 2) 1 T 1 d2422_l1 = true := checkDesubChildren_cons_of d2427_ok d2422_l2_ok
private def d2428 : DesubTree := (DG 0 0)
private theorem d2428_ok : checkDesubTree certSigmaS1Tbl h2410_st ((A0.setP 0 2).setS 1 0) d2428 = true := rfl
private def d2422_l0 : List DesubTree := d2428 :: d2422_l1
private theorem d2422_l0_ok : checkDesubChildren certSigmaS1Tbl h2410_st (A0.setP 0 2) 1 T 0 d2422_l0 = true := checkDesubChildren_cons_of d2428_ok d2422_l1_ok
private def d2422 : DesubTree := BS 1 d2422_l0
private theorem d2422_ok : checkDesubTree certSigmaS1Tbl h2410_st (A0.setP 0 2) d2422 = true := checkDesubTree_branchS_of rfl d2422_l0_ok
private def d2411_l2 : List DesubTree := d2422 :: d2411_l3
private theorem d2411_l2_ok : checkDesubChildren certSigmaS1Tbl h2410_st A0 0 F 2 d2411_l2 = true := checkDesubChildren_cons_of d2422_ok d2411_l3_ok
private def d2429_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2429_tl_ok : checkDesubChildren certSigmaS1Tbl h2410_st (A0.setP 0 1) 1 T 4 d2429_tl = true := rfl
private def d2430 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2430_ok : checkDesubTree certSigmaS1Tbl h2410_st ((A0.setP 0 1).setS 1 3) d2430 = true := rfl
private def d2429_l3 : List DesubTree := d2430 :: d2429_tl
private theorem d2429_l3_ok : checkDesubChildren certSigmaS1Tbl h2410_st (A0.setP 0 1) 1 T 3 d2429_l3 = true := checkDesubChildren_cons_of d2430_ok d2429_tl_ok
private def d2431 : DesubTree := (DG 0 0)
private theorem d2431_ok : checkDesubTree certSigmaS1Tbl h2410_st ((A0.setP 0 1).setS 1 2) d2431 = true := rfl
private def d2429_l2 : List DesubTree := d2431 :: d2429_l3
private theorem d2429_l2_ok : checkDesubChildren certSigmaS1Tbl h2410_st (A0.setP 0 1) 1 T 2 d2429_l2 = true := checkDesubChildren_cons_of d2431_ok d2429_l3_ok
private def d2432 : DesubTree := (DG 0 0)
private theorem d2432_ok : checkDesubTree certSigmaS1Tbl h2410_st ((A0.setP 0 1).setS 1 1) d2432 = true := rfl
private def d2429_l1 : List DesubTree := d2432 :: d2429_l2
private theorem d2429_l1_ok : checkDesubChildren certSigmaS1Tbl h2410_st (A0.setP 0 1) 1 T 1 d2429_l1 = true := checkDesubChildren_cons_of d2432_ok d2429_l2_ok
private def d2433 : DesubTree := (DG 0 0)
private theorem d2433_ok : checkDesubTree certSigmaS1Tbl h2410_st ((A0.setP 0 1).setS 1 0) d2433 = true := rfl
private def d2429_l0 : List DesubTree := d2433 :: d2429_l1
private theorem d2429_l0_ok : checkDesubChildren certSigmaS1Tbl h2410_st (A0.setP 0 1) 1 T 0 d2429_l0 = true := checkDesubChildren_cons_of d2433_ok d2429_l1_ok
private def d2429 : DesubTree := BS 1 d2429_l0
private theorem d2429_ok : checkDesubTree certSigmaS1Tbl h2410_st (A0.setP 0 1) d2429 = true := checkDesubTree_branchS_of rfl d2429_l0_ok
private def d2411_l1 : List DesubTree := d2429 :: d2411_l2
private theorem d2411_l1_ok : checkDesubChildren certSigmaS1Tbl h2410_st A0 0 F 1 d2411_l1 = true := checkDesubChildren_cons_of d2429_ok d2411_l2_ok
private def d2434 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2434_ok : checkDesubTree certSigmaS1Tbl h2410_st (A0.setP 0 0) d2434 = true := rfl
private def d2411_l0 : List DesubTree := d2434 :: d2411_l1
private theorem d2411_l0_ok : checkDesubChildren certSigmaS1Tbl h2410_st A0 0 F 0 d2411_l0 = true := checkDesubChildren_cons_of d2434_ok d2411_l1_ok
private def d2411 : DesubTree := BP 0 d2411_l0
private theorem d2411_ok : checkDesubTree certSigmaS1Tbl h2410_st A0 d2411 = true := checkDesubTree_branchP_of rfl d2411_l0_ok
private def h2410 : HereWit := HD d2411
private theorem h2410_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,F,F,T,F,F,T,F] h2410 = true := checkHereWit_deadDesub_of (st' := h2410_st) rfl d2411_ok
private def t2435 : ShortTree := PF
private theorem t2435_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,F,F,T,F,F] t2435 = true := rfl
private def h2437_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T]] [] [])] 7)
private def d2438_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d2438_tl_ok : checkDesubChildren certSigmaS1Tbl h2437_st A0 0 F 8 d2438_tl = true := rfl
private def d2439 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2439_ok : checkDesubTree certSigmaS1Tbl h2437_st (A0.setP 0 7) d2439 = true := rfl
private def d2438_l7 : List DesubTree := d2439 :: d2438_tl
private theorem d2438_l7_ok : checkDesubChildren certSigmaS1Tbl h2437_st A0 0 F 7 d2438_l7 = true := checkDesubChildren_cons_of d2439_ok d2438_tl_ok
private def d2440 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2440_ok : checkDesubTree certSigmaS1Tbl h2437_st (A0.setP 0 6) d2440 = true := rfl
private def d2438_l6 : List DesubTree := d2440 :: d2438_l7
private theorem d2438_l6_ok : checkDesubChildren certSigmaS1Tbl h2437_st A0 0 F 6 d2438_l6 = true := checkDesubChildren_cons_of d2440_ok d2438_l7_ok
private def d2441 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2441_ok : checkDesubTree certSigmaS1Tbl h2437_st (A0.setP 0 5) d2441 = true := rfl
private def d2438_l5 : List DesubTree := d2441 :: d2438_l6
private theorem d2438_l5_ok : checkDesubChildren certSigmaS1Tbl h2437_st A0 0 F 5 d2438_l5 = true := checkDesubChildren_cons_of d2441_ok d2438_l6_ok
private def d2442 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d2442_ok : checkDesubTree certSigmaS1Tbl h2437_st (A0.setP 0 4) d2442 = true := rfl
private def d2438_l4 : List DesubTree := d2442 :: d2438_l5
private theorem d2438_l4_ok : checkDesubChildren certSigmaS1Tbl h2437_st A0 0 F 4 d2438_l4 = true := checkDesubChildren_cons_of d2442_ok d2438_l5_ok
private def d2443_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2443_tl_ok : checkDesubChildren certSigmaS1Tbl h2437_st (A0.setP 0 3) 1 T 5 d2443_tl = true := rfl
private def d2444 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2444_ok : checkDesubTree certSigmaS1Tbl h2437_st ((A0.setP 0 3).setS 1 4) d2444 = true := rfl
private def d2443_l4 : List DesubTree := d2444 :: d2443_tl
private theorem d2443_l4_ok : checkDesubChildren certSigmaS1Tbl h2437_st (A0.setP 0 3) 1 T 4 d2443_l4 = true := checkDesubChildren_cons_of d2444_ok d2443_tl_ok
private def d2445 : DesubTree := (DG 0 0)
private theorem d2445_ok : checkDesubTree certSigmaS1Tbl h2437_st ((A0.setP 0 3).setS 1 3) d2445 = true := rfl
private def d2443_l3 : List DesubTree := d2445 :: d2443_l4
private theorem d2443_l3_ok : checkDesubChildren certSigmaS1Tbl h2437_st (A0.setP 0 3) 1 T 3 d2443_l3 = true := checkDesubChildren_cons_of d2445_ok d2443_l4_ok
private def d2446 : DesubTree := (DG 0 0)
private theorem d2446_ok : checkDesubTree certSigmaS1Tbl h2437_st ((A0.setP 0 3).setS 1 2) d2446 = true := rfl
private def d2443_l2 : List DesubTree := d2446 :: d2443_l3
private theorem d2443_l2_ok : checkDesubChildren certSigmaS1Tbl h2437_st (A0.setP 0 3) 1 T 2 d2443_l2 = true := checkDesubChildren_cons_of d2446_ok d2443_l3_ok
private def d2447 : DesubTree := (DG 0 0)
private theorem d2447_ok : checkDesubTree certSigmaS1Tbl h2437_st ((A0.setP 0 3).setS 1 1) d2447 = true := rfl
private def d2443_l1 : List DesubTree := d2447 :: d2443_l2
private theorem d2443_l1_ok : checkDesubChildren certSigmaS1Tbl h2437_st (A0.setP 0 3) 1 T 1 d2443_l1 = true := checkDesubChildren_cons_of d2447_ok d2443_l2_ok
private def d2448 : DesubTree := (DG 0 0)
private theorem d2448_ok : checkDesubTree certSigmaS1Tbl h2437_st ((A0.setP 0 3).setS 1 0) d2448 = true := rfl
private def d2443_l0 : List DesubTree := d2448 :: d2443_l1
private theorem d2443_l0_ok : checkDesubChildren certSigmaS1Tbl h2437_st (A0.setP 0 3) 1 T 0 d2443_l0 = true := checkDesubChildren_cons_of d2448_ok d2443_l1_ok
private def d2443 : DesubTree := BS 1 d2443_l0
private theorem d2443_ok : checkDesubTree certSigmaS1Tbl h2437_st (A0.setP 0 3) d2443 = true := checkDesubTree_branchS_of rfl d2443_l0_ok
private def d2438_l3 : List DesubTree := d2443 :: d2438_l4
private theorem d2438_l3_ok : checkDesubChildren certSigmaS1Tbl h2437_st A0 0 F 3 d2438_l3 = true := checkDesubChildren_cons_of d2443_ok d2438_l4_ok
private def d2449_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d2449_tl_ok : checkDesubChildren certSigmaS1Tbl h2437_st (A0.setP 0 2) 1 T 6 d2449_tl = true := rfl
private def d2450 : DesubTree := (DG 0 0)
private theorem d2450_ok : checkDesubTree certSigmaS1Tbl h2437_st ((A0.setP 0 2).setS 1 5) d2450 = true := rfl
private def d2449_l5 : List DesubTree := d2450 :: d2449_tl
private theorem d2449_l5_ok : checkDesubChildren certSigmaS1Tbl h2437_st (A0.setP 0 2) 1 T 5 d2449_l5 = true := checkDesubChildren_cons_of d2450_ok d2449_tl_ok
private def d2451 : DesubTree := (DG 0 0)
private theorem d2451_ok : checkDesubTree certSigmaS1Tbl h2437_st ((A0.setP 0 2).setS 1 4) d2451 = true := rfl
private def d2449_l4 : List DesubTree := d2451 :: d2449_l5
private theorem d2449_l4_ok : checkDesubChildren certSigmaS1Tbl h2437_st (A0.setP 0 2) 1 T 4 d2449_l4 = true := checkDesubChildren_cons_of d2451_ok d2449_l5_ok
private def d2452 : DesubTree := (DG 0 0)
private theorem d2452_ok : checkDesubTree certSigmaS1Tbl h2437_st ((A0.setP 0 2).setS 1 3) d2452 = true := rfl
private def d2449_l3 : List DesubTree := d2452 :: d2449_l4
private theorem d2449_l3_ok : checkDesubChildren certSigmaS1Tbl h2437_st (A0.setP 0 2) 1 T 3 d2449_l3 = true := checkDesubChildren_cons_of d2452_ok d2449_l4_ok
private def d2453 : DesubTree := (DG 0 0)
private theorem d2453_ok : checkDesubTree certSigmaS1Tbl h2437_st ((A0.setP 0 2).setS 1 2) d2453 = true := rfl
private def d2449_l2 : List DesubTree := d2453 :: d2449_l3
private theorem d2449_l2_ok : checkDesubChildren certSigmaS1Tbl h2437_st (A0.setP 0 2) 1 T 2 d2449_l2 = true := checkDesubChildren_cons_of d2453_ok d2449_l3_ok
private def d2454 : DesubTree := (DG 0 0)
private theorem d2454_ok : checkDesubTree certSigmaS1Tbl h2437_st ((A0.setP 0 2).setS 1 1) d2454 = true := rfl
private def d2449_l1 : List DesubTree := d2454 :: d2449_l2
private theorem d2449_l1_ok : checkDesubChildren certSigmaS1Tbl h2437_st (A0.setP 0 2) 1 T 1 d2449_l1 = true := checkDesubChildren_cons_of d2454_ok d2449_l2_ok
private def d2455 : DesubTree := (DG 0 0)
private theorem d2455_ok : checkDesubTree certSigmaS1Tbl h2437_st ((A0.setP 0 2).setS 1 0) d2455 = true := rfl
private def d2449_l0 : List DesubTree := d2455 :: d2449_l1
private theorem d2449_l0_ok : checkDesubChildren certSigmaS1Tbl h2437_st (A0.setP 0 2) 1 T 0 d2449_l0 = true := checkDesubChildren_cons_of d2455_ok d2449_l1_ok
private def d2449 : DesubTree := BS 1 d2449_l0
private theorem d2449_ok : checkDesubTree certSigmaS1Tbl h2437_st (A0.setP 0 2) d2449 = true := checkDesubTree_branchS_of rfl d2449_l0_ok
private def d2438_l2 : List DesubTree := d2449 :: d2438_l3
private theorem d2438_l2_ok : checkDesubChildren certSigmaS1Tbl h2437_st A0 0 F 2 d2438_l2 = true := checkDesubChildren_cons_of d2449_ok d2438_l3_ok
private def d2456_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2456_tl_ok : checkDesubChildren certSigmaS1Tbl h2437_st (A0.setP 0 1) 1 T 4 d2456_tl = true := rfl
private def d2457 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2457_ok : checkDesubTree certSigmaS1Tbl h2437_st ((A0.setP 0 1).setS 1 3) d2457 = true := rfl
private def d2456_l3 : List DesubTree := d2457 :: d2456_tl
private theorem d2456_l3_ok : checkDesubChildren certSigmaS1Tbl h2437_st (A0.setP 0 1) 1 T 3 d2456_l3 = true := checkDesubChildren_cons_of d2457_ok d2456_tl_ok
private def d2458 : DesubTree := (DG 0 0)
private theorem d2458_ok : checkDesubTree certSigmaS1Tbl h2437_st ((A0.setP 0 1).setS 1 2) d2458 = true := rfl
private def d2456_l2 : List DesubTree := d2458 :: d2456_l3
private theorem d2456_l2_ok : checkDesubChildren certSigmaS1Tbl h2437_st (A0.setP 0 1) 1 T 2 d2456_l2 = true := checkDesubChildren_cons_of d2458_ok d2456_l3_ok
private def d2459 : DesubTree := (DG 0 0)
private theorem d2459_ok : checkDesubTree certSigmaS1Tbl h2437_st ((A0.setP 0 1).setS 1 1) d2459 = true := rfl
private def d2456_l1 : List DesubTree := d2459 :: d2456_l2
private theorem d2456_l1_ok : checkDesubChildren certSigmaS1Tbl h2437_st (A0.setP 0 1) 1 T 1 d2456_l1 = true := checkDesubChildren_cons_of d2459_ok d2456_l2_ok
private def d2460 : DesubTree := (DG 0 0)
private theorem d2460_ok : checkDesubTree certSigmaS1Tbl h2437_st ((A0.setP 0 1).setS 1 0) d2460 = true := rfl
private def d2456_l0 : List DesubTree := d2460 :: d2456_l1
private theorem d2456_l0_ok : checkDesubChildren certSigmaS1Tbl h2437_st (A0.setP 0 1) 1 T 0 d2456_l0 = true := checkDesubChildren_cons_of d2460_ok d2456_l1_ok
private def d2456 : DesubTree := BS 1 d2456_l0
private theorem d2456_ok : checkDesubTree certSigmaS1Tbl h2437_st (A0.setP 0 1) d2456 = true := checkDesubTree_branchS_of rfl d2456_l0_ok
private def d2438_l1 : List DesubTree := d2456 :: d2438_l2
private theorem d2438_l1_ok : checkDesubChildren certSigmaS1Tbl h2437_st A0 0 F 1 d2438_l1 = true := checkDesubChildren_cons_of d2456_ok d2438_l2_ok
private def d2461 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2461_ok : checkDesubTree certSigmaS1Tbl h2437_st (A0.setP 0 0) d2461 = true := rfl
private def d2438_l0 : List DesubTree := d2461 :: d2438_l1
private theorem d2438_l0_ok : checkDesubChildren certSigmaS1Tbl h2437_st A0 0 F 0 d2438_l0 = true := checkDesubChildren_cons_of d2461_ok d2438_l1_ok
private def d2438 : DesubTree := BP 0 d2438_l0
private theorem d2438_ok : checkDesubTree certSigmaS1Tbl h2437_st A0 d2438 = true := checkDesubTree_branchP_of rfl d2438_l0_ok
private def h2437 : HereWit := HD d2438
private theorem h2437_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,F,F,T,F,F,T,F,T] h2437 = true := checkHereWit_deadDesub_of (st' := h2437_st) rfl d2438_ok
private def t2462 : ShortTree := PF
private theorem t2462_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,F,F,T,F,T,F] t2462 = true := rfl
private def h2464_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T]] [] [])] 7)
private def d2465_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d2465_tl_ok : checkDesubChildren certSigmaS1Tbl h2464_st A0 0 F 8 d2465_tl = true := rfl
private def d2466 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2466_ok : checkDesubTree certSigmaS1Tbl h2464_st (A0.setP 0 7) d2466 = true := rfl
private def d2465_l7 : List DesubTree := d2466 :: d2465_tl
private theorem d2465_l7_ok : checkDesubChildren certSigmaS1Tbl h2464_st A0 0 F 7 d2465_l7 = true := checkDesubChildren_cons_of d2466_ok d2465_tl_ok
private def d2467 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2467_ok : checkDesubTree certSigmaS1Tbl h2464_st (A0.setP 0 6) d2467 = true := rfl
private def d2465_l6 : List DesubTree := d2467 :: d2465_l7
private theorem d2465_l6_ok : checkDesubChildren certSigmaS1Tbl h2464_st A0 0 F 6 d2465_l6 = true := checkDesubChildren_cons_of d2467_ok d2465_l7_ok
private def d2468 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2468_ok : checkDesubTree certSigmaS1Tbl h2464_st (A0.setP 0 5) d2468 = true := rfl
private def d2465_l5 : List DesubTree := d2468 :: d2465_l6
private theorem d2465_l5_ok : checkDesubChildren certSigmaS1Tbl h2464_st A0 0 F 5 d2465_l5 = true := checkDesubChildren_cons_of d2468_ok d2465_l6_ok
private def d2469 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d2469_ok : checkDesubTree certSigmaS1Tbl h2464_st (A0.setP 0 4) d2469 = true := rfl
private def d2465_l4 : List DesubTree := d2469 :: d2465_l5
private theorem d2465_l4_ok : checkDesubChildren certSigmaS1Tbl h2464_st A0 0 F 4 d2465_l4 = true := checkDesubChildren_cons_of d2469_ok d2465_l5_ok
private def d2470_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2470_tl_ok : checkDesubChildren certSigmaS1Tbl h2464_st (A0.setP 0 3) 1 T 5 d2470_tl = true := rfl
private def d2471 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2471_ok : checkDesubTree certSigmaS1Tbl h2464_st ((A0.setP 0 3).setS 1 4) d2471 = true := rfl
private def d2470_l4 : List DesubTree := d2471 :: d2470_tl
private theorem d2470_l4_ok : checkDesubChildren certSigmaS1Tbl h2464_st (A0.setP 0 3) 1 T 4 d2470_l4 = true := checkDesubChildren_cons_of d2471_ok d2470_tl_ok
private def d2472 : DesubTree := (DG 0 0)
private theorem d2472_ok : checkDesubTree certSigmaS1Tbl h2464_st ((A0.setP 0 3).setS 1 3) d2472 = true := rfl
private def d2470_l3 : List DesubTree := d2472 :: d2470_l4
private theorem d2470_l3_ok : checkDesubChildren certSigmaS1Tbl h2464_st (A0.setP 0 3) 1 T 3 d2470_l3 = true := checkDesubChildren_cons_of d2472_ok d2470_l4_ok
private def d2473 : DesubTree := (DG 0 0)
private theorem d2473_ok : checkDesubTree certSigmaS1Tbl h2464_st ((A0.setP 0 3).setS 1 2) d2473 = true := rfl
private def d2470_l2 : List DesubTree := d2473 :: d2470_l3
private theorem d2470_l2_ok : checkDesubChildren certSigmaS1Tbl h2464_st (A0.setP 0 3) 1 T 2 d2470_l2 = true := checkDesubChildren_cons_of d2473_ok d2470_l3_ok
private def d2474 : DesubTree := (DG 0 0)
private theorem d2474_ok : checkDesubTree certSigmaS1Tbl h2464_st ((A0.setP 0 3).setS 1 1) d2474 = true := rfl
private def d2470_l1 : List DesubTree := d2474 :: d2470_l2
private theorem d2470_l1_ok : checkDesubChildren certSigmaS1Tbl h2464_st (A0.setP 0 3) 1 T 1 d2470_l1 = true := checkDesubChildren_cons_of d2474_ok d2470_l2_ok
private def d2475 : DesubTree := (DG 0 0)
private theorem d2475_ok : checkDesubTree certSigmaS1Tbl h2464_st ((A0.setP 0 3).setS 1 0) d2475 = true := rfl
private def d2470_l0 : List DesubTree := d2475 :: d2470_l1
private theorem d2470_l0_ok : checkDesubChildren certSigmaS1Tbl h2464_st (A0.setP 0 3) 1 T 0 d2470_l0 = true := checkDesubChildren_cons_of d2475_ok d2470_l1_ok
private def d2470 : DesubTree := BS 1 d2470_l0
private theorem d2470_ok : checkDesubTree certSigmaS1Tbl h2464_st (A0.setP 0 3) d2470 = true := checkDesubTree_branchS_of rfl d2470_l0_ok
private def d2465_l3 : List DesubTree := d2470 :: d2465_l4
private theorem d2465_l3_ok : checkDesubChildren certSigmaS1Tbl h2464_st A0 0 F 3 d2465_l3 = true := checkDesubChildren_cons_of d2470_ok d2465_l4_ok
private def d2476_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d2476_tl_ok : checkDesubChildren certSigmaS1Tbl h2464_st (A0.setP 0 2) 1 T 6 d2476_tl = true := rfl
private def d2477 : DesubTree := (DG 0 0)
private theorem d2477_ok : checkDesubTree certSigmaS1Tbl h2464_st ((A0.setP 0 2).setS 1 5) d2477 = true := rfl
private def d2476_l5 : List DesubTree := d2477 :: d2476_tl
private theorem d2476_l5_ok : checkDesubChildren certSigmaS1Tbl h2464_st (A0.setP 0 2) 1 T 5 d2476_l5 = true := checkDesubChildren_cons_of d2477_ok d2476_tl_ok
private def d2478 : DesubTree := (DG 0 0)
private theorem d2478_ok : checkDesubTree certSigmaS1Tbl h2464_st ((A0.setP 0 2).setS 1 4) d2478 = true := rfl
private def d2476_l4 : List DesubTree := d2478 :: d2476_l5
private theorem d2476_l4_ok : checkDesubChildren certSigmaS1Tbl h2464_st (A0.setP 0 2) 1 T 4 d2476_l4 = true := checkDesubChildren_cons_of d2478_ok d2476_l5_ok
private def d2479 : DesubTree := (DG 0 0)
private theorem d2479_ok : checkDesubTree certSigmaS1Tbl h2464_st ((A0.setP 0 2).setS 1 3) d2479 = true := rfl
private def d2476_l3 : List DesubTree := d2479 :: d2476_l4
private theorem d2476_l3_ok : checkDesubChildren certSigmaS1Tbl h2464_st (A0.setP 0 2) 1 T 3 d2476_l3 = true := checkDesubChildren_cons_of d2479_ok d2476_l4_ok
private def d2480 : DesubTree := (DG 0 0)
private theorem d2480_ok : checkDesubTree certSigmaS1Tbl h2464_st ((A0.setP 0 2).setS 1 2) d2480 = true := rfl
private def d2476_l2 : List DesubTree := d2480 :: d2476_l3
private theorem d2476_l2_ok : checkDesubChildren certSigmaS1Tbl h2464_st (A0.setP 0 2) 1 T 2 d2476_l2 = true := checkDesubChildren_cons_of d2480_ok d2476_l3_ok
private def d2481 : DesubTree := (DG 0 0)
private theorem d2481_ok : checkDesubTree certSigmaS1Tbl h2464_st ((A0.setP 0 2).setS 1 1) d2481 = true := rfl
private def d2476_l1 : List DesubTree := d2481 :: d2476_l2
private theorem d2476_l1_ok : checkDesubChildren certSigmaS1Tbl h2464_st (A0.setP 0 2) 1 T 1 d2476_l1 = true := checkDesubChildren_cons_of d2481_ok d2476_l2_ok
private def d2482 : DesubTree := (DG 0 0)
private theorem d2482_ok : checkDesubTree certSigmaS1Tbl h2464_st ((A0.setP 0 2).setS 1 0) d2482 = true := rfl
private def d2476_l0 : List DesubTree := d2482 :: d2476_l1
private theorem d2476_l0_ok : checkDesubChildren certSigmaS1Tbl h2464_st (A0.setP 0 2) 1 T 0 d2476_l0 = true := checkDesubChildren_cons_of d2482_ok d2476_l1_ok
private def d2476 : DesubTree := BS 1 d2476_l0
private theorem d2476_ok : checkDesubTree certSigmaS1Tbl h2464_st (A0.setP 0 2) d2476 = true := checkDesubTree_branchS_of rfl d2476_l0_ok
private def d2465_l2 : List DesubTree := d2476 :: d2465_l3
private theorem d2465_l2_ok : checkDesubChildren certSigmaS1Tbl h2464_st A0 0 F 2 d2465_l2 = true := checkDesubChildren_cons_of d2476_ok d2465_l3_ok
private def d2483_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2483_tl_ok : checkDesubChildren certSigmaS1Tbl h2464_st (A0.setP 0 1) 1 T 4 d2483_tl = true := rfl
private def d2484 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2484_ok : checkDesubTree certSigmaS1Tbl h2464_st ((A0.setP 0 1).setS 1 3) d2484 = true := rfl
private def d2483_l3 : List DesubTree := d2484 :: d2483_tl
private theorem d2483_l3_ok : checkDesubChildren certSigmaS1Tbl h2464_st (A0.setP 0 1) 1 T 3 d2483_l3 = true := checkDesubChildren_cons_of d2484_ok d2483_tl_ok
private def d2485 : DesubTree := (DG 0 0)
private theorem d2485_ok : checkDesubTree certSigmaS1Tbl h2464_st ((A0.setP 0 1).setS 1 2) d2485 = true := rfl
private def d2483_l2 : List DesubTree := d2485 :: d2483_l3
private theorem d2483_l2_ok : checkDesubChildren certSigmaS1Tbl h2464_st (A0.setP 0 1) 1 T 2 d2483_l2 = true := checkDesubChildren_cons_of d2485_ok d2483_l3_ok
private def d2486 : DesubTree := (DG 0 0)
private theorem d2486_ok : checkDesubTree certSigmaS1Tbl h2464_st ((A0.setP 0 1).setS 1 1) d2486 = true := rfl
private def d2483_l1 : List DesubTree := d2486 :: d2483_l2
private theorem d2483_l1_ok : checkDesubChildren certSigmaS1Tbl h2464_st (A0.setP 0 1) 1 T 1 d2483_l1 = true := checkDesubChildren_cons_of d2486_ok d2483_l2_ok
private def d2487 : DesubTree := (DG 0 0)
private theorem d2487_ok : checkDesubTree certSigmaS1Tbl h2464_st ((A0.setP 0 1).setS 1 0) d2487 = true := rfl
private def d2483_l0 : List DesubTree := d2487 :: d2483_l1
private theorem d2483_l0_ok : checkDesubChildren certSigmaS1Tbl h2464_st (A0.setP 0 1) 1 T 0 d2483_l0 = true := checkDesubChildren_cons_of d2487_ok d2483_l1_ok
private def d2483 : DesubTree := BS 1 d2483_l0
private theorem d2483_ok : checkDesubTree certSigmaS1Tbl h2464_st (A0.setP 0 1) d2483 = true := checkDesubTree_branchS_of rfl d2483_l0_ok
private def d2465_l1 : List DesubTree := d2483 :: d2465_l2
private theorem d2465_l1_ok : checkDesubChildren certSigmaS1Tbl h2464_st A0 0 F 1 d2465_l1 = true := checkDesubChildren_cons_of d2483_ok d2465_l2_ok
private def d2488 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2488_ok : checkDesubTree certSigmaS1Tbl h2464_st (A0.setP 0 0) d2488 = true := rfl
private def d2465_l0 : List DesubTree := d2488 :: d2465_l1
private theorem d2465_l0_ok : checkDesubChildren certSigmaS1Tbl h2464_st A0 0 F 0 d2465_l0 = true := checkDesubChildren_cons_of d2488_ok d2465_l1_ok
private def d2465 : DesubTree := BP 0 d2465_l0
private theorem d2465_ok : checkDesubTree certSigmaS1Tbl h2464_st A0 d2465 = true := checkDesubTree_branchP_of rfl d2465_l0_ok
private def h2464 : HereWit := HD d2465
private theorem h2464_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,F,F,T,F,F,T,F,T,T] h2464 = true := checkHereWit_deadDesub_of (st' := h2464_st) rfl d2465_ok
private def h2490_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F]] [] [])] 7)
private def d2491_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d2491_tl_ok : checkDesubChildren certSigmaS1Tbl h2490_st A0 0 F 8 d2491_tl = true := rfl
private def d2492 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2492_ok : checkDesubTree certSigmaS1Tbl h2490_st (A0.setP 0 7) d2492 = true := rfl
private def d2491_l7 : List DesubTree := d2492 :: d2491_tl
private theorem d2491_l7_ok : checkDesubChildren certSigmaS1Tbl h2490_st A0 0 F 7 d2491_l7 = true := checkDesubChildren_cons_of d2492_ok d2491_tl_ok
private def d2493 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2493_ok : checkDesubTree certSigmaS1Tbl h2490_st (A0.setP 0 6) d2493 = true := rfl
private def d2491_l6 : List DesubTree := d2493 :: d2491_l7
private theorem d2491_l6_ok : checkDesubChildren certSigmaS1Tbl h2490_st A0 0 F 6 d2491_l6 = true := checkDesubChildren_cons_of d2493_ok d2491_l7_ok
private def d2494 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2494_ok : checkDesubTree certSigmaS1Tbl h2490_st (A0.setP 0 5) d2494 = true := rfl
private def d2491_l5 : List DesubTree := d2494 :: d2491_l6
private theorem d2491_l5_ok : checkDesubChildren certSigmaS1Tbl h2490_st A0 0 F 5 d2491_l5 = true := checkDesubChildren_cons_of d2494_ok d2491_l6_ok
private def d2495 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d2495_ok : checkDesubTree certSigmaS1Tbl h2490_st (A0.setP 0 4) d2495 = true := rfl
private def d2491_l4 : List DesubTree := d2495 :: d2491_l5
private theorem d2491_l4_ok : checkDesubChildren certSigmaS1Tbl h2490_st A0 0 F 4 d2491_l4 = true := checkDesubChildren_cons_of d2495_ok d2491_l5_ok
private def d2496_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2496_tl_ok : checkDesubChildren certSigmaS1Tbl h2490_st (A0.setP 0 3) 1 T 5 d2496_tl = true := rfl
private def d2497 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2497_ok : checkDesubTree certSigmaS1Tbl h2490_st ((A0.setP 0 3).setS 1 4) d2497 = true := rfl
private def d2496_l4 : List DesubTree := d2497 :: d2496_tl
private theorem d2496_l4_ok : checkDesubChildren certSigmaS1Tbl h2490_st (A0.setP 0 3) 1 T 4 d2496_l4 = true := checkDesubChildren_cons_of d2497_ok d2496_tl_ok
private def d2498 : DesubTree := (DG 0 0)
private theorem d2498_ok : checkDesubTree certSigmaS1Tbl h2490_st ((A0.setP 0 3).setS 1 3) d2498 = true := rfl
private def d2496_l3 : List DesubTree := d2498 :: d2496_l4
private theorem d2496_l3_ok : checkDesubChildren certSigmaS1Tbl h2490_st (A0.setP 0 3) 1 T 3 d2496_l3 = true := checkDesubChildren_cons_of d2498_ok d2496_l4_ok
private def d2499 : DesubTree := (DG 0 0)
private theorem d2499_ok : checkDesubTree certSigmaS1Tbl h2490_st ((A0.setP 0 3).setS 1 2) d2499 = true := rfl
private def d2496_l2 : List DesubTree := d2499 :: d2496_l3
private theorem d2496_l2_ok : checkDesubChildren certSigmaS1Tbl h2490_st (A0.setP 0 3) 1 T 2 d2496_l2 = true := checkDesubChildren_cons_of d2499_ok d2496_l3_ok
private def d2500 : DesubTree := (DG 0 0)
private theorem d2500_ok : checkDesubTree certSigmaS1Tbl h2490_st ((A0.setP 0 3).setS 1 1) d2500 = true := rfl
private def d2496_l1 : List DesubTree := d2500 :: d2496_l2
private theorem d2496_l1_ok : checkDesubChildren certSigmaS1Tbl h2490_st (A0.setP 0 3) 1 T 1 d2496_l1 = true := checkDesubChildren_cons_of d2500_ok d2496_l2_ok
private def d2501 : DesubTree := (DG 0 0)
private theorem d2501_ok : checkDesubTree certSigmaS1Tbl h2490_st ((A0.setP 0 3).setS 1 0) d2501 = true := rfl
private def d2496_l0 : List DesubTree := d2501 :: d2496_l1
private theorem d2496_l0_ok : checkDesubChildren certSigmaS1Tbl h2490_st (A0.setP 0 3) 1 T 0 d2496_l0 = true := checkDesubChildren_cons_of d2501_ok d2496_l1_ok
private def d2496 : DesubTree := BS 1 d2496_l0
private theorem d2496_ok : checkDesubTree certSigmaS1Tbl h2490_st (A0.setP 0 3) d2496 = true := checkDesubTree_branchS_of rfl d2496_l0_ok
private def d2491_l3 : List DesubTree := d2496 :: d2491_l4
private theorem d2491_l3_ok : checkDesubChildren certSigmaS1Tbl h2490_st A0 0 F 3 d2491_l3 = true := checkDesubChildren_cons_of d2496_ok d2491_l4_ok
private def d2502_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d2502_tl_ok : checkDesubChildren certSigmaS1Tbl h2490_st (A0.setP 0 2) 1 T 6 d2502_tl = true := rfl
private def d2503 : DesubTree := (DG 0 0)
private theorem d2503_ok : checkDesubTree certSigmaS1Tbl h2490_st ((A0.setP 0 2).setS 1 5) d2503 = true := rfl
private def d2502_l5 : List DesubTree := d2503 :: d2502_tl
private theorem d2502_l5_ok : checkDesubChildren certSigmaS1Tbl h2490_st (A0.setP 0 2) 1 T 5 d2502_l5 = true := checkDesubChildren_cons_of d2503_ok d2502_tl_ok
private def d2504 : DesubTree := (DG 0 0)
private theorem d2504_ok : checkDesubTree certSigmaS1Tbl h2490_st ((A0.setP 0 2).setS 1 4) d2504 = true := rfl
private def d2502_l4 : List DesubTree := d2504 :: d2502_l5
private theorem d2502_l4_ok : checkDesubChildren certSigmaS1Tbl h2490_st (A0.setP 0 2) 1 T 4 d2502_l4 = true := checkDesubChildren_cons_of d2504_ok d2502_l5_ok
private def d2505 : DesubTree := (DG 0 0)
private theorem d2505_ok : checkDesubTree certSigmaS1Tbl h2490_st ((A0.setP 0 2).setS 1 3) d2505 = true := rfl
private def d2502_l3 : List DesubTree := d2505 :: d2502_l4
private theorem d2502_l3_ok : checkDesubChildren certSigmaS1Tbl h2490_st (A0.setP 0 2) 1 T 3 d2502_l3 = true := checkDesubChildren_cons_of d2505_ok d2502_l4_ok
private def d2506 : DesubTree := (DG 0 0)
private theorem d2506_ok : checkDesubTree certSigmaS1Tbl h2490_st ((A0.setP 0 2).setS 1 2) d2506 = true := rfl
private def d2502_l2 : List DesubTree := d2506 :: d2502_l3
private theorem d2502_l2_ok : checkDesubChildren certSigmaS1Tbl h2490_st (A0.setP 0 2) 1 T 2 d2502_l2 = true := checkDesubChildren_cons_of d2506_ok d2502_l3_ok
private def d2507 : DesubTree := (DG 0 0)
private theorem d2507_ok : checkDesubTree certSigmaS1Tbl h2490_st ((A0.setP 0 2).setS 1 1) d2507 = true := rfl
private def d2502_l1 : List DesubTree := d2507 :: d2502_l2
private theorem d2502_l1_ok : checkDesubChildren certSigmaS1Tbl h2490_st (A0.setP 0 2) 1 T 1 d2502_l1 = true := checkDesubChildren_cons_of d2507_ok d2502_l2_ok
private def d2508 : DesubTree := (DG 0 0)
private theorem d2508_ok : checkDesubTree certSigmaS1Tbl h2490_st ((A0.setP 0 2).setS 1 0) d2508 = true := rfl
private def d2502_l0 : List DesubTree := d2508 :: d2502_l1
private theorem d2502_l0_ok : checkDesubChildren certSigmaS1Tbl h2490_st (A0.setP 0 2) 1 T 0 d2502_l0 = true := checkDesubChildren_cons_of d2508_ok d2502_l1_ok
private def d2502 : DesubTree := BS 1 d2502_l0
private theorem d2502_ok : checkDesubTree certSigmaS1Tbl h2490_st (A0.setP 0 2) d2502 = true := checkDesubTree_branchS_of rfl d2502_l0_ok
private def d2491_l2 : List DesubTree := d2502 :: d2491_l3
private theorem d2491_l2_ok : checkDesubChildren certSigmaS1Tbl h2490_st A0 0 F 2 d2491_l2 = true := checkDesubChildren_cons_of d2502_ok d2491_l3_ok
private def d2509_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2509_tl_ok : checkDesubChildren certSigmaS1Tbl h2490_st (A0.setP 0 1) 1 T 4 d2509_tl = true := rfl
private def d2510 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2510_ok : checkDesubTree certSigmaS1Tbl h2490_st ((A0.setP 0 1).setS 1 3) d2510 = true := rfl
private def d2509_l3 : List DesubTree := d2510 :: d2509_tl
private theorem d2509_l3_ok : checkDesubChildren certSigmaS1Tbl h2490_st (A0.setP 0 1) 1 T 3 d2509_l3 = true := checkDesubChildren_cons_of d2510_ok d2509_tl_ok
private def d2511 : DesubTree := (DG 0 0)
private theorem d2511_ok : checkDesubTree certSigmaS1Tbl h2490_st ((A0.setP 0 1).setS 1 2) d2511 = true := rfl
private def d2509_l2 : List DesubTree := d2511 :: d2509_l3
private theorem d2509_l2_ok : checkDesubChildren certSigmaS1Tbl h2490_st (A0.setP 0 1) 1 T 2 d2509_l2 = true := checkDesubChildren_cons_of d2511_ok d2509_l3_ok
private def d2512 : DesubTree := (DG 0 0)
private theorem d2512_ok : checkDesubTree certSigmaS1Tbl h2490_st ((A0.setP 0 1).setS 1 1) d2512 = true := rfl
private def d2509_l1 : List DesubTree := d2512 :: d2509_l2
private theorem d2509_l1_ok : checkDesubChildren certSigmaS1Tbl h2490_st (A0.setP 0 1) 1 T 1 d2509_l1 = true := checkDesubChildren_cons_of d2512_ok d2509_l2_ok
private def d2513 : DesubTree := (DG 0 0)
private theorem d2513_ok : checkDesubTree certSigmaS1Tbl h2490_st ((A0.setP 0 1).setS 1 0) d2513 = true := rfl
private def d2509_l0 : List DesubTree := d2513 :: d2509_l1
private theorem d2509_l0_ok : checkDesubChildren certSigmaS1Tbl h2490_st (A0.setP 0 1) 1 T 0 d2509_l0 = true := checkDesubChildren_cons_of d2513_ok d2509_l1_ok
private def d2509 : DesubTree := BS 1 d2509_l0
private theorem d2509_ok : checkDesubTree certSigmaS1Tbl h2490_st (A0.setP 0 1) d2509 = true := checkDesubTree_branchS_of rfl d2509_l0_ok
private def d2491_l1 : List DesubTree := d2509 :: d2491_l2
private theorem d2491_l1_ok : checkDesubChildren certSigmaS1Tbl h2490_st A0 0 F 1 d2491_l1 = true := checkDesubChildren_cons_of d2509_ok d2491_l2_ok
private def d2514 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2514_ok : checkDesubTree certSigmaS1Tbl h2490_st (A0.setP 0 0) d2514 = true := rfl
private def d2491_l0 : List DesubTree := d2514 :: d2491_l1
private theorem d2491_l0_ok : checkDesubChildren certSigmaS1Tbl h2490_st A0 0 F 0 d2491_l0 = true := checkDesubChildren_cons_of d2514_ok d2491_l1_ok
private def d2491 : DesubTree := BP 0 d2491_l0
private theorem d2491_ok : checkDesubTree certSigmaS1Tbl h2490_st A0 d2491 = true := checkDesubTree_branchP_of rfl d2491_l0_ok
private def h2490 : HereWit := HD d2491
private theorem h2490_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,F,F,T,F,F,T,F,T,T,F] h2490 = true := checkHereWit_deadDesub_of (st' := h2490_st) rfl d2491_ok
private def h2516_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,F,T,F,T,T,F,F]] [] [])] 7)
private def d2517_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d2517_tl_ok : checkDesubChildren certSigmaS1Tbl h2516_st A0 0 F 8 d2517_tl = true := rfl
private def d2518 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2518_ok : checkDesubTree certSigmaS1Tbl h2516_st (A0.setP 0 7) d2518 = true := rfl
private def d2517_l7 : List DesubTree := d2518 :: d2517_tl
private theorem d2517_l7_ok : checkDesubChildren certSigmaS1Tbl h2516_st A0 0 F 7 d2517_l7 = true := checkDesubChildren_cons_of d2518_ok d2517_tl_ok
private def d2519 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2519_ok : checkDesubTree certSigmaS1Tbl h2516_st (A0.setP 0 6) d2519 = true := rfl
private def d2517_l6 : List DesubTree := d2519 :: d2517_l7
private theorem d2517_l6_ok : checkDesubChildren certSigmaS1Tbl h2516_st A0 0 F 6 d2517_l6 = true := checkDesubChildren_cons_of d2519_ok d2517_l7_ok
private def d2520 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2520_ok : checkDesubTree certSigmaS1Tbl h2516_st (A0.setP 0 5) d2520 = true := rfl
private def d2517_l5 : List DesubTree := d2520 :: d2517_l6
private theorem d2517_l5_ok : checkDesubChildren certSigmaS1Tbl h2516_st A0 0 F 5 d2517_l5 = true := checkDesubChildren_cons_of d2520_ok d2517_l6_ok
private def d2521 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d2521_ok : checkDesubTree certSigmaS1Tbl h2516_st (A0.setP 0 4) d2521 = true := rfl
private def d2517_l4 : List DesubTree := d2521 :: d2517_l5
private theorem d2517_l4_ok : checkDesubChildren certSigmaS1Tbl h2516_st A0 0 F 4 d2517_l4 = true := checkDesubChildren_cons_of d2521_ok d2517_l5_ok
private def d2522_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2522_tl_ok : checkDesubChildren certSigmaS1Tbl h2516_st (A0.setP 0 3) 1 T 5 d2522_tl = true := rfl
private def d2523 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2523_ok : checkDesubTree certSigmaS1Tbl h2516_st ((A0.setP 0 3).setS 1 4) d2523 = true := rfl
private def d2522_l4 : List DesubTree := d2523 :: d2522_tl
private theorem d2522_l4_ok : checkDesubChildren certSigmaS1Tbl h2516_st (A0.setP 0 3) 1 T 4 d2522_l4 = true := checkDesubChildren_cons_of d2523_ok d2522_tl_ok
private def d2524 : DesubTree := (DG 0 0)
private theorem d2524_ok : checkDesubTree certSigmaS1Tbl h2516_st ((A0.setP 0 3).setS 1 3) d2524 = true := rfl
private def d2522_l3 : List DesubTree := d2524 :: d2522_l4
private theorem d2522_l3_ok : checkDesubChildren certSigmaS1Tbl h2516_st (A0.setP 0 3) 1 T 3 d2522_l3 = true := checkDesubChildren_cons_of d2524_ok d2522_l4_ok
private def d2525 : DesubTree := (DG 0 0)
private theorem d2525_ok : checkDesubTree certSigmaS1Tbl h2516_st ((A0.setP 0 3).setS 1 2) d2525 = true := rfl
private def d2522_l2 : List DesubTree := d2525 :: d2522_l3
private theorem d2522_l2_ok : checkDesubChildren certSigmaS1Tbl h2516_st (A0.setP 0 3) 1 T 2 d2522_l2 = true := checkDesubChildren_cons_of d2525_ok d2522_l3_ok
private def d2526 : DesubTree := (DG 0 0)
private theorem d2526_ok : checkDesubTree certSigmaS1Tbl h2516_st ((A0.setP 0 3).setS 1 1) d2526 = true := rfl
private def d2522_l1 : List DesubTree := d2526 :: d2522_l2
private theorem d2522_l1_ok : checkDesubChildren certSigmaS1Tbl h2516_st (A0.setP 0 3) 1 T 1 d2522_l1 = true := checkDesubChildren_cons_of d2526_ok d2522_l2_ok
private def d2527 : DesubTree := (DG 0 0)
private theorem d2527_ok : checkDesubTree certSigmaS1Tbl h2516_st ((A0.setP 0 3).setS 1 0) d2527 = true := rfl
private def d2522_l0 : List DesubTree := d2527 :: d2522_l1
private theorem d2522_l0_ok : checkDesubChildren certSigmaS1Tbl h2516_st (A0.setP 0 3) 1 T 0 d2522_l0 = true := checkDesubChildren_cons_of d2527_ok d2522_l1_ok
private def d2522 : DesubTree := BS 1 d2522_l0
private theorem d2522_ok : checkDesubTree certSigmaS1Tbl h2516_st (A0.setP 0 3) d2522 = true := checkDesubTree_branchS_of rfl d2522_l0_ok
private def d2517_l3 : List DesubTree := d2522 :: d2517_l4
private theorem d2517_l3_ok : checkDesubChildren certSigmaS1Tbl h2516_st A0 0 F 3 d2517_l3 = true := checkDesubChildren_cons_of d2522_ok d2517_l4_ok
private def d2528_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d2528_tl_ok : checkDesubChildren certSigmaS1Tbl h2516_st (A0.setP 0 2) 1 T 6 d2528_tl = true := rfl
private def d2529 : DesubTree := (DG 0 0)
private theorem d2529_ok : checkDesubTree certSigmaS1Tbl h2516_st ((A0.setP 0 2).setS 1 5) d2529 = true := rfl
private def d2528_l5 : List DesubTree := d2529 :: d2528_tl
private theorem d2528_l5_ok : checkDesubChildren certSigmaS1Tbl h2516_st (A0.setP 0 2) 1 T 5 d2528_l5 = true := checkDesubChildren_cons_of d2529_ok d2528_tl_ok
private def d2530 : DesubTree := (DG 0 0)
private theorem d2530_ok : checkDesubTree certSigmaS1Tbl h2516_st ((A0.setP 0 2).setS 1 4) d2530 = true := rfl
private def d2528_l4 : List DesubTree := d2530 :: d2528_l5
private theorem d2528_l4_ok : checkDesubChildren certSigmaS1Tbl h2516_st (A0.setP 0 2) 1 T 4 d2528_l4 = true := checkDesubChildren_cons_of d2530_ok d2528_l5_ok
private def d2531 : DesubTree := (DG 0 0)
private theorem d2531_ok : checkDesubTree certSigmaS1Tbl h2516_st ((A0.setP 0 2).setS 1 3) d2531 = true := rfl
private def d2528_l3 : List DesubTree := d2531 :: d2528_l4
private theorem d2528_l3_ok : checkDesubChildren certSigmaS1Tbl h2516_st (A0.setP 0 2) 1 T 3 d2528_l3 = true := checkDesubChildren_cons_of d2531_ok d2528_l4_ok
private def d2532 : DesubTree := (DG 0 0)
private theorem d2532_ok : checkDesubTree certSigmaS1Tbl h2516_st ((A0.setP 0 2).setS 1 2) d2532 = true := rfl
private def d2528_l2 : List DesubTree := d2532 :: d2528_l3
private theorem d2528_l2_ok : checkDesubChildren certSigmaS1Tbl h2516_st (A0.setP 0 2) 1 T 2 d2528_l2 = true := checkDesubChildren_cons_of d2532_ok d2528_l3_ok
private def d2533 : DesubTree := (DG 0 0)
private theorem d2533_ok : checkDesubTree certSigmaS1Tbl h2516_st ((A0.setP 0 2).setS 1 1) d2533 = true := rfl
private def d2528_l1 : List DesubTree := d2533 :: d2528_l2
private theorem d2528_l1_ok : checkDesubChildren certSigmaS1Tbl h2516_st (A0.setP 0 2) 1 T 1 d2528_l1 = true := checkDesubChildren_cons_of d2533_ok d2528_l2_ok
private def d2534 : DesubTree := (DG 0 0)
private theorem d2534_ok : checkDesubTree certSigmaS1Tbl h2516_st ((A0.setP 0 2).setS 1 0) d2534 = true := rfl
private def d2528_l0 : List DesubTree := d2534 :: d2528_l1
private theorem d2528_l0_ok : checkDesubChildren certSigmaS1Tbl h2516_st (A0.setP 0 2) 1 T 0 d2528_l0 = true := checkDesubChildren_cons_of d2534_ok d2528_l1_ok
private def d2528 : DesubTree := BS 1 d2528_l0
private theorem d2528_ok : checkDesubTree certSigmaS1Tbl h2516_st (A0.setP 0 2) d2528 = true := checkDesubTree_branchS_of rfl d2528_l0_ok
private def d2517_l2 : List DesubTree := d2528 :: d2517_l3
private theorem d2517_l2_ok : checkDesubChildren certSigmaS1Tbl h2516_st A0 0 F 2 d2517_l2 = true := checkDesubChildren_cons_of d2528_ok d2517_l3_ok
private def d2535_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2535_tl_ok : checkDesubChildren certSigmaS1Tbl h2516_st (A0.setP 0 1) 1 T 4 d2535_tl = true := rfl
private def d2536 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2536_ok : checkDesubTree certSigmaS1Tbl h2516_st ((A0.setP 0 1).setS 1 3) d2536 = true := rfl
private def d2535_l3 : List DesubTree := d2536 :: d2535_tl
private theorem d2535_l3_ok : checkDesubChildren certSigmaS1Tbl h2516_st (A0.setP 0 1) 1 T 3 d2535_l3 = true := checkDesubChildren_cons_of d2536_ok d2535_tl_ok
private def d2537 : DesubTree := (DG 0 0)
private theorem d2537_ok : checkDesubTree certSigmaS1Tbl h2516_st ((A0.setP 0 1).setS 1 2) d2537 = true := rfl
private def d2535_l2 : List DesubTree := d2537 :: d2535_l3
private theorem d2535_l2_ok : checkDesubChildren certSigmaS1Tbl h2516_st (A0.setP 0 1) 1 T 2 d2535_l2 = true := checkDesubChildren_cons_of d2537_ok d2535_l3_ok
private def d2538 : DesubTree := (DG 0 0)
private theorem d2538_ok : checkDesubTree certSigmaS1Tbl h2516_st ((A0.setP 0 1).setS 1 1) d2538 = true := rfl
private def d2535_l1 : List DesubTree := d2538 :: d2535_l2
private theorem d2535_l1_ok : checkDesubChildren certSigmaS1Tbl h2516_st (A0.setP 0 1) 1 T 1 d2535_l1 = true := checkDesubChildren_cons_of d2538_ok d2535_l2_ok
private def d2539 : DesubTree := (DG 0 0)
private theorem d2539_ok : checkDesubTree certSigmaS1Tbl h2516_st ((A0.setP 0 1).setS 1 0) d2539 = true := rfl
private def d2535_l0 : List DesubTree := d2539 :: d2535_l1
private theorem d2535_l0_ok : checkDesubChildren certSigmaS1Tbl h2516_st (A0.setP 0 1) 1 T 0 d2535_l0 = true := checkDesubChildren_cons_of d2539_ok d2535_l1_ok
private def d2535 : DesubTree := BS 1 d2535_l0
private theorem d2535_ok : checkDesubTree certSigmaS1Tbl h2516_st (A0.setP 0 1) d2535 = true := checkDesubTree_branchS_of rfl d2535_l0_ok
private def d2517_l1 : List DesubTree := d2535 :: d2517_l2
private theorem d2517_l1_ok : checkDesubChildren certSigmaS1Tbl h2516_st A0 0 F 1 d2517_l1 = true := checkDesubChildren_cons_of d2535_ok d2517_l2_ok
private def d2540 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2540_ok : checkDesubTree certSigmaS1Tbl h2516_st (A0.setP 0 0) d2540 = true := rfl
private def d2517_l0 : List DesubTree := d2540 :: d2517_l1
private theorem d2517_l0_ok : checkDesubChildren certSigmaS1Tbl h2516_st A0 0 F 0 d2517_l0 = true := checkDesubChildren_cons_of d2540_ok d2517_l1_ok
private def d2517 : DesubTree := BP 0 d2517_l0
private theorem d2517_ok : checkDesubTree certSigmaS1Tbl h2516_st A0 d2517 = true := checkDesubTree_branchP_of rfl d2517_l0_ok
private def h2516 : HereWit := HD d2517
private theorem h2516_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,F,F,T,F,F,T,F,T,T,F,F] h2516 = true := checkHereWit_deadDesub_of (st' := h2516_st) rfl d2517_ok
private def t2515 : ShortTree := SL h2516
private theorem t2515_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,F,F,T,F,T,T,F,F] t2515 = true := checkShortTree_leaf_of rfl h2516_ok
private def t2541 : ShortTree := PF
private theorem t2541_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,F,F,T,F,T,T,F,T] t2541 = true := rfl
private def t2489 : ShortTree := SN (some h2490) t2515 t2541
private theorem t2489_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,F,F,T,F,T,T,F] t2489 = true := checkShortTree_node_of h2490_ok t2515_ok t2541_ok
private def t2542 : ShortTree := PF
private theorem t2542_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,F,F,T,F,T,T,T] t2542 = true := rfl
private def t2463 : ShortTree := SN (some h2464) t2489 t2542
private theorem t2463_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,F,F,T,F,T,T] t2463 = true := checkShortTree_node_of h2464_ok t2489_ok t2542_ok
private def t2436 : ShortTree := SN (some h2437) t2462 t2463
private theorem t2436_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,F,F,T,F,T] t2436 = true := checkShortTree_node_of h2437_ok t2462_ok t2463_ok
private def t2409 : ShortTree := SN (some h2410) t2435 t2436
private theorem t2409_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,F,F,T,F] t2409 = true := checkShortTree_node_of h2410_ok t2435_ok t2436_ok
private def h2544_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,F,F,T,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,F,T,T]] [] [])] 7)
private def d2545_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d2545_tl_ok : checkDesubChildren certSigmaS1Tbl h2544_st A0 0 F 8 d2545_tl = true := rfl
private def d2546 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2546_ok : checkDesubTree certSigmaS1Tbl h2544_st (A0.setP 0 7) d2546 = true := rfl
private def d2545_l7 : List DesubTree := d2546 :: d2545_tl
private theorem d2545_l7_ok : checkDesubChildren certSigmaS1Tbl h2544_st A0 0 F 7 d2545_l7 = true := checkDesubChildren_cons_of d2546_ok d2545_tl_ok
private def d2547 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2547_ok : checkDesubTree certSigmaS1Tbl h2544_st (A0.setP 0 6) d2547 = true := rfl
private def d2545_l6 : List DesubTree := d2547 :: d2545_l7
private theorem d2545_l6_ok : checkDesubChildren certSigmaS1Tbl h2544_st A0 0 F 6 d2545_l6 = true := checkDesubChildren_cons_of d2547_ok d2545_l7_ok
private def d2548 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2548_ok : checkDesubTree certSigmaS1Tbl h2544_st (A0.setP 0 5) d2548 = true := rfl
private def d2545_l5 : List DesubTree := d2548 :: d2545_l6
private theorem d2545_l5_ok : checkDesubChildren certSigmaS1Tbl h2544_st A0 0 F 5 d2545_l5 = true := checkDesubChildren_cons_of d2548_ok d2545_l6_ok
private def d2549 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d2549_ok : checkDesubTree certSigmaS1Tbl h2544_st (A0.setP 0 4) d2549 = true := rfl
private def d2545_l4 : List DesubTree := d2549 :: d2545_l5
private theorem d2545_l4_ok : checkDesubChildren certSigmaS1Tbl h2544_st A0 0 F 4 d2545_l4 = true := checkDesubChildren_cons_of d2549_ok d2545_l5_ok
private def d2550_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2550_tl_ok : checkDesubChildren certSigmaS1Tbl h2544_st (A0.setP 0 3) 1 T 5 d2550_tl = true := rfl
private def d2551 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2551_ok : checkDesubTree certSigmaS1Tbl h2544_st ((A0.setP 0 3).setS 1 4) d2551 = true := rfl
private def d2550_l4 : List DesubTree := d2551 :: d2550_tl
private theorem d2550_l4_ok : checkDesubChildren certSigmaS1Tbl h2544_st (A0.setP 0 3) 1 T 4 d2550_l4 = true := checkDesubChildren_cons_of d2551_ok d2550_tl_ok
private def d2552 : DesubTree := (DG 0 0)
private theorem d2552_ok : checkDesubTree certSigmaS1Tbl h2544_st ((A0.setP 0 3).setS 1 3) d2552 = true := rfl
private def d2550_l3 : List DesubTree := d2552 :: d2550_l4
private theorem d2550_l3_ok : checkDesubChildren certSigmaS1Tbl h2544_st (A0.setP 0 3) 1 T 3 d2550_l3 = true := checkDesubChildren_cons_of d2552_ok d2550_l4_ok
private def d2553 : DesubTree := (DG 0 0)
private theorem d2553_ok : checkDesubTree certSigmaS1Tbl h2544_st ((A0.setP 0 3).setS 1 2) d2553 = true := rfl
private def d2550_l2 : List DesubTree := d2553 :: d2550_l3
private theorem d2550_l2_ok : checkDesubChildren certSigmaS1Tbl h2544_st (A0.setP 0 3) 1 T 2 d2550_l2 = true := checkDesubChildren_cons_of d2553_ok d2550_l3_ok
private def d2554 : DesubTree := (DG 0 0)
private theorem d2554_ok : checkDesubTree certSigmaS1Tbl h2544_st ((A0.setP 0 3).setS 1 1) d2554 = true := rfl
private def d2550_l1 : List DesubTree := d2554 :: d2550_l2
private theorem d2550_l1_ok : checkDesubChildren certSigmaS1Tbl h2544_st (A0.setP 0 3) 1 T 1 d2550_l1 = true := checkDesubChildren_cons_of d2554_ok d2550_l2_ok
private def d2555 : DesubTree := (DG 0 0)
private theorem d2555_ok : checkDesubTree certSigmaS1Tbl h2544_st ((A0.setP 0 3).setS 1 0) d2555 = true := rfl
private def d2550_l0 : List DesubTree := d2555 :: d2550_l1
private theorem d2550_l0_ok : checkDesubChildren certSigmaS1Tbl h2544_st (A0.setP 0 3) 1 T 0 d2550_l0 = true := checkDesubChildren_cons_of d2555_ok d2550_l1_ok
private def d2550 : DesubTree := BS 1 d2550_l0
private theorem d2550_ok : checkDesubTree certSigmaS1Tbl h2544_st (A0.setP 0 3) d2550 = true := checkDesubTree_branchS_of rfl d2550_l0_ok
private def d2545_l3 : List DesubTree := d2550 :: d2545_l4
private theorem d2545_l3_ok : checkDesubChildren certSigmaS1Tbl h2544_st A0 0 F 3 d2545_l3 = true := checkDesubChildren_cons_of d2550_ok d2545_l4_ok
private def d2556_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d2556_tl_ok : checkDesubChildren certSigmaS1Tbl h2544_st (A0.setP 0 2) 1 T 6 d2556_tl = true := rfl
private def d2557 : DesubTree := (DG 0 0)
private theorem d2557_ok : checkDesubTree certSigmaS1Tbl h2544_st ((A0.setP 0 2).setS 1 5) d2557 = true := rfl
private def d2556_l5 : List DesubTree := d2557 :: d2556_tl
private theorem d2556_l5_ok : checkDesubChildren certSigmaS1Tbl h2544_st (A0.setP 0 2) 1 T 5 d2556_l5 = true := checkDesubChildren_cons_of d2557_ok d2556_tl_ok
private def d2558 : DesubTree := (DG 0 0)
private theorem d2558_ok : checkDesubTree certSigmaS1Tbl h2544_st ((A0.setP 0 2).setS 1 4) d2558 = true := rfl
private def d2556_l4 : List DesubTree := d2558 :: d2556_l5
private theorem d2556_l4_ok : checkDesubChildren certSigmaS1Tbl h2544_st (A0.setP 0 2) 1 T 4 d2556_l4 = true := checkDesubChildren_cons_of d2558_ok d2556_l5_ok
private def d2559 : DesubTree := (DG 0 0)
private theorem d2559_ok : checkDesubTree certSigmaS1Tbl h2544_st ((A0.setP 0 2).setS 1 3) d2559 = true := rfl
private def d2556_l3 : List DesubTree := d2559 :: d2556_l4
private theorem d2556_l3_ok : checkDesubChildren certSigmaS1Tbl h2544_st (A0.setP 0 2) 1 T 3 d2556_l3 = true := checkDesubChildren_cons_of d2559_ok d2556_l4_ok
private def d2560 : DesubTree := (DG 0 0)
private theorem d2560_ok : checkDesubTree certSigmaS1Tbl h2544_st ((A0.setP 0 2).setS 1 2) d2560 = true := rfl
private def d2556_l2 : List DesubTree := d2560 :: d2556_l3
private theorem d2556_l2_ok : checkDesubChildren certSigmaS1Tbl h2544_st (A0.setP 0 2) 1 T 2 d2556_l2 = true := checkDesubChildren_cons_of d2560_ok d2556_l3_ok
private def d2561 : DesubTree := (DG 0 0)
private theorem d2561_ok : checkDesubTree certSigmaS1Tbl h2544_st ((A0.setP 0 2).setS 1 1) d2561 = true := rfl
private def d2556_l1 : List DesubTree := d2561 :: d2556_l2
private theorem d2556_l1_ok : checkDesubChildren certSigmaS1Tbl h2544_st (A0.setP 0 2) 1 T 1 d2556_l1 = true := checkDesubChildren_cons_of d2561_ok d2556_l2_ok
private def d2562 : DesubTree := (DG 0 0)
private theorem d2562_ok : checkDesubTree certSigmaS1Tbl h2544_st ((A0.setP 0 2).setS 1 0) d2562 = true := rfl
private def d2556_l0 : List DesubTree := d2562 :: d2556_l1
private theorem d2556_l0_ok : checkDesubChildren certSigmaS1Tbl h2544_st (A0.setP 0 2) 1 T 0 d2556_l0 = true := checkDesubChildren_cons_of d2562_ok d2556_l1_ok
private def d2556 : DesubTree := BS 1 d2556_l0
private theorem d2556_ok : checkDesubTree certSigmaS1Tbl h2544_st (A0.setP 0 2) d2556 = true := checkDesubTree_branchS_of rfl d2556_l0_ok
private def d2545_l2 : List DesubTree := d2556 :: d2545_l3
private theorem d2545_l2_ok : checkDesubChildren certSigmaS1Tbl h2544_st A0 0 F 2 d2545_l2 = true := checkDesubChildren_cons_of d2556_ok d2545_l3_ok
private def d2563_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2563_tl_ok : checkDesubChildren certSigmaS1Tbl h2544_st (A0.setP 0 1) 1 T 4 d2563_tl = true := rfl
private def d2564 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2564_ok : checkDesubTree certSigmaS1Tbl h2544_st ((A0.setP 0 1).setS 1 3) d2564 = true := rfl
private def d2563_l3 : List DesubTree := d2564 :: d2563_tl
private theorem d2563_l3_ok : checkDesubChildren certSigmaS1Tbl h2544_st (A0.setP 0 1) 1 T 3 d2563_l3 = true := checkDesubChildren_cons_of d2564_ok d2563_tl_ok
private def d2565 : DesubTree := (DG 0 0)
private theorem d2565_ok : checkDesubTree certSigmaS1Tbl h2544_st ((A0.setP 0 1).setS 1 2) d2565 = true := rfl
private def d2563_l2 : List DesubTree := d2565 :: d2563_l3
private theorem d2563_l2_ok : checkDesubChildren certSigmaS1Tbl h2544_st (A0.setP 0 1) 1 T 2 d2563_l2 = true := checkDesubChildren_cons_of d2565_ok d2563_l3_ok
private def d2566 : DesubTree := (DG 0 0)
private theorem d2566_ok : checkDesubTree certSigmaS1Tbl h2544_st ((A0.setP 0 1).setS 1 1) d2566 = true := rfl
private def d2563_l1 : List DesubTree := d2566 :: d2563_l2
private theorem d2563_l1_ok : checkDesubChildren certSigmaS1Tbl h2544_st (A0.setP 0 1) 1 T 1 d2563_l1 = true := checkDesubChildren_cons_of d2566_ok d2563_l2_ok
private def d2567 : DesubTree := (DG 0 0)
private theorem d2567_ok : checkDesubTree certSigmaS1Tbl h2544_st ((A0.setP 0 1).setS 1 0) d2567 = true := rfl
private def d2563_l0 : List DesubTree := d2567 :: d2563_l1
private theorem d2563_l0_ok : checkDesubChildren certSigmaS1Tbl h2544_st (A0.setP 0 1) 1 T 0 d2563_l0 = true := checkDesubChildren_cons_of d2567_ok d2563_l1_ok
private def d2563 : DesubTree := BS 1 d2563_l0
private theorem d2563_ok : checkDesubTree certSigmaS1Tbl h2544_st (A0.setP 0 1) d2563 = true := checkDesubTree_branchS_of rfl d2563_l0_ok
private def d2545_l1 : List DesubTree := d2563 :: d2545_l2
private theorem d2545_l1_ok : checkDesubChildren certSigmaS1Tbl h2544_st A0 0 F 1 d2545_l1 = true := checkDesubChildren_cons_of d2563_ok d2545_l2_ok
private def d2568 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2568_ok : checkDesubTree certSigmaS1Tbl h2544_st (A0.setP 0 0) d2568 = true := rfl
private def d2545_l0 : List DesubTree := d2568 :: d2545_l1
private theorem d2545_l0_ok : checkDesubChildren certSigmaS1Tbl h2544_st A0 0 F 0 d2545_l0 = true := checkDesubChildren_cons_of d2568_ok d2545_l1_ok
private def d2545 : DesubTree := BP 0 d2545_l0
private theorem d2545_ok : checkDesubTree certSigmaS1Tbl h2544_st A0 d2545 = true := checkDesubTree_branchP_of rfl d2545_l0_ok
private def h2544 : HereWit := HD d2545
private theorem h2544_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,F,F,T,F,F,T,T] h2544 = true := checkHereWit_deadDesub_of (st' := h2544_st) rfl d2545_ok
private def h2570_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,F,F,T,T,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,F,T,T,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,F,T,T,F]] [] [])] 7)
private def d2571_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d2571_tl_ok : checkDesubChildren certSigmaS1Tbl h2570_st A0 0 F 8 d2571_tl = true := rfl
private def d2572 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2572_ok : checkDesubTree certSigmaS1Tbl h2570_st (A0.setP 0 7) d2572 = true := rfl
private def d2571_l7 : List DesubTree := d2572 :: d2571_tl
private theorem d2571_l7_ok : checkDesubChildren certSigmaS1Tbl h2570_st A0 0 F 7 d2571_l7 = true := checkDesubChildren_cons_of d2572_ok d2571_tl_ok
private def d2573 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2573_ok : checkDesubTree certSigmaS1Tbl h2570_st (A0.setP 0 6) d2573 = true := rfl
private def d2571_l6 : List DesubTree := d2573 :: d2571_l7
private theorem d2571_l6_ok : checkDesubChildren certSigmaS1Tbl h2570_st A0 0 F 6 d2571_l6 = true := checkDesubChildren_cons_of d2573_ok d2571_l7_ok
private def d2574 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2574_ok : checkDesubTree certSigmaS1Tbl h2570_st (A0.setP 0 5) d2574 = true := rfl
private def d2571_l5 : List DesubTree := d2574 :: d2571_l6
private theorem d2571_l5_ok : checkDesubChildren certSigmaS1Tbl h2570_st A0 0 F 5 d2571_l5 = true := checkDesubChildren_cons_of d2574_ok d2571_l6_ok
private def d2575 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d2575_ok : checkDesubTree certSigmaS1Tbl h2570_st (A0.setP 0 4) d2575 = true := rfl
private def d2571_l4 : List DesubTree := d2575 :: d2571_l5
private theorem d2571_l4_ok : checkDesubChildren certSigmaS1Tbl h2570_st A0 0 F 4 d2571_l4 = true := checkDesubChildren_cons_of d2575_ok d2571_l5_ok
private def d2576_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2576_tl_ok : checkDesubChildren certSigmaS1Tbl h2570_st (A0.setP 0 3) 1 T 5 d2576_tl = true := rfl
private def d2577 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2577_ok : checkDesubTree certSigmaS1Tbl h2570_st ((A0.setP 0 3).setS 1 4) d2577 = true := rfl
private def d2576_l4 : List DesubTree := d2577 :: d2576_tl
private theorem d2576_l4_ok : checkDesubChildren certSigmaS1Tbl h2570_st (A0.setP 0 3) 1 T 4 d2576_l4 = true := checkDesubChildren_cons_of d2577_ok d2576_tl_ok
private def d2578 : DesubTree := (DG 0 0)
private theorem d2578_ok : checkDesubTree certSigmaS1Tbl h2570_st ((A0.setP 0 3).setS 1 3) d2578 = true := rfl
private def d2576_l3 : List DesubTree := d2578 :: d2576_l4
private theorem d2576_l3_ok : checkDesubChildren certSigmaS1Tbl h2570_st (A0.setP 0 3) 1 T 3 d2576_l3 = true := checkDesubChildren_cons_of d2578_ok d2576_l4_ok
private def d2579 : DesubTree := (DG 0 0)
private theorem d2579_ok : checkDesubTree certSigmaS1Tbl h2570_st ((A0.setP 0 3).setS 1 2) d2579 = true := rfl
private def d2576_l2 : List DesubTree := d2579 :: d2576_l3
private theorem d2576_l2_ok : checkDesubChildren certSigmaS1Tbl h2570_st (A0.setP 0 3) 1 T 2 d2576_l2 = true := checkDesubChildren_cons_of d2579_ok d2576_l3_ok
private def d2580 : DesubTree := (DG 0 0)
private theorem d2580_ok : checkDesubTree certSigmaS1Tbl h2570_st ((A0.setP 0 3).setS 1 1) d2580 = true := rfl
private def d2576_l1 : List DesubTree := d2580 :: d2576_l2
private theorem d2576_l1_ok : checkDesubChildren certSigmaS1Tbl h2570_st (A0.setP 0 3) 1 T 1 d2576_l1 = true := checkDesubChildren_cons_of d2580_ok d2576_l2_ok
private def d2581 : DesubTree := (DG 0 0)
private theorem d2581_ok : checkDesubTree certSigmaS1Tbl h2570_st ((A0.setP 0 3).setS 1 0) d2581 = true := rfl
private def d2576_l0 : List DesubTree := d2581 :: d2576_l1
private theorem d2576_l0_ok : checkDesubChildren certSigmaS1Tbl h2570_st (A0.setP 0 3) 1 T 0 d2576_l0 = true := checkDesubChildren_cons_of d2581_ok d2576_l1_ok
private def d2576 : DesubTree := BS 1 d2576_l0
private theorem d2576_ok : checkDesubTree certSigmaS1Tbl h2570_st (A0.setP 0 3) d2576 = true := checkDesubTree_branchS_of rfl d2576_l0_ok
private def d2571_l3 : List DesubTree := d2576 :: d2571_l4
private theorem d2571_l3_ok : checkDesubChildren certSigmaS1Tbl h2570_st A0 0 F 3 d2571_l3 = true := checkDesubChildren_cons_of d2576_ok d2571_l4_ok
private def d2582_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d2582_tl_ok : checkDesubChildren certSigmaS1Tbl h2570_st (A0.setP 0 2) 1 T 6 d2582_tl = true := rfl
private def d2583 : DesubTree := (DG 0 0)
private theorem d2583_ok : checkDesubTree certSigmaS1Tbl h2570_st ((A0.setP 0 2).setS 1 5) d2583 = true := rfl
private def d2582_l5 : List DesubTree := d2583 :: d2582_tl
private theorem d2582_l5_ok : checkDesubChildren certSigmaS1Tbl h2570_st (A0.setP 0 2) 1 T 5 d2582_l5 = true := checkDesubChildren_cons_of d2583_ok d2582_tl_ok
private def d2584 : DesubTree := (DG 0 0)
private theorem d2584_ok : checkDesubTree certSigmaS1Tbl h2570_st ((A0.setP 0 2).setS 1 4) d2584 = true := rfl
private def d2582_l4 : List DesubTree := d2584 :: d2582_l5
private theorem d2582_l4_ok : checkDesubChildren certSigmaS1Tbl h2570_st (A0.setP 0 2) 1 T 4 d2582_l4 = true := checkDesubChildren_cons_of d2584_ok d2582_l5_ok
private def d2585 : DesubTree := (DG 0 0)
private theorem d2585_ok : checkDesubTree certSigmaS1Tbl h2570_st ((A0.setP 0 2).setS 1 3) d2585 = true := rfl
private def d2582_l3 : List DesubTree := d2585 :: d2582_l4
private theorem d2582_l3_ok : checkDesubChildren certSigmaS1Tbl h2570_st (A0.setP 0 2) 1 T 3 d2582_l3 = true := checkDesubChildren_cons_of d2585_ok d2582_l4_ok
private def d2586 : DesubTree := (DG 0 0)
private theorem d2586_ok : checkDesubTree certSigmaS1Tbl h2570_st ((A0.setP 0 2).setS 1 2) d2586 = true := rfl
private def d2582_l2 : List DesubTree := d2586 :: d2582_l3
private theorem d2582_l2_ok : checkDesubChildren certSigmaS1Tbl h2570_st (A0.setP 0 2) 1 T 2 d2582_l2 = true := checkDesubChildren_cons_of d2586_ok d2582_l3_ok
private def d2587 : DesubTree := (DG 0 0)
private theorem d2587_ok : checkDesubTree certSigmaS1Tbl h2570_st ((A0.setP 0 2).setS 1 1) d2587 = true := rfl
private def d2582_l1 : List DesubTree := d2587 :: d2582_l2
private theorem d2582_l1_ok : checkDesubChildren certSigmaS1Tbl h2570_st (A0.setP 0 2) 1 T 1 d2582_l1 = true := checkDesubChildren_cons_of d2587_ok d2582_l2_ok
private def d2588 : DesubTree := (DG 0 0)
private theorem d2588_ok : checkDesubTree certSigmaS1Tbl h2570_st ((A0.setP 0 2).setS 1 0) d2588 = true := rfl
private def d2582_l0 : List DesubTree := d2588 :: d2582_l1
private theorem d2582_l0_ok : checkDesubChildren certSigmaS1Tbl h2570_st (A0.setP 0 2) 1 T 0 d2582_l0 = true := checkDesubChildren_cons_of d2588_ok d2582_l1_ok
private def d2582 : DesubTree := BS 1 d2582_l0
private theorem d2582_ok : checkDesubTree certSigmaS1Tbl h2570_st (A0.setP 0 2) d2582 = true := checkDesubTree_branchS_of rfl d2582_l0_ok
private def d2571_l2 : List DesubTree := d2582 :: d2571_l3
private theorem d2571_l2_ok : checkDesubChildren certSigmaS1Tbl h2570_st A0 0 F 2 d2571_l2 = true := checkDesubChildren_cons_of d2582_ok d2571_l3_ok
private def d2589_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2589_tl_ok : checkDesubChildren certSigmaS1Tbl h2570_st (A0.setP 0 1) 1 T 4 d2589_tl = true := rfl
private def d2590 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2590_ok : checkDesubTree certSigmaS1Tbl h2570_st ((A0.setP 0 1).setS 1 3) d2590 = true := rfl
private def d2589_l3 : List DesubTree := d2590 :: d2589_tl
private theorem d2589_l3_ok : checkDesubChildren certSigmaS1Tbl h2570_st (A0.setP 0 1) 1 T 3 d2589_l3 = true := checkDesubChildren_cons_of d2590_ok d2589_tl_ok
private def d2591 : DesubTree := (DG 0 0)
private theorem d2591_ok : checkDesubTree certSigmaS1Tbl h2570_st ((A0.setP 0 1).setS 1 2) d2591 = true := rfl
private def d2589_l2 : List DesubTree := d2591 :: d2589_l3
private theorem d2589_l2_ok : checkDesubChildren certSigmaS1Tbl h2570_st (A0.setP 0 1) 1 T 2 d2589_l2 = true := checkDesubChildren_cons_of d2591_ok d2589_l3_ok
private def d2592 : DesubTree := (DG 0 0)
private theorem d2592_ok : checkDesubTree certSigmaS1Tbl h2570_st ((A0.setP 0 1).setS 1 1) d2592 = true := rfl
private def d2589_l1 : List DesubTree := d2592 :: d2589_l2
private theorem d2589_l1_ok : checkDesubChildren certSigmaS1Tbl h2570_st (A0.setP 0 1) 1 T 1 d2589_l1 = true := checkDesubChildren_cons_of d2592_ok d2589_l2_ok
private def d2593 : DesubTree := (DG 0 0)
private theorem d2593_ok : checkDesubTree certSigmaS1Tbl h2570_st ((A0.setP 0 1).setS 1 0) d2593 = true := rfl
private def d2589_l0 : List DesubTree := d2593 :: d2589_l1
private theorem d2589_l0_ok : checkDesubChildren certSigmaS1Tbl h2570_st (A0.setP 0 1) 1 T 0 d2589_l0 = true := checkDesubChildren_cons_of d2593_ok d2589_l1_ok
private def d2589 : DesubTree := BS 1 d2589_l0
private theorem d2589_ok : checkDesubTree certSigmaS1Tbl h2570_st (A0.setP 0 1) d2589 = true := checkDesubTree_branchS_of rfl d2589_l0_ok
private def d2571_l1 : List DesubTree := d2589 :: d2571_l2
private theorem d2571_l1_ok : checkDesubChildren certSigmaS1Tbl h2570_st A0 0 F 1 d2571_l1 = true := checkDesubChildren_cons_of d2589_ok d2571_l2_ok
private def d2594 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2594_ok : checkDesubTree certSigmaS1Tbl h2570_st (A0.setP 0 0) d2594 = true := rfl
private def d2571_l0 : List DesubTree := d2594 :: d2571_l1
private theorem d2571_l0_ok : checkDesubChildren certSigmaS1Tbl h2570_st A0 0 F 0 d2571_l0 = true := checkDesubChildren_cons_of d2594_ok d2571_l1_ok
private def d2571 : DesubTree := BP 0 d2571_l0
private theorem d2571_ok : checkDesubTree certSigmaS1Tbl h2570_st A0 d2571 = true := checkDesubTree_branchP_of rfl d2571_l0_ok
private def h2570 : HereWit := HD d2571
private theorem h2570_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,F,F,T,F,F,T,T,F] h2570 = true := checkHereWit_deadDesub_of (st' := h2570_st) rfl d2571_ok
private def h2596_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,F,F,T,T,F,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,F,T,T,F,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,F,T,T,F,F]] [] [])] 7)
private def d2597_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d2597_tl_ok : checkDesubChildren certSigmaS1Tbl h2596_st A0 0 F 8 d2597_tl = true := rfl
private def d2598 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2598_ok : checkDesubTree certSigmaS1Tbl h2596_st (A0.setP 0 7) d2598 = true := rfl
private def d2597_l7 : List DesubTree := d2598 :: d2597_tl
private theorem d2597_l7_ok : checkDesubChildren certSigmaS1Tbl h2596_st A0 0 F 7 d2597_l7 = true := checkDesubChildren_cons_of d2598_ok d2597_tl_ok
private def d2599 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2599_ok : checkDesubTree certSigmaS1Tbl h2596_st (A0.setP 0 6) d2599 = true := rfl
private def d2597_l6 : List DesubTree := d2599 :: d2597_l7
private theorem d2597_l6_ok : checkDesubChildren certSigmaS1Tbl h2596_st A0 0 F 6 d2597_l6 = true := checkDesubChildren_cons_of d2599_ok d2597_l7_ok
private def d2600 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2600_ok : checkDesubTree certSigmaS1Tbl h2596_st (A0.setP 0 5) d2600 = true := rfl
private def d2597_l5 : List DesubTree := d2600 :: d2597_l6
private theorem d2597_l5_ok : checkDesubChildren certSigmaS1Tbl h2596_st A0 0 F 5 d2597_l5 = true := checkDesubChildren_cons_of d2600_ok d2597_l6_ok
private def d2601 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d2601_ok : checkDesubTree certSigmaS1Tbl h2596_st (A0.setP 0 4) d2601 = true := rfl
private def d2597_l4 : List DesubTree := d2601 :: d2597_l5
private theorem d2597_l4_ok : checkDesubChildren certSigmaS1Tbl h2596_st A0 0 F 4 d2597_l4 = true := checkDesubChildren_cons_of d2601_ok d2597_l5_ok
private def d2602_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2602_tl_ok : checkDesubChildren certSigmaS1Tbl h2596_st (A0.setP 0 3) 1 T 5 d2602_tl = true := rfl
private def d2603 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2603_ok : checkDesubTree certSigmaS1Tbl h2596_st ((A0.setP 0 3).setS 1 4) d2603 = true := rfl
private def d2602_l4 : List DesubTree := d2603 :: d2602_tl
private theorem d2602_l4_ok : checkDesubChildren certSigmaS1Tbl h2596_st (A0.setP 0 3) 1 T 4 d2602_l4 = true := checkDesubChildren_cons_of d2603_ok d2602_tl_ok
private def d2604 : DesubTree := (DG 0 0)
private theorem d2604_ok : checkDesubTree certSigmaS1Tbl h2596_st ((A0.setP 0 3).setS 1 3) d2604 = true := rfl
private def d2602_l3 : List DesubTree := d2604 :: d2602_l4
private theorem d2602_l3_ok : checkDesubChildren certSigmaS1Tbl h2596_st (A0.setP 0 3) 1 T 3 d2602_l3 = true := checkDesubChildren_cons_of d2604_ok d2602_l4_ok
private def d2605 : DesubTree := (DG 0 0)
private theorem d2605_ok : checkDesubTree certSigmaS1Tbl h2596_st ((A0.setP 0 3).setS 1 2) d2605 = true := rfl
private def d2602_l2 : List DesubTree := d2605 :: d2602_l3
private theorem d2602_l2_ok : checkDesubChildren certSigmaS1Tbl h2596_st (A0.setP 0 3) 1 T 2 d2602_l2 = true := checkDesubChildren_cons_of d2605_ok d2602_l3_ok
private def d2606 : DesubTree := (DG 0 0)
private theorem d2606_ok : checkDesubTree certSigmaS1Tbl h2596_st ((A0.setP 0 3).setS 1 1) d2606 = true := rfl
private def d2602_l1 : List DesubTree := d2606 :: d2602_l2
private theorem d2602_l1_ok : checkDesubChildren certSigmaS1Tbl h2596_st (A0.setP 0 3) 1 T 1 d2602_l1 = true := checkDesubChildren_cons_of d2606_ok d2602_l2_ok
private def d2607 : DesubTree := (DG 0 0)
private theorem d2607_ok : checkDesubTree certSigmaS1Tbl h2596_st ((A0.setP 0 3).setS 1 0) d2607 = true := rfl
private def d2602_l0 : List DesubTree := d2607 :: d2602_l1
private theorem d2602_l0_ok : checkDesubChildren certSigmaS1Tbl h2596_st (A0.setP 0 3) 1 T 0 d2602_l0 = true := checkDesubChildren_cons_of d2607_ok d2602_l1_ok
private def d2602 : DesubTree := BS 1 d2602_l0
private theorem d2602_ok : checkDesubTree certSigmaS1Tbl h2596_st (A0.setP 0 3) d2602 = true := checkDesubTree_branchS_of rfl d2602_l0_ok
private def d2597_l3 : List DesubTree := d2602 :: d2597_l4
private theorem d2597_l3_ok : checkDesubChildren certSigmaS1Tbl h2596_st A0 0 F 3 d2597_l3 = true := checkDesubChildren_cons_of d2602_ok d2597_l4_ok
private def d2608_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d2608_tl_ok : checkDesubChildren certSigmaS1Tbl h2596_st (A0.setP 0 2) 1 T 6 d2608_tl = true := rfl
private def d2609 : DesubTree := (DG 0 0)
private theorem d2609_ok : checkDesubTree certSigmaS1Tbl h2596_st ((A0.setP 0 2).setS 1 5) d2609 = true := rfl
private def d2608_l5 : List DesubTree := d2609 :: d2608_tl
private theorem d2608_l5_ok : checkDesubChildren certSigmaS1Tbl h2596_st (A0.setP 0 2) 1 T 5 d2608_l5 = true := checkDesubChildren_cons_of d2609_ok d2608_tl_ok
private def d2610 : DesubTree := (DG 0 0)
private theorem d2610_ok : checkDesubTree certSigmaS1Tbl h2596_st ((A0.setP 0 2).setS 1 4) d2610 = true := rfl
private def d2608_l4 : List DesubTree := d2610 :: d2608_l5
private theorem d2608_l4_ok : checkDesubChildren certSigmaS1Tbl h2596_st (A0.setP 0 2) 1 T 4 d2608_l4 = true := checkDesubChildren_cons_of d2610_ok d2608_l5_ok
private def d2611 : DesubTree := (DG 0 0)
private theorem d2611_ok : checkDesubTree certSigmaS1Tbl h2596_st ((A0.setP 0 2).setS 1 3) d2611 = true := rfl
private def d2608_l3 : List DesubTree := d2611 :: d2608_l4
private theorem d2608_l3_ok : checkDesubChildren certSigmaS1Tbl h2596_st (A0.setP 0 2) 1 T 3 d2608_l3 = true := checkDesubChildren_cons_of d2611_ok d2608_l4_ok
private def d2612 : DesubTree := (DG 0 0)
private theorem d2612_ok : checkDesubTree certSigmaS1Tbl h2596_st ((A0.setP 0 2).setS 1 2) d2612 = true := rfl
private def d2608_l2 : List DesubTree := d2612 :: d2608_l3
private theorem d2608_l2_ok : checkDesubChildren certSigmaS1Tbl h2596_st (A0.setP 0 2) 1 T 2 d2608_l2 = true := checkDesubChildren_cons_of d2612_ok d2608_l3_ok
private def d2613 : DesubTree := (DG 0 0)
private theorem d2613_ok : checkDesubTree certSigmaS1Tbl h2596_st ((A0.setP 0 2).setS 1 1) d2613 = true := rfl
private def d2608_l1 : List DesubTree := d2613 :: d2608_l2
private theorem d2608_l1_ok : checkDesubChildren certSigmaS1Tbl h2596_st (A0.setP 0 2) 1 T 1 d2608_l1 = true := checkDesubChildren_cons_of d2613_ok d2608_l2_ok
private def d2614 : DesubTree := (DG 0 0)
private theorem d2614_ok : checkDesubTree certSigmaS1Tbl h2596_st ((A0.setP 0 2).setS 1 0) d2614 = true := rfl
private def d2608_l0 : List DesubTree := d2614 :: d2608_l1
private theorem d2608_l0_ok : checkDesubChildren certSigmaS1Tbl h2596_st (A0.setP 0 2) 1 T 0 d2608_l0 = true := checkDesubChildren_cons_of d2614_ok d2608_l1_ok
private def d2608 : DesubTree := BS 1 d2608_l0
private theorem d2608_ok : checkDesubTree certSigmaS1Tbl h2596_st (A0.setP 0 2) d2608 = true := checkDesubTree_branchS_of rfl d2608_l0_ok
private def d2597_l2 : List DesubTree := d2608 :: d2597_l3
private theorem d2597_l2_ok : checkDesubChildren certSigmaS1Tbl h2596_st A0 0 F 2 d2597_l2 = true := checkDesubChildren_cons_of d2608_ok d2597_l3_ok
private def d2615_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2615_tl_ok : checkDesubChildren certSigmaS1Tbl h2596_st (A0.setP 0 1) 1 T 4 d2615_tl = true := rfl
private def d2616 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2616_ok : checkDesubTree certSigmaS1Tbl h2596_st ((A0.setP 0 1).setS 1 3) d2616 = true := rfl
private def d2615_l3 : List DesubTree := d2616 :: d2615_tl
private theorem d2615_l3_ok : checkDesubChildren certSigmaS1Tbl h2596_st (A0.setP 0 1) 1 T 3 d2615_l3 = true := checkDesubChildren_cons_of d2616_ok d2615_tl_ok
private def d2617 : DesubTree := (DG 0 0)
private theorem d2617_ok : checkDesubTree certSigmaS1Tbl h2596_st ((A0.setP 0 1).setS 1 2) d2617 = true := rfl
private def d2615_l2 : List DesubTree := d2617 :: d2615_l3
private theorem d2615_l2_ok : checkDesubChildren certSigmaS1Tbl h2596_st (A0.setP 0 1) 1 T 2 d2615_l2 = true := checkDesubChildren_cons_of d2617_ok d2615_l3_ok
private def d2618 : DesubTree := (DG 0 0)
private theorem d2618_ok : checkDesubTree certSigmaS1Tbl h2596_st ((A0.setP 0 1).setS 1 1) d2618 = true := rfl
private def d2615_l1 : List DesubTree := d2618 :: d2615_l2
private theorem d2615_l1_ok : checkDesubChildren certSigmaS1Tbl h2596_st (A0.setP 0 1) 1 T 1 d2615_l1 = true := checkDesubChildren_cons_of d2618_ok d2615_l2_ok
private def d2619 : DesubTree := (DG 0 0)
private theorem d2619_ok : checkDesubTree certSigmaS1Tbl h2596_st ((A0.setP 0 1).setS 1 0) d2619 = true := rfl
private def d2615_l0 : List DesubTree := d2619 :: d2615_l1
private theorem d2615_l0_ok : checkDesubChildren certSigmaS1Tbl h2596_st (A0.setP 0 1) 1 T 0 d2615_l0 = true := checkDesubChildren_cons_of d2619_ok d2615_l1_ok
private def d2615 : DesubTree := BS 1 d2615_l0
private theorem d2615_ok : checkDesubTree certSigmaS1Tbl h2596_st (A0.setP 0 1) d2615 = true := checkDesubTree_branchS_of rfl d2615_l0_ok
private def d2597_l1 : List DesubTree := d2615 :: d2597_l2
private theorem d2597_l1_ok : checkDesubChildren certSigmaS1Tbl h2596_st A0 0 F 1 d2597_l1 = true := checkDesubChildren_cons_of d2615_ok d2597_l2_ok
private def d2620 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2620_ok : checkDesubTree certSigmaS1Tbl h2596_st (A0.setP 0 0) d2620 = true := rfl
private def d2597_l0 : List DesubTree := d2620 :: d2597_l1
private theorem d2597_l0_ok : checkDesubChildren certSigmaS1Tbl h2596_st A0 0 F 0 d2597_l0 = true := checkDesubChildren_cons_of d2620_ok d2597_l1_ok
private def d2597 : DesubTree := BP 0 d2597_l0
private theorem d2597_ok : checkDesubTree certSigmaS1Tbl h2596_st A0 d2597 = true := checkDesubTree_branchP_of rfl d2597_l0_ok
private def h2596 : HereWit := HD d2597
private theorem h2596_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,F,F,T,F,F,T,T,F,F] h2596 = true := checkHereWit_deadDesub_of (st' := h2596_st) rfl d2597_ok
private def t2621 : ShortTree := PF
private theorem t2621_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,F,F,T,T,F,F,F] t2621 = true := rfl
private def h2623_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,F,F,T,T,F,F,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,F,T,T,F,F,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,F,T,T,F,F,T]] [] [])] 7)
private def d2624_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d2624_tl_ok : checkDesubChildren certSigmaS1Tbl h2623_st A0 0 F 8 d2624_tl = true := rfl
private def d2625 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2625_ok : checkDesubTree certSigmaS1Tbl h2623_st (A0.setP 0 7) d2625 = true := rfl
private def d2624_l7 : List DesubTree := d2625 :: d2624_tl
private theorem d2624_l7_ok : checkDesubChildren certSigmaS1Tbl h2623_st A0 0 F 7 d2624_l7 = true := checkDesubChildren_cons_of d2625_ok d2624_tl_ok
private def d2626 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2626_ok : checkDesubTree certSigmaS1Tbl h2623_st (A0.setP 0 6) d2626 = true := rfl
private def d2624_l6 : List DesubTree := d2626 :: d2624_l7
private theorem d2624_l6_ok : checkDesubChildren certSigmaS1Tbl h2623_st A0 0 F 6 d2624_l6 = true := checkDesubChildren_cons_of d2626_ok d2624_l7_ok
private def d2627 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2627_ok : checkDesubTree certSigmaS1Tbl h2623_st (A0.setP 0 5) d2627 = true := rfl
private def d2624_l5 : List DesubTree := d2627 :: d2624_l6
private theorem d2624_l5_ok : checkDesubChildren certSigmaS1Tbl h2623_st A0 0 F 5 d2624_l5 = true := checkDesubChildren_cons_of d2627_ok d2624_l6_ok
private def d2628 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d2628_ok : checkDesubTree certSigmaS1Tbl h2623_st (A0.setP 0 4) d2628 = true := rfl
private def d2624_l4 : List DesubTree := d2628 :: d2624_l5
private theorem d2624_l4_ok : checkDesubChildren certSigmaS1Tbl h2623_st A0 0 F 4 d2624_l4 = true := checkDesubChildren_cons_of d2628_ok d2624_l5_ok
private def d2629_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2629_tl_ok : checkDesubChildren certSigmaS1Tbl h2623_st (A0.setP 0 3) 1 T 5 d2629_tl = true := rfl
private def d2630 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2630_ok : checkDesubTree certSigmaS1Tbl h2623_st ((A0.setP 0 3).setS 1 4) d2630 = true := rfl
private def d2629_l4 : List DesubTree := d2630 :: d2629_tl
private theorem d2629_l4_ok : checkDesubChildren certSigmaS1Tbl h2623_st (A0.setP 0 3) 1 T 4 d2629_l4 = true := checkDesubChildren_cons_of d2630_ok d2629_tl_ok
private def d2631 : DesubTree := (DG 0 0)
private theorem d2631_ok : checkDesubTree certSigmaS1Tbl h2623_st ((A0.setP 0 3).setS 1 3) d2631 = true := rfl
private def d2629_l3 : List DesubTree := d2631 :: d2629_l4
private theorem d2629_l3_ok : checkDesubChildren certSigmaS1Tbl h2623_st (A0.setP 0 3) 1 T 3 d2629_l3 = true := checkDesubChildren_cons_of d2631_ok d2629_l4_ok
private def d2632 : DesubTree := (DG 0 0)
private theorem d2632_ok : checkDesubTree certSigmaS1Tbl h2623_st ((A0.setP 0 3).setS 1 2) d2632 = true := rfl
private def d2629_l2 : List DesubTree := d2632 :: d2629_l3
private theorem d2629_l2_ok : checkDesubChildren certSigmaS1Tbl h2623_st (A0.setP 0 3) 1 T 2 d2629_l2 = true := checkDesubChildren_cons_of d2632_ok d2629_l3_ok
private def d2633 : DesubTree := (DG 0 0)
private theorem d2633_ok : checkDesubTree certSigmaS1Tbl h2623_st ((A0.setP 0 3).setS 1 1) d2633 = true := rfl
private def d2629_l1 : List DesubTree := d2633 :: d2629_l2
private theorem d2629_l1_ok : checkDesubChildren certSigmaS1Tbl h2623_st (A0.setP 0 3) 1 T 1 d2629_l1 = true := checkDesubChildren_cons_of d2633_ok d2629_l2_ok
private def d2634 : DesubTree := (DG 0 0)
private theorem d2634_ok : checkDesubTree certSigmaS1Tbl h2623_st ((A0.setP 0 3).setS 1 0) d2634 = true := rfl
private def d2629_l0 : List DesubTree := d2634 :: d2629_l1
private theorem d2629_l0_ok : checkDesubChildren certSigmaS1Tbl h2623_st (A0.setP 0 3) 1 T 0 d2629_l0 = true := checkDesubChildren_cons_of d2634_ok d2629_l1_ok
private def d2629 : DesubTree := BS 1 d2629_l0
private theorem d2629_ok : checkDesubTree certSigmaS1Tbl h2623_st (A0.setP 0 3) d2629 = true := checkDesubTree_branchS_of rfl d2629_l0_ok
private def d2624_l3 : List DesubTree := d2629 :: d2624_l4
private theorem d2624_l3_ok : checkDesubChildren certSigmaS1Tbl h2623_st A0 0 F 3 d2624_l3 = true := checkDesubChildren_cons_of d2629_ok d2624_l4_ok
private def d2635_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d2635_tl_ok : checkDesubChildren certSigmaS1Tbl h2623_st (A0.setP 0 2) 1 T 6 d2635_tl = true := rfl
private def d2636 : DesubTree := (DG 0 0)
private theorem d2636_ok : checkDesubTree certSigmaS1Tbl h2623_st ((A0.setP 0 2).setS 1 5) d2636 = true := rfl
private def d2635_l5 : List DesubTree := d2636 :: d2635_tl
private theorem d2635_l5_ok : checkDesubChildren certSigmaS1Tbl h2623_st (A0.setP 0 2) 1 T 5 d2635_l5 = true := checkDesubChildren_cons_of d2636_ok d2635_tl_ok
private def d2637 : DesubTree := (DG 0 0)
private theorem d2637_ok : checkDesubTree certSigmaS1Tbl h2623_st ((A0.setP 0 2).setS 1 4) d2637 = true := rfl
private def d2635_l4 : List DesubTree := d2637 :: d2635_l5
private theorem d2635_l4_ok : checkDesubChildren certSigmaS1Tbl h2623_st (A0.setP 0 2) 1 T 4 d2635_l4 = true := checkDesubChildren_cons_of d2637_ok d2635_l5_ok
private def d2638 : DesubTree := (DG 0 0)
private theorem d2638_ok : checkDesubTree certSigmaS1Tbl h2623_st ((A0.setP 0 2).setS 1 3) d2638 = true := rfl
private def d2635_l3 : List DesubTree := d2638 :: d2635_l4
private theorem d2635_l3_ok : checkDesubChildren certSigmaS1Tbl h2623_st (A0.setP 0 2) 1 T 3 d2635_l3 = true := checkDesubChildren_cons_of d2638_ok d2635_l4_ok
private def d2639 : DesubTree := (DG 0 0)
private theorem d2639_ok : checkDesubTree certSigmaS1Tbl h2623_st ((A0.setP 0 2).setS 1 2) d2639 = true := rfl
private def d2635_l2 : List DesubTree := d2639 :: d2635_l3
private theorem d2635_l2_ok : checkDesubChildren certSigmaS1Tbl h2623_st (A0.setP 0 2) 1 T 2 d2635_l2 = true := checkDesubChildren_cons_of d2639_ok d2635_l3_ok
private def d2640 : DesubTree := (DG 0 0)
private theorem d2640_ok : checkDesubTree certSigmaS1Tbl h2623_st ((A0.setP 0 2).setS 1 1) d2640 = true := rfl
private def d2635_l1 : List DesubTree := d2640 :: d2635_l2
private theorem d2635_l1_ok : checkDesubChildren certSigmaS1Tbl h2623_st (A0.setP 0 2) 1 T 1 d2635_l1 = true := checkDesubChildren_cons_of d2640_ok d2635_l2_ok
private def d2641 : DesubTree := (DG 0 0)
private theorem d2641_ok : checkDesubTree certSigmaS1Tbl h2623_st ((A0.setP 0 2).setS 1 0) d2641 = true := rfl
private def d2635_l0 : List DesubTree := d2641 :: d2635_l1
private theorem d2635_l0_ok : checkDesubChildren certSigmaS1Tbl h2623_st (A0.setP 0 2) 1 T 0 d2635_l0 = true := checkDesubChildren_cons_of d2641_ok d2635_l1_ok
private def d2635 : DesubTree := BS 1 d2635_l0
private theorem d2635_ok : checkDesubTree certSigmaS1Tbl h2623_st (A0.setP 0 2) d2635 = true := checkDesubTree_branchS_of rfl d2635_l0_ok
private def d2624_l2 : List DesubTree := d2635 :: d2624_l3
private theorem d2624_l2_ok : checkDesubChildren certSigmaS1Tbl h2623_st A0 0 F 2 d2624_l2 = true := checkDesubChildren_cons_of d2635_ok d2624_l3_ok
private def d2642_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2642_tl_ok : checkDesubChildren certSigmaS1Tbl h2623_st (A0.setP 0 1) 1 T 4 d2642_tl = true := rfl
private def d2643 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2643_ok : checkDesubTree certSigmaS1Tbl h2623_st ((A0.setP 0 1).setS 1 3) d2643 = true := rfl
private def d2642_l3 : List DesubTree := d2643 :: d2642_tl
private theorem d2642_l3_ok : checkDesubChildren certSigmaS1Tbl h2623_st (A0.setP 0 1) 1 T 3 d2642_l3 = true := checkDesubChildren_cons_of d2643_ok d2642_tl_ok
private def d2644 : DesubTree := (DG 0 0)
private theorem d2644_ok : checkDesubTree certSigmaS1Tbl h2623_st ((A0.setP 0 1).setS 1 2) d2644 = true := rfl
private def d2642_l2 : List DesubTree := d2644 :: d2642_l3
private theorem d2642_l2_ok : checkDesubChildren certSigmaS1Tbl h2623_st (A0.setP 0 1) 1 T 2 d2642_l2 = true := checkDesubChildren_cons_of d2644_ok d2642_l3_ok
private def d2645 : DesubTree := (DG 0 0)
private theorem d2645_ok : checkDesubTree certSigmaS1Tbl h2623_st ((A0.setP 0 1).setS 1 1) d2645 = true := rfl
private def d2642_l1 : List DesubTree := d2645 :: d2642_l2
private theorem d2642_l1_ok : checkDesubChildren certSigmaS1Tbl h2623_st (A0.setP 0 1) 1 T 1 d2642_l1 = true := checkDesubChildren_cons_of d2645_ok d2642_l2_ok
private def d2646 : DesubTree := (DG 0 0)
private theorem d2646_ok : checkDesubTree certSigmaS1Tbl h2623_st ((A0.setP 0 1).setS 1 0) d2646 = true := rfl
private def d2642_l0 : List DesubTree := d2646 :: d2642_l1
private theorem d2642_l0_ok : checkDesubChildren certSigmaS1Tbl h2623_st (A0.setP 0 1) 1 T 0 d2642_l0 = true := checkDesubChildren_cons_of d2646_ok d2642_l1_ok
private def d2642 : DesubTree := BS 1 d2642_l0
private theorem d2642_ok : checkDesubTree certSigmaS1Tbl h2623_st (A0.setP 0 1) d2642 = true := checkDesubTree_branchS_of rfl d2642_l0_ok
private def d2624_l1 : List DesubTree := d2642 :: d2624_l2
private theorem d2624_l1_ok : checkDesubChildren certSigmaS1Tbl h2623_st A0 0 F 1 d2624_l1 = true := checkDesubChildren_cons_of d2642_ok d2624_l2_ok
private def d2647 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2647_ok : checkDesubTree certSigmaS1Tbl h2623_st (A0.setP 0 0) d2647 = true := rfl
private def d2624_l0 : List DesubTree := d2647 :: d2624_l1
private theorem d2624_l0_ok : checkDesubChildren certSigmaS1Tbl h2623_st A0 0 F 0 d2624_l0 = true := checkDesubChildren_cons_of d2647_ok d2624_l1_ok
private def d2624 : DesubTree := BP 0 d2624_l0
private theorem d2624_ok : checkDesubTree certSigmaS1Tbl h2623_st A0 d2624 = true := checkDesubTree_branchP_of rfl d2624_l0_ok
private def h2623 : HereWit := HD d2624
private theorem h2623_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,F,F,T,F,F,T,T,F,F,T] h2623 = true := checkHereWit_deadDesub_of (st' := h2623_st) rfl d2624_ok
private def h2649_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,F,F,T,T,F,F,T,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,F,T,T,F,F,T,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,F,T,T,F,F,T,F]] [] [])] 7)
private def d2650_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d2650_tl_ok : checkDesubChildren certSigmaS1Tbl h2649_st A0 0 F 8 d2650_tl = true := rfl
private def d2651 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2651_ok : checkDesubTree certSigmaS1Tbl h2649_st (A0.setP 0 7) d2651 = true := rfl
private def d2650_l7 : List DesubTree := d2651 :: d2650_tl
private theorem d2650_l7_ok : checkDesubChildren certSigmaS1Tbl h2649_st A0 0 F 7 d2650_l7 = true := checkDesubChildren_cons_of d2651_ok d2650_tl_ok
private def d2652 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2652_ok : checkDesubTree certSigmaS1Tbl h2649_st (A0.setP 0 6) d2652 = true := rfl
private def d2650_l6 : List DesubTree := d2652 :: d2650_l7
private theorem d2650_l6_ok : checkDesubChildren certSigmaS1Tbl h2649_st A0 0 F 6 d2650_l6 = true := checkDesubChildren_cons_of d2652_ok d2650_l7_ok
private def d2653 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2653_ok : checkDesubTree certSigmaS1Tbl h2649_st (A0.setP 0 5) d2653 = true := rfl
private def d2650_l5 : List DesubTree := d2653 :: d2650_l6
private theorem d2650_l5_ok : checkDesubChildren certSigmaS1Tbl h2649_st A0 0 F 5 d2650_l5 = true := checkDesubChildren_cons_of d2653_ok d2650_l6_ok
private def d2654 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d2654_ok : checkDesubTree certSigmaS1Tbl h2649_st (A0.setP 0 4) d2654 = true := rfl
private def d2650_l4 : List DesubTree := d2654 :: d2650_l5
private theorem d2650_l4_ok : checkDesubChildren certSigmaS1Tbl h2649_st A0 0 F 4 d2650_l4 = true := checkDesubChildren_cons_of d2654_ok d2650_l5_ok
private def d2655_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2655_tl_ok : checkDesubChildren certSigmaS1Tbl h2649_st (A0.setP 0 3) 1 T 5 d2655_tl = true := rfl
private def d2656 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2656_ok : checkDesubTree certSigmaS1Tbl h2649_st ((A0.setP 0 3).setS 1 4) d2656 = true := rfl
private def d2655_l4 : List DesubTree := d2656 :: d2655_tl
private theorem d2655_l4_ok : checkDesubChildren certSigmaS1Tbl h2649_st (A0.setP 0 3) 1 T 4 d2655_l4 = true := checkDesubChildren_cons_of d2656_ok d2655_tl_ok
private def d2657 : DesubTree := (DG 0 0)
private theorem d2657_ok : checkDesubTree certSigmaS1Tbl h2649_st ((A0.setP 0 3).setS 1 3) d2657 = true := rfl
private def d2655_l3 : List DesubTree := d2657 :: d2655_l4
private theorem d2655_l3_ok : checkDesubChildren certSigmaS1Tbl h2649_st (A0.setP 0 3) 1 T 3 d2655_l3 = true := checkDesubChildren_cons_of d2657_ok d2655_l4_ok
private def d2658 : DesubTree := (DG 0 0)
private theorem d2658_ok : checkDesubTree certSigmaS1Tbl h2649_st ((A0.setP 0 3).setS 1 2) d2658 = true := rfl
private def d2655_l2 : List DesubTree := d2658 :: d2655_l3
private theorem d2655_l2_ok : checkDesubChildren certSigmaS1Tbl h2649_st (A0.setP 0 3) 1 T 2 d2655_l2 = true := checkDesubChildren_cons_of d2658_ok d2655_l3_ok
private def d2659 : DesubTree := (DG 0 0)
private theorem d2659_ok : checkDesubTree certSigmaS1Tbl h2649_st ((A0.setP 0 3).setS 1 1) d2659 = true := rfl
private def d2655_l1 : List DesubTree := d2659 :: d2655_l2
private theorem d2655_l1_ok : checkDesubChildren certSigmaS1Tbl h2649_st (A0.setP 0 3) 1 T 1 d2655_l1 = true := checkDesubChildren_cons_of d2659_ok d2655_l2_ok
private def d2660 : DesubTree := (DG 0 0)
private theorem d2660_ok : checkDesubTree certSigmaS1Tbl h2649_st ((A0.setP 0 3).setS 1 0) d2660 = true := rfl
private def d2655_l0 : List DesubTree := d2660 :: d2655_l1
private theorem d2655_l0_ok : checkDesubChildren certSigmaS1Tbl h2649_st (A0.setP 0 3) 1 T 0 d2655_l0 = true := checkDesubChildren_cons_of d2660_ok d2655_l1_ok
private def d2655 : DesubTree := BS 1 d2655_l0
private theorem d2655_ok : checkDesubTree certSigmaS1Tbl h2649_st (A0.setP 0 3) d2655 = true := checkDesubTree_branchS_of rfl d2655_l0_ok
private def d2650_l3 : List DesubTree := d2655 :: d2650_l4
private theorem d2650_l3_ok : checkDesubChildren certSigmaS1Tbl h2649_st A0 0 F 3 d2650_l3 = true := checkDesubChildren_cons_of d2655_ok d2650_l4_ok
private def d2661_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d2661_tl_ok : checkDesubChildren certSigmaS1Tbl h2649_st (A0.setP 0 2) 1 T 6 d2661_tl = true := rfl
private def d2662 : DesubTree := (DG 0 0)
private theorem d2662_ok : checkDesubTree certSigmaS1Tbl h2649_st ((A0.setP 0 2).setS 1 5) d2662 = true := rfl
private def d2661_l5 : List DesubTree := d2662 :: d2661_tl
private theorem d2661_l5_ok : checkDesubChildren certSigmaS1Tbl h2649_st (A0.setP 0 2) 1 T 5 d2661_l5 = true := checkDesubChildren_cons_of d2662_ok d2661_tl_ok
private def d2663 : DesubTree := (DG 0 0)
private theorem d2663_ok : checkDesubTree certSigmaS1Tbl h2649_st ((A0.setP 0 2).setS 1 4) d2663 = true := rfl
private def d2661_l4 : List DesubTree := d2663 :: d2661_l5
private theorem d2661_l4_ok : checkDesubChildren certSigmaS1Tbl h2649_st (A0.setP 0 2) 1 T 4 d2661_l4 = true := checkDesubChildren_cons_of d2663_ok d2661_l5_ok
private def d2664 : DesubTree := (DG 0 0)
private theorem d2664_ok : checkDesubTree certSigmaS1Tbl h2649_st ((A0.setP 0 2).setS 1 3) d2664 = true := rfl
private def d2661_l3 : List DesubTree := d2664 :: d2661_l4
private theorem d2661_l3_ok : checkDesubChildren certSigmaS1Tbl h2649_st (A0.setP 0 2) 1 T 3 d2661_l3 = true := checkDesubChildren_cons_of d2664_ok d2661_l4_ok
private def d2665 : DesubTree := (DG 0 0)
private theorem d2665_ok : checkDesubTree certSigmaS1Tbl h2649_st ((A0.setP 0 2).setS 1 2) d2665 = true := rfl
private def d2661_l2 : List DesubTree := d2665 :: d2661_l3
private theorem d2661_l2_ok : checkDesubChildren certSigmaS1Tbl h2649_st (A0.setP 0 2) 1 T 2 d2661_l2 = true := checkDesubChildren_cons_of d2665_ok d2661_l3_ok
private def d2666 : DesubTree := (DG 0 0)
private theorem d2666_ok : checkDesubTree certSigmaS1Tbl h2649_st ((A0.setP 0 2).setS 1 1) d2666 = true := rfl
private def d2661_l1 : List DesubTree := d2666 :: d2661_l2
private theorem d2661_l1_ok : checkDesubChildren certSigmaS1Tbl h2649_st (A0.setP 0 2) 1 T 1 d2661_l1 = true := checkDesubChildren_cons_of d2666_ok d2661_l2_ok
private def d2667 : DesubTree := (DG 0 0)
private theorem d2667_ok : checkDesubTree certSigmaS1Tbl h2649_st ((A0.setP 0 2).setS 1 0) d2667 = true := rfl
private def d2661_l0 : List DesubTree := d2667 :: d2661_l1
private theorem d2661_l0_ok : checkDesubChildren certSigmaS1Tbl h2649_st (A0.setP 0 2) 1 T 0 d2661_l0 = true := checkDesubChildren_cons_of d2667_ok d2661_l1_ok
private def d2661 : DesubTree := BS 1 d2661_l0
private theorem d2661_ok : checkDesubTree certSigmaS1Tbl h2649_st (A0.setP 0 2) d2661 = true := checkDesubTree_branchS_of rfl d2661_l0_ok
private def d2650_l2 : List DesubTree := d2661 :: d2650_l3
private theorem d2650_l2_ok : checkDesubChildren certSigmaS1Tbl h2649_st A0 0 F 2 d2650_l2 = true := checkDesubChildren_cons_of d2661_ok d2650_l3_ok
private def d2668_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2668_tl_ok : checkDesubChildren certSigmaS1Tbl h2649_st (A0.setP 0 1) 1 T 4 d2668_tl = true := rfl
private def d2669 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2669_ok : checkDesubTree certSigmaS1Tbl h2649_st ((A0.setP 0 1).setS 1 3) d2669 = true := rfl
private def d2668_l3 : List DesubTree := d2669 :: d2668_tl
private theorem d2668_l3_ok : checkDesubChildren certSigmaS1Tbl h2649_st (A0.setP 0 1) 1 T 3 d2668_l3 = true := checkDesubChildren_cons_of d2669_ok d2668_tl_ok
private def d2670 : DesubTree := (DG 0 0)
private theorem d2670_ok : checkDesubTree certSigmaS1Tbl h2649_st ((A0.setP 0 1).setS 1 2) d2670 = true := rfl
private def d2668_l2 : List DesubTree := d2670 :: d2668_l3
private theorem d2668_l2_ok : checkDesubChildren certSigmaS1Tbl h2649_st (A0.setP 0 1) 1 T 2 d2668_l2 = true := checkDesubChildren_cons_of d2670_ok d2668_l3_ok
private def d2671 : DesubTree := (DG 0 0)
private theorem d2671_ok : checkDesubTree certSigmaS1Tbl h2649_st ((A0.setP 0 1).setS 1 1) d2671 = true := rfl
private def d2668_l1 : List DesubTree := d2671 :: d2668_l2
private theorem d2668_l1_ok : checkDesubChildren certSigmaS1Tbl h2649_st (A0.setP 0 1) 1 T 1 d2668_l1 = true := checkDesubChildren_cons_of d2671_ok d2668_l2_ok
private def d2672 : DesubTree := (DG 0 0)
private theorem d2672_ok : checkDesubTree certSigmaS1Tbl h2649_st ((A0.setP 0 1).setS 1 0) d2672 = true := rfl
private def d2668_l0 : List DesubTree := d2672 :: d2668_l1
private theorem d2668_l0_ok : checkDesubChildren certSigmaS1Tbl h2649_st (A0.setP 0 1) 1 T 0 d2668_l0 = true := checkDesubChildren_cons_of d2672_ok d2668_l1_ok
private def d2668 : DesubTree := BS 1 d2668_l0
private theorem d2668_ok : checkDesubTree certSigmaS1Tbl h2649_st (A0.setP 0 1) d2668 = true := checkDesubTree_branchS_of rfl d2668_l0_ok
private def d2650_l1 : List DesubTree := d2668 :: d2650_l2
private theorem d2650_l1_ok : checkDesubChildren certSigmaS1Tbl h2649_st A0 0 F 1 d2650_l1 = true := checkDesubChildren_cons_of d2668_ok d2650_l2_ok
private def d2673 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2673_ok : checkDesubTree certSigmaS1Tbl h2649_st (A0.setP 0 0) d2673 = true := rfl
private def d2650_l0 : List DesubTree := d2673 :: d2650_l1
private theorem d2650_l0_ok : checkDesubChildren certSigmaS1Tbl h2649_st A0 0 F 0 d2650_l0 = true := checkDesubChildren_cons_of d2673_ok d2650_l1_ok
private def d2650 : DesubTree := BP 0 d2650_l0
private theorem d2650_ok : checkDesubTree certSigmaS1Tbl h2649_st A0 d2650 = true := checkDesubTree_branchP_of rfl d2650_l0_ok
private def h2649 : HereWit := HD d2650
private theorem h2649_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,F,F,T,F,F,T,T,F,F,T,F] h2649 = true := checkHereWit_deadDesub_of (st' := h2649_st) rfl d2650_ok
private def t2648 : ShortTree := SL h2649
private theorem t2648_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,F,F,T,T,F,F,T,F] t2648 = true := checkShortTree_leaf_of rfl h2649_ok
private def t2674 : ShortTree := PF
private theorem t2674_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,F,F,T,T,F,F,T,T] t2674 = true := rfl
private def t2622 : ShortTree := SN (some h2623) t2648 t2674
private theorem t2622_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,F,F,T,T,F,F,T] t2622 = true := checkShortTree_node_of h2623_ok t2648_ok t2674_ok
private def t2595 : ShortTree := SN (some h2596) t2621 t2622
private theorem t2595_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,F,F,T,T,F,F] t2595 = true := checkShortTree_node_of h2596_ok t2621_ok t2622_ok
private def t2675 : ShortTree := PF
private theorem t2675_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,F,F,T,T,F,T] t2675 = true := rfl
private def t2569 : ShortTree := SN (some h2570) t2595 t2675
private theorem t2569_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,F,F,T,T,F] t2569 = true := checkShortTree_node_of h2570_ok t2595_ok t2675_ok
private def t2676 : ShortTree := PF
private theorem t2676_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,F,F,T,T,T] t2676 = true := rfl
private def t2543 : ShortTree := SN (some h2544) t2569 t2676
private theorem t2543_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,F,F,T,T] t2543 = true := checkShortTree_node_of h2544_ok t2569_ok t2676_ok
private def t2407 : ShortTree := SN (some h2408) t2409 t2543
private theorem t2407_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,F,F,T] t2407 = true := checkShortTree_node_of h2408_ok t2409_ok t2543_ok
private def t2380 : ShortTree := SN (some h2381) t2406 t2407
private theorem t2380_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,F,F] t2380 = true := checkShortTree_node_of h2381_ok t2406_ok t2407_ok
private def h2678 : HereWit := (HS (SW 545 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h2678_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,F,F,T,F,T] h2678 = true := rfl
private def t2679 : ShortTree := PF
private theorem t2679_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,F,T,F] t2679 = true := rfl
private def h2681_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,F,T,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,T,T]] [] [])] 7)
private def d2682_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d2682_tl_ok : checkDesubChildren certSigmaS1Tbl h2681_st A0 0 F 8 d2682_tl = true := rfl
private def d2683 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2683_ok : checkDesubTree certSigmaS1Tbl h2681_st (A0.setP 0 7) d2683 = true := rfl
private def d2682_l7 : List DesubTree := d2683 :: d2682_tl
private theorem d2682_l7_ok : checkDesubChildren certSigmaS1Tbl h2681_st A0 0 F 7 d2682_l7 = true := checkDesubChildren_cons_of d2683_ok d2682_tl_ok
private def d2684 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2684_ok : checkDesubTree certSigmaS1Tbl h2681_st (A0.setP 0 6) d2684 = true := rfl
private def d2682_l6 : List DesubTree := d2684 :: d2682_l7
private theorem d2682_l6_ok : checkDesubChildren certSigmaS1Tbl h2681_st A0 0 F 6 d2682_l6 = true := checkDesubChildren_cons_of d2684_ok d2682_l7_ok
private def d2685 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2685_ok : checkDesubTree certSigmaS1Tbl h2681_st (A0.setP 0 5) d2685 = true := rfl
private def d2682_l5 : List DesubTree := d2685 :: d2682_l6
private theorem d2682_l5_ok : checkDesubChildren certSigmaS1Tbl h2681_st A0 0 F 5 d2682_l5 = true := checkDesubChildren_cons_of d2685_ok d2682_l6_ok
private def d2686 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d2686_ok : checkDesubTree certSigmaS1Tbl h2681_st (A0.setP 0 4) d2686 = true := rfl
private def d2682_l4 : List DesubTree := d2686 :: d2682_l5
private theorem d2682_l4_ok : checkDesubChildren certSigmaS1Tbl h2681_st A0 0 F 4 d2682_l4 = true := checkDesubChildren_cons_of d2686_ok d2682_l5_ok
private def d2687_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2687_tl_ok : checkDesubChildren certSigmaS1Tbl h2681_st (A0.setP 0 3) 1 T 5 d2687_tl = true := rfl
private def d2688 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2688_ok : checkDesubTree certSigmaS1Tbl h2681_st ((A0.setP 0 3).setS 1 4) d2688 = true := rfl
private def d2687_l4 : List DesubTree := d2688 :: d2687_tl
private theorem d2687_l4_ok : checkDesubChildren certSigmaS1Tbl h2681_st (A0.setP 0 3) 1 T 4 d2687_l4 = true := checkDesubChildren_cons_of d2688_ok d2687_tl_ok
private def d2689 : DesubTree := (DG 0 0)
private theorem d2689_ok : checkDesubTree certSigmaS1Tbl h2681_st ((A0.setP 0 3).setS 1 3) d2689 = true := rfl
private def d2687_l3 : List DesubTree := d2689 :: d2687_l4
private theorem d2687_l3_ok : checkDesubChildren certSigmaS1Tbl h2681_st (A0.setP 0 3) 1 T 3 d2687_l3 = true := checkDesubChildren_cons_of d2689_ok d2687_l4_ok
private def d2690 : DesubTree := (DG 0 0)
private theorem d2690_ok : checkDesubTree certSigmaS1Tbl h2681_st ((A0.setP 0 3).setS 1 2) d2690 = true := rfl
private def d2687_l2 : List DesubTree := d2690 :: d2687_l3
private theorem d2687_l2_ok : checkDesubChildren certSigmaS1Tbl h2681_st (A0.setP 0 3) 1 T 2 d2687_l2 = true := checkDesubChildren_cons_of d2690_ok d2687_l3_ok
private def d2691 : DesubTree := (DG 0 0)
private theorem d2691_ok : checkDesubTree certSigmaS1Tbl h2681_st ((A0.setP 0 3).setS 1 1) d2691 = true := rfl
private def d2687_l1 : List DesubTree := d2691 :: d2687_l2
private theorem d2687_l1_ok : checkDesubChildren certSigmaS1Tbl h2681_st (A0.setP 0 3) 1 T 1 d2687_l1 = true := checkDesubChildren_cons_of d2691_ok d2687_l2_ok
private def d2692 : DesubTree := (DG 0 0)
private theorem d2692_ok : checkDesubTree certSigmaS1Tbl h2681_st ((A0.setP 0 3).setS 1 0) d2692 = true := rfl
private def d2687_l0 : List DesubTree := d2692 :: d2687_l1
private theorem d2687_l0_ok : checkDesubChildren certSigmaS1Tbl h2681_st (A0.setP 0 3) 1 T 0 d2687_l0 = true := checkDesubChildren_cons_of d2692_ok d2687_l1_ok
private def d2687 : DesubTree := BS 1 d2687_l0
private theorem d2687_ok : checkDesubTree certSigmaS1Tbl h2681_st (A0.setP 0 3) d2687 = true := checkDesubTree_branchS_of rfl d2687_l0_ok
private def d2682_l3 : List DesubTree := d2687 :: d2682_l4
private theorem d2682_l3_ok : checkDesubChildren certSigmaS1Tbl h2681_st A0 0 F 3 d2682_l3 = true := checkDesubChildren_cons_of d2687_ok d2682_l4_ok
private def d2693_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d2693_tl_ok : checkDesubChildren certSigmaS1Tbl h2681_st (A0.setP 0 2) 1 T 6 d2693_tl = true := rfl
private def d2694 : DesubTree := (DG 0 0)
private theorem d2694_ok : checkDesubTree certSigmaS1Tbl h2681_st ((A0.setP 0 2).setS 1 5) d2694 = true := rfl
private def d2693_l5 : List DesubTree := d2694 :: d2693_tl
private theorem d2693_l5_ok : checkDesubChildren certSigmaS1Tbl h2681_st (A0.setP 0 2) 1 T 5 d2693_l5 = true := checkDesubChildren_cons_of d2694_ok d2693_tl_ok
private def d2695 : DesubTree := (DG 0 0)
private theorem d2695_ok : checkDesubTree certSigmaS1Tbl h2681_st ((A0.setP 0 2).setS 1 4) d2695 = true := rfl
private def d2693_l4 : List DesubTree := d2695 :: d2693_l5
private theorem d2693_l4_ok : checkDesubChildren certSigmaS1Tbl h2681_st (A0.setP 0 2) 1 T 4 d2693_l4 = true := checkDesubChildren_cons_of d2695_ok d2693_l5_ok
private def d2696 : DesubTree := (DG 0 0)
private theorem d2696_ok : checkDesubTree certSigmaS1Tbl h2681_st ((A0.setP 0 2).setS 1 3) d2696 = true := rfl
private def d2693_l3 : List DesubTree := d2696 :: d2693_l4
private theorem d2693_l3_ok : checkDesubChildren certSigmaS1Tbl h2681_st (A0.setP 0 2) 1 T 3 d2693_l3 = true := checkDesubChildren_cons_of d2696_ok d2693_l4_ok
private def d2697 : DesubTree := (DG 0 0)
private theorem d2697_ok : checkDesubTree certSigmaS1Tbl h2681_st ((A0.setP 0 2).setS 1 2) d2697 = true := rfl
private def d2693_l2 : List DesubTree := d2697 :: d2693_l3
private theorem d2693_l2_ok : checkDesubChildren certSigmaS1Tbl h2681_st (A0.setP 0 2) 1 T 2 d2693_l2 = true := checkDesubChildren_cons_of d2697_ok d2693_l3_ok
private def d2698 : DesubTree := (DG 0 0)
private theorem d2698_ok : checkDesubTree certSigmaS1Tbl h2681_st ((A0.setP 0 2).setS 1 1) d2698 = true := rfl
private def d2693_l1 : List DesubTree := d2698 :: d2693_l2
private theorem d2693_l1_ok : checkDesubChildren certSigmaS1Tbl h2681_st (A0.setP 0 2) 1 T 1 d2693_l1 = true := checkDesubChildren_cons_of d2698_ok d2693_l2_ok
private def d2699 : DesubTree := (DG 0 0)
private theorem d2699_ok : checkDesubTree certSigmaS1Tbl h2681_st ((A0.setP 0 2).setS 1 0) d2699 = true := rfl
private def d2693_l0 : List DesubTree := d2699 :: d2693_l1
private theorem d2693_l0_ok : checkDesubChildren certSigmaS1Tbl h2681_st (A0.setP 0 2) 1 T 0 d2693_l0 = true := checkDesubChildren_cons_of d2699_ok d2693_l1_ok
private def d2693 : DesubTree := BS 1 d2693_l0
private theorem d2693_ok : checkDesubTree certSigmaS1Tbl h2681_st (A0.setP 0 2) d2693 = true := checkDesubTree_branchS_of rfl d2693_l0_ok
private def d2682_l2 : List DesubTree := d2693 :: d2682_l3
private theorem d2682_l2_ok : checkDesubChildren certSigmaS1Tbl h2681_st A0 0 F 2 d2682_l2 = true := checkDesubChildren_cons_of d2693_ok d2682_l3_ok
private def d2700_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2700_tl_ok : checkDesubChildren certSigmaS1Tbl h2681_st (A0.setP 0 1) 1 T 4 d2700_tl = true := rfl
private def d2701 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2701_ok : checkDesubTree certSigmaS1Tbl h2681_st ((A0.setP 0 1).setS 1 3) d2701 = true := rfl
private def d2700_l3 : List DesubTree := d2701 :: d2700_tl
private theorem d2700_l3_ok : checkDesubChildren certSigmaS1Tbl h2681_st (A0.setP 0 1) 1 T 3 d2700_l3 = true := checkDesubChildren_cons_of d2701_ok d2700_tl_ok
private def d2702 : DesubTree := (DG 0 0)
private theorem d2702_ok : checkDesubTree certSigmaS1Tbl h2681_st ((A0.setP 0 1).setS 1 2) d2702 = true := rfl
private def d2700_l2 : List DesubTree := d2702 :: d2700_l3
private theorem d2700_l2_ok : checkDesubChildren certSigmaS1Tbl h2681_st (A0.setP 0 1) 1 T 2 d2700_l2 = true := checkDesubChildren_cons_of d2702_ok d2700_l3_ok
private def d2703 : DesubTree := (DG 0 0)
private theorem d2703_ok : checkDesubTree certSigmaS1Tbl h2681_st ((A0.setP 0 1).setS 1 1) d2703 = true := rfl
private def d2700_l1 : List DesubTree := d2703 :: d2700_l2
private theorem d2700_l1_ok : checkDesubChildren certSigmaS1Tbl h2681_st (A0.setP 0 1) 1 T 1 d2700_l1 = true := checkDesubChildren_cons_of d2703_ok d2700_l2_ok
private def d2704 : DesubTree := (DG 0 0)
private theorem d2704_ok : checkDesubTree certSigmaS1Tbl h2681_st ((A0.setP 0 1).setS 1 0) d2704 = true := rfl
private def d2700_l0 : List DesubTree := d2704 :: d2700_l1
private theorem d2700_l0_ok : checkDesubChildren certSigmaS1Tbl h2681_st (A0.setP 0 1) 1 T 0 d2700_l0 = true := checkDesubChildren_cons_of d2704_ok d2700_l1_ok
private def d2700 : DesubTree := BS 1 d2700_l0
private theorem d2700_ok : checkDesubTree certSigmaS1Tbl h2681_st (A0.setP 0 1) d2700 = true := checkDesubTree_branchS_of rfl d2700_l0_ok
private def d2682_l1 : List DesubTree := d2700 :: d2682_l2
private theorem d2682_l1_ok : checkDesubChildren certSigmaS1Tbl h2681_st A0 0 F 1 d2682_l1 = true := checkDesubChildren_cons_of d2700_ok d2682_l2_ok
private def d2705 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2705_ok : checkDesubTree certSigmaS1Tbl h2681_st (A0.setP 0 0) d2705 = true := rfl
private def d2682_l0 : List DesubTree := d2705 :: d2682_l1
private theorem d2682_l0_ok : checkDesubChildren certSigmaS1Tbl h2681_st A0 0 F 0 d2682_l0 = true := checkDesubChildren_cons_of d2705_ok d2682_l1_ok
private def d2682 : DesubTree := BP 0 d2682_l0
private theorem d2682_ok : checkDesubTree certSigmaS1Tbl h2681_st A0 d2682 = true := checkDesubTree_branchP_of rfl d2682_l0_ok
private def h2681 : HereWit := HD d2682
private theorem h2681_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,F,F,T,F,T,T] h2681 = true := checkHereWit_deadDesub_of (st' := h2681_st) rfl d2682_ok
private def h2707_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,F,T,T,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T,T,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,T,T,F]] [] [])] 7)
private def d2708_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d2708_tl_ok : checkDesubChildren certSigmaS1Tbl h2707_st A0 0 F 8 d2708_tl = true := rfl
private def d2709 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2709_ok : checkDesubTree certSigmaS1Tbl h2707_st (A0.setP 0 7) d2709 = true := rfl
private def d2708_l7 : List DesubTree := d2709 :: d2708_tl
private theorem d2708_l7_ok : checkDesubChildren certSigmaS1Tbl h2707_st A0 0 F 7 d2708_l7 = true := checkDesubChildren_cons_of d2709_ok d2708_tl_ok
private def d2710 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2710_ok : checkDesubTree certSigmaS1Tbl h2707_st (A0.setP 0 6) d2710 = true := rfl
private def d2708_l6 : List DesubTree := d2710 :: d2708_l7
private theorem d2708_l6_ok : checkDesubChildren certSigmaS1Tbl h2707_st A0 0 F 6 d2708_l6 = true := checkDesubChildren_cons_of d2710_ok d2708_l7_ok
private def d2711 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2711_ok : checkDesubTree certSigmaS1Tbl h2707_st (A0.setP 0 5) d2711 = true := rfl
private def d2708_l5 : List DesubTree := d2711 :: d2708_l6
private theorem d2708_l5_ok : checkDesubChildren certSigmaS1Tbl h2707_st A0 0 F 5 d2708_l5 = true := checkDesubChildren_cons_of d2711_ok d2708_l6_ok
private def d2712 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d2712_ok : checkDesubTree certSigmaS1Tbl h2707_st (A0.setP 0 4) d2712 = true := rfl
private def d2708_l4 : List DesubTree := d2712 :: d2708_l5
private theorem d2708_l4_ok : checkDesubChildren certSigmaS1Tbl h2707_st A0 0 F 4 d2708_l4 = true := checkDesubChildren_cons_of d2712_ok d2708_l5_ok
private def d2713_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2713_tl_ok : checkDesubChildren certSigmaS1Tbl h2707_st (A0.setP 0 3) 1 T 5 d2713_tl = true := rfl
private def d2714 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2714_ok : checkDesubTree certSigmaS1Tbl h2707_st ((A0.setP 0 3).setS 1 4) d2714 = true := rfl
private def d2713_l4 : List DesubTree := d2714 :: d2713_tl
private theorem d2713_l4_ok : checkDesubChildren certSigmaS1Tbl h2707_st (A0.setP 0 3) 1 T 4 d2713_l4 = true := checkDesubChildren_cons_of d2714_ok d2713_tl_ok
private def d2715 : DesubTree := (DG 0 0)
private theorem d2715_ok : checkDesubTree certSigmaS1Tbl h2707_st ((A0.setP 0 3).setS 1 3) d2715 = true := rfl
private def d2713_l3 : List DesubTree := d2715 :: d2713_l4
private theorem d2713_l3_ok : checkDesubChildren certSigmaS1Tbl h2707_st (A0.setP 0 3) 1 T 3 d2713_l3 = true := checkDesubChildren_cons_of d2715_ok d2713_l4_ok
private def d2716 : DesubTree := (DG 0 0)
private theorem d2716_ok : checkDesubTree certSigmaS1Tbl h2707_st ((A0.setP 0 3).setS 1 2) d2716 = true := rfl
private def d2713_l2 : List DesubTree := d2716 :: d2713_l3
private theorem d2713_l2_ok : checkDesubChildren certSigmaS1Tbl h2707_st (A0.setP 0 3) 1 T 2 d2713_l2 = true := checkDesubChildren_cons_of d2716_ok d2713_l3_ok
private def d2717 : DesubTree := (DG 0 0)
private theorem d2717_ok : checkDesubTree certSigmaS1Tbl h2707_st ((A0.setP 0 3).setS 1 1) d2717 = true := rfl
private def d2713_l1 : List DesubTree := d2717 :: d2713_l2
private theorem d2713_l1_ok : checkDesubChildren certSigmaS1Tbl h2707_st (A0.setP 0 3) 1 T 1 d2713_l1 = true := checkDesubChildren_cons_of d2717_ok d2713_l2_ok
private def d2718 : DesubTree := (DG 0 0)
private theorem d2718_ok : checkDesubTree certSigmaS1Tbl h2707_st ((A0.setP 0 3).setS 1 0) d2718 = true := rfl
private def d2713_l0 : List DesubTree := d2718 :: d2713_l1
private theorem d2713_l0_ok : checkDesubChildren certSigmaS1Tbl h2707_st (A0.setP 0 3) 1 T 0 d2713_l0 = true := checkDesubChildren_cons_of d2718_ok d2713_l1_ok
private def d2713 : DesubTree := BS 1 d2713_l0
private theorem d2713_ok : checkDesubTree certSigmaS1Tbl h2707_st (A0.setP 0 3) d2713 = true := checkDesubTree_branchS_of rfl d2713_l0_ok
private def d2708_l3 : List DesubTree := d2713 :: d2708_l4
private theorem d2708_l3_ok : checkDesubChildren certSigmaS1Tbl h2707_st A0 0 F 3 d2708_l3 = true := checkDesubChildren_cons_of d2713_ok d2708_l4_ok
private def d2719_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d2719_tl_ok : checkDesubChildren certSigmaS1Tbl h2707_st (A0.setP 0 2) 1 T 6 d2719_tl = true := rfl
private def d2720 : DesubTree := (DG 0 0)
private theorem d2720_ok : checkDesubTree certSigmaS1Tbl h2707_st ((A0.setP 0 2).setS 1 5) d2720 = true := rfl
private def d2719_l5 : List DesubTree := d2720 :: d2719_tl
private theorem d2719_l5_ok : checkDesubChildren certSigmaS1Tbl h2707_st (A0.setP 0 2) 1 T 5 d2719_l5 = true := checkDesubChildren_cons_of d2720_ok d2719_tl_ok
private def d2721 : DesubTree := (DG 0 0)
private theorem d2721_ok : checkDesubTree certSigmaS1Tbl h2707_st ((A0.setP 0 2).setS 1 4) d2721 = true := rfl
private def d2719_l4 : List DesubTree := d2721 :: d2719_l5
private theorem d2719_l4_ok : checkDesubChildren certSigmaS1Tbl h2707_st (A0.setP 0 2) 1 T 4 d2719_l4 = true := checkDesubChildren_cons_of d2721_ok d2719_l5_ok
private def d2722 : DesubTree := (DG 0 0)
private theorem d2722_ok : checkDesubTree certSigmaS1Tbl h2707_st ((A0.setP 0 2).setS 1 3) d2722 = true := rfl
private def d2719_l3 : List DesubTree := d2722 :: d2719_l4
private theorem d2719_l3_ok : checkDesubChildren certSigmaS1Tbl h2707_st (A0.setP 0 2) 1 T 3 d2719_l3 = true := checkDesubChildren_cons_of d2722_ok d2719_l4_ok
private def d2723 : DesubTree := (DG 0 0)
private theorem d2723_ok : checkDesubTree certSigmaS1Tbl h2707_st ((A0.setP 0 2).setS 1 2) d2723 = true := rfl
private def d2719_l2 : List DesubTree := d2723 :: d2719_l3
private theorem d2719_l2_ok : checkDesubChildren certSigmaS1Tbl h2707_st (A0.setP 0 2) 1 T 2 d2719_l2 = true := checkDesubChildren_cons_of d2723_ok d2719_l3_ok
private def d2724 : DesubTree := (DG 0 0)
private theorem d2724_ok : checkDesubTree certSigmaS1Tbl h2707_st ((A0.setP 0 2).setS 1 1) d2724 = true := rfl
private def d2719_l1 : List DesubTree := d2724 :: d2719_l2
private theorem d2719_l1_ok : checkDesubChildren certSigmaS1Tbl h2707_st (A0.setP 0 2) 1 T 1 d2719_l1 = true := checkDesubChildren_cons_of d2724_ok d2719_l2_ok
private def d2725 : DesubTree := (DG 0 0)
private theorem d2725_ok : checkDesubTree certSigmaS1Tbl h2707_st ((A0.setP 0 2).setS 1 0) d2725 = true := rfl
private def d2719_l0 : List DesubTree := d2725 :: d2719_l1
private theorem d2719_l0_ok : checkDesubChildren certSigmaS1Tbl h2707_st (A0.setP 0 2) 1 T 0 d2719_l0 = true := checkDesubChildren_cons_of d2725_ok d2719_l1_ok
private def d2719 : DesubTree := BS 1 d2719_l0
private theorem d2719_ok : checkDesubTree certSigmaS1Tbl h2707_st (A0.setP 0 2) d2719 = true := checkDesubTree_branchS_of rfl d2719_l0_ok
private def d2708_l2 : List DesubTree := d2719 :: d2708_l3
private theorem d2708_l2_ok : checkDesubChildren certSigmaS1Tbl h2707_st A0 0 F 2 d2708_l2 = true := checkDesubChildren_cons_of d2719_ok d2708_l3_ok
private def d2726_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2726_tl_ok : checkDesubChildren certSigmaS1Tbl h2707_st (A0.setP 0 1) 1 T 4 d2726_tl = true := rfl
private def d2727 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2727_ok : checkDesubTree certSigmaS1Tbl h2707_st ((A0.setP 0 1).setS 1 3) d2727 = true := rfl
private def d2726_l3 : List DesubTree := d2727 :: d2726_tl
private theorem d2726_l3_ok : checkDesubChildren certSigmaS1Tbl h2707_st (A0.setP 0 1) 1 T 3 d2726_l3 = true := checkDesubChildren_cons_of d2727_ok d2726_tl_ok
private def d2728 : DesubTree := (DG 0 0)
private theorem d2728_ok : checkDesubTree certSigmaS1Tbl h2707_st ((A0.setP 0 1).setS 1 2) d2728 = true := rfl
private def d2726_l2 : List DesubTree := d2728 :: d2726_l3
private theorem d2726_l2_ok : checkDesubChildren certSigmaS1Tbl h2707_st (A0.setP 0 1) 1 T 2 d2726_l2 = true := checkDesubChildren_cons_of d2728_ok d2726_l3_ok
private def d2729 : DesubTree := (DG 0 0)
private theorem d2729_ok : checkDesubTree certSigmaS1Tbl h2707_st ((A0.setP 0 1).setS 1 1) d2729 = true := rfl
private def d2726_l1 : List DesubTree := d2729 :: d2726_l2
private theorem d2726_l1_ok : checkDesubChildren certSigmaS1Tbl h2707_st (A0.setP 0 1) 1 T 1 d2726_l1 = true := checkDesubChildren_cons_of d2729_ok d2726_l2_ok
private def d2730 : DesubTree := (DG 0 0)
private theorem d2730_ok : checkDesubTree certSigmaS1Tbl h2707_st ((A0.setP 0 1).setS 1 0) d2730 = true := rfl
private def d2726_l0 : List DesubTree := d2730 :: d2726_l1
private theorem d2726_l0_ok : checkDesubChildren certSigmaS1Tbl h2707_st (A0.setP 0 1) 1 T 0 d2726_l0 = true := checkDesubChildren_cons_of d2730_ok d2726_l1_ok
private def d2726 : DesubTree := BS 1 d2726_l0
private theorem d2726_ok : checkDesubTree certSigmaS1Tbl h2707_st (A0.setP 0 1) d2726 = true := checkDesubTree_branchS_of rfl d2726_l0_ok
private def d2708_l1 : List DesubTree := d2726 :: d2708_l2
private theorem d2708_l1_ok : checkDesubChildren certSigmaS1Tbl h2707_st A0 0 F 1 d2708_l1 = true := checkDesubChildren_cons_of d2726_ok d2708_l2_ok
private def d2731 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2731_ok : checkDesubTree certSigmaS1Tbl h2707_st (A0.setP 0 0) d2731 = true := rfl
private def d2708_l0 : List DesubTree := d2731 :: d2708_l1
private theorem d2708_l0_ok : checkDesubChildren certSigmaS1Tbl h2707_st A0 0 F 0 d2708_l0 = true := checkDesubChildren_cons_of d2731_ok d2708_l1_ok
private def d2708 : DesubTree := BP 0 d2708_l0
private theorem d2708_ok : checkDesubTree certSigmaS1Tbl h2707_st A0 d2708 = true := checkDesubTree_branchP_of rfl d2708_l0_ok
private def h2707 : HereWit := HD d2708
private theorem h2707_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,F,F,T,F,T,T,F] h2707 = true := checkHereWit_deadDesub_of (st' := h2707_st) rfl d2708_ok
private def h2733_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,F,T,T,F,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F]] [] [])] 7)
private def d2734_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d2734_tl_ok : checkDesubChildren certSigmaS1Tbl h2733_st A0 0 F 8 d2734_tl = true := rfl
private def d2735 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2735_ok : checkDesubTree certSigmaS1Tbl h2733_st (A0.setP 0 7) d2735 = true := rfl
private def d2734_l7 : List DesubTree := d2735 :: d2734_tl
private theorem d2734_l7_ok : checkDesubChildren certSigmaS1Tbl h2733_st A0 0 F 7 d2734_l7 = true := checkDesubChildren_cons_of d2735_ok d2734_tl_ok
private def d2736 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2736_ok : checkDesubTree certSigmaS1Tbl h2733_st (A0.setP 0 6) d2736 = true := rfl
private def d2734_l6 : List DesubTree := d2736 :: d2734_l7
private theorem d2734_l6_ok : checkDesubChildren certSigmaS1Tbl h2733_st A0 0 F 6 d2734_l6 = true := checkDesubChildren_cons_of d2736_ok d2734_l7_ok
private def d2737 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2737_ok : checkDesubTree certSigmaS1Tbl h2733_st (A0.setP 0 5) d2737 = true := rfl
private def d2734_l5 : List DesubTree := d2737 :: d2734_l6
private theorem d2734_l5_ok : checkDesubChildren certSigmaS1Tbl h2733_st A0 0 F 5 d2734_l5 = true := checkDesubChildren_cons_of d2737_ok d2734_l6_ok
private def d2738 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d2738_ok : checkDesubTree certSigmaS1Tbl h2733_st (A0.setP 0 4) d2738 = true := rfl
private def d2734_l4 : List DesubTree := d2738 :: d2734_l5
private theorem d2734_l4_ok : checkDesubChildren certSigmaS1Tbl h2733_st A0 0 F 4 d2734_l4 = true := checkDesubChildren_cons_of d2738_ok d2734_l5_ok
private def d2739_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2739_tl_ok : checkDesubChildren certSigmaS1Tbl h2733_st (A0.setP 0 3) 1 T 5 d2739_tl = true := rfl
private def d2740 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2740_ok : checkDesubTree certSigmaS1Tbl h2733_st ((A0.setP 0 3).setS 1 4) d2740 = true := rfl
private def d2739_l4 : List DesubTree := d2740 :: d2739_tl
private theorem d2739_l4_ok : checkDesubChildren certSigmaS1Tbl h2733_st (A0.setP 0 3) 1 T 4 d2739_l4 = true := checkDesubChildren_cons_of d2740_ok d2739_tl_ok
private def d2741 : DesubTree := (DG 0 0)
private theorem d2741_ok : checkDesubTree certSigmaS1Tbl h2733_st ((A0.setP 0 3).setS 1 3) d2741 = true := rfl
private def d2739_l3 : List DesubTree := d2741 :: d2739_l4
private theorem d2739_l3_ok : checkDesubChildren certSigmaS1Tbl h2733_st (A0.setP 0 3) 1 T 3 d2739_l3 = true := checkDesubChildren_cons_of d2741_ok d2739_l4_ok
private def d2742 : DesubTree := (DG 0 0)
private theorem d2742_ok : checkDesubTree certSigmaS1Tbl h2733_st ((A0.setP 0 3).setS 1 2) d2742 = true := rfl
private def d2739_l2 : List DesubTree := d2742 :: d2739_l3
private theorem d2739_l2_ok : checkDesubChildren certSigmaS1Tbl h2733_st (A0.setP 0 3) 1 T 2 d2739_l2 = true := checkDesubChildren_cons_of d2742_ok d2739_l3_ok
private def d2743 : DesubTree := (DG 0 0)
private theorem d2743_ok : checkDesubTree certSigmaS1Tbl h2733_st ((A0.setP 0 3).setS 1 1) d2743 = true := rfl
private def d2739_l1 : List DesubTree := d2743 :: d2739_l2
private theorem d2739_l1_ok : checkDesubChildren certSigmaS1Tbl h2733_st (A0.setP 0 3) 1 T 1 d2739_l1 = true := checkDesubChildren_cons_of d2743_ok d2739_l2_ok
private def d2744 : DesubTree := (DG 0 0)
private theorem d2744_ok : checkDesubTree certSigmaS1Tbl h2733_st ((A0.setP 0 3).setS 1 0) d2744 = true := rfl
private def d2739_l0 : List DesubTree := d2744 :: d2739_l1
private theorem d2739_l0_ok : checkDesubChildren certSigmaS1Tbl h2733_st (A0.setP 0 3) 1 T 0 d2739_l0 = true := checkDesubChildren_cons_of d2744_ok d2739_l1_ok
private def d2739 : DesubTree := BS 1 d2739_l0
private theorem d2739_ok : checkDesubTree certSigmaS1Tbl h2733_st (A0.setP 0 3) d2739 = true := checkDesubTree_branchS_of rfl d2739_l0_ok
private def d2734_l3 : List DesubTree := d2739 :: d2734_l4
private theorem d2734_l3_ok : checkDesubChildren certSigmaS1Tbl h2733_st A0 0 F 3 d2734_l3 = true := checkDesubChildren_cons_of d2739_ok d2734_l4_ok
private def d2745_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d2745_tl_ok : checkDesubChildren certSigmaS1Tbl h2733_st (A0.setP 0 2) 1 T 6 d2745_tl = true := rfl
private def d2746 : DesubTree := (DG 0 0)
private theorem d2746_ok : checkDesubTree certSigmaS1Tbl h2733_st ((A0.setP 0 2).setS 1 5) d2746 = true := rfl
private def d2745_l5 : List DesubTree := d2746 :: d2745_tl
private theorem d2745_l5_ok : checkDesubChildren certSigmaS1Tbl h2733_st (A0.setP 0 2) 1 T 5 d2745_l5 = true := checkDesubChildren_cons_of d2746_ok d2745_tl_ok
private def d2747 : DesubTree := (DG 0 0)
private theorem d2747_ok : checkDesubTree certSigmaS1Tbl h2733_st ((A0.setP 0 2).setS 1 4) d2747 = true := rfl
private def d2745_l4 : List DesubTree := d2747 :: d2745_l5
private theorem d2745_l4_ok : checkDesubChildren certSigmaS1Tbl h2733_st (A0.setP 0 2) 1 T 4 d2745_l4 = true := checkDesubChildren_cons_of d2747_ok d2745_l5_ok
private def d2748 : DesubTree := (DG 0 0)
private theorem d2748_ok : checkDesubTree certSigmaS1Tbl h2733_st ((A0.setP 0 2).setS 1 3) d2748 = true := rfl
private def d2745_l3 : List DesubTree := d2748 :: d2745_l4
private theorem d2745_l3_ok : checkDesubChildren certSigmaS1Tbl h2733_st (A0.setP 0 2) 1 T 3 d2745_l3 = true := checkDesubChildren_cons_of d2748_ok d2745_l4_ok
private def d2749 : DesubTree := (DG 0 0)
private theorem d2749_ok : checkDesubTree certSigmaS1Tbl h2733_st ((A0.setP 0 2).setS 1 2) d2749 = true := rfl
private def d2745_l2 : List DesubTree := d2749 :: d2745_l3
private theorem d2745_l2_ok : checkDesubChildren certSigmaS1Tbl h2733_st (A0.setP 0 2) 1 T 2 d2745_l2 = true := checkDesubChildren_cons_of d2749_ok d2745_l3_ok
private def d2750 : DesubTree := (DG 0 0)
private theorem d2750_ok : checkDesubTree certSigmaS1Tbl h2733_st ((A0.setP 0 2).setS 1 1) d2750 = true := rfl
private def d2745_l1 : List DesubTree := d2750 :: d2745_l2
private theorem d2745_l1_ok : checkDesubChildren certSigmaS1Tbl h2733_st (A0.setP 0 2) 1 T 1 d2745_l1 = true := checkDesubChildren_cons_of d2750_ok d2745_l2_ok
private def d2751 : DesubTree := (DG 0 0)
private theorem d2751_ok : checkDesubTree certSigmaS1Tbl h2733_st ((A0.setP 0 2).setS 1 0) d2751 = true := rfl
private def d2745_l0 : List DesubTree := d2751 :: d2745_l1
private theorem d2745_l0_ok : checkDesubChildren certSigmaS1Tbl h2733_st (A0.setP 0 2) 1 T 0 d2745_l0 = true := checkDesubChildren_cons_of d2751_ok d2745_l1_ok
private def d2745 : DesubTree := BS 1 d2745_l0
private theorem d2745_ok : checkDesubTree certSigmaS1Tbl h2733_st (A0.setP 0 2) d2745 = true := checkDesubTree_branchS_of rfl d2745_l0_ok
private def d2734_l2 : List DesubTree := d2745 :: d2734_l3
private theorem d2734_l2_ok : checkDesubChildren certSigmaS1Tbl h2733_st A0 0 F 2 d2734_l2 = true := checkDesubChildren_cons_of d2745_ok d2734_l3_ok
private def d2752_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2752_tl_ok : checkDesubChildren certSigmaS1Tbl h2733_st (A0.setP 0 1) 1 T 4 d2752_tl = true := rfl
private def d2753 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2753_ok : checkDesubTree certSigmaS1Tbl h2733_st ((A0.setP 0 1).setS 1 3) d2753 = true := rfl
private def d2752_l3 : List DesubTree := d2753 :: d2752_tl
private theorem d2752_l3_ok : checkDesubChildren certSigmaS1Tbl h2733_st (A0.setP 0 1) 1 T 3 d2752_l3 = true := checkDesubChildren_cons_of d2753_ok d2752_tl_ok
private def d2754 : DesubTree := (DG 0 0)
private theorem d2754_ok : checkDesubTree certSigmaS1Tbl h2733_st ((A0.setP 0 1).setS 1 2) d2754 = true := rfl
private def d2752_l2 : List DesubTree := d2754 :: d2752_l3
private theorem d2752_l2_ok : checkDesubChildren certSigmaS1Tbl h2733_st (A0.setP 0 1) 1 T 2 d2752_l2 = true := checkDesubChildren_cons_of d2754_ok d2752_l3_ok
private def d2755 : DesubTree := (DG 0 0)
private theorem d2755_ok : checkDesubTree certSigmaS1Tbl h2733_st ((A0.setP 0 1).setS 1 1) d2755 = true := rfl
private def d2752_l1 : List DesubTree := d2755 :: d2752_l2
private theorem d2752_l1_ok : checkDesubChildren certSigmaS1Tbl h2733_st (A0.setP 0 1) 1 T 1 d2752_l1 = true := checkDesubChildren_cons_of d2755_ok d2752_l2_ok
private def d2756 : DesubTree := (DG 0 0)
private theorem d2756_ok : checkDesubTree certSigmaS1Tbl h2733_st ((A0.setP 0 1).setS 1 0) d2756 = true := rfl
private def d2752_l0 : List DesubTree := d2756 :: d2752_l1
private theorem d2752_l0_ok : checkDesubChildren certSigmaS1Tbl h2733_st (A0.setP 0 1) 1 T 0 d2752_l0 = true := checkDesubChildren_cons_of d2756_ok d2752_l1_ok
private def d2752 : DesubTree := BS 1 d2752_l0
private theorem d2752_ok : checkDesubTree certSigmaS1Tbl h2733_st (A0.setP 0 1) d2752 = true := checkDesubTree_branchS_of rfl d2752_l0_ok
private def d2734_l1 : List DesubTree := d2752 :: d2734_l2
private theorem d2734_l1_ok : checkDesubChildren certSigmaS1Tbl h2733_st A0 0 F 1 d2734_l1 = true := checkDesubChildren_cons_of d2752_ok d2734_l2_ok
private def d2757 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2757_ok : checkDesubTree certSigmaS1Tbl h2733_st (A0.setP 0 0) d2757 = true := rfl
private def d2734_l0 : List DesubTree := d2757 :: d2734_l1
private theorem d2734_l0_ok : checkDesubChildren certSigmaS1Tbl h2733_st A0 0 F 0 d2734_l0 = true := checkDesubChildren_cons_of d2757_ok d2734_l1_ok
private def d2734 : DesubTree := BP 0 d2734_l0
private theorem d2734_ok : checkDesubTree certSigmaS1Tbl h2733_st A0 d2734 = true := checkDesubTree_branchP_of rfl d2734_l0_ok
private def h2733 : HereWit := HD d2734
private theorem h2733_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,F,F,T,F,T,T,F,F] h2733 = true := checkHereWit_deadDesub_of (st' := h2733_st) rfl d2734_ok
private def t2758 : ShortTree := PF
private theorem t2758_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,F,T,T,F,F,F] t2758 = true := rfl
private def h2760_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T]] [] [])] 7)
private def d2761_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d2761_tl_ok : checkDesubChildren certSigmaS1Tbl h2760_st A0 0 F 8 d2761_tl = true := rfl
private def d2762 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2762_ok : checkDesubTree certSigmaS1Tbl h2760_st (A0.setP 0 7) d2762 = true := rfl
private def d2761_l7 : List DesubTree := d2762 :: d2761_tl
private theorem d2761_l7_ok : checkDesubChildren certSigmaS1Tbl h2760_st A0 0 F 7 d2761_l7 = true := checkDesubChildren_cons_of d2762_ok d2761_tl_ok
private def d2763 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2763_ok : checkDesubTree certSigmaS1Tbl h2760_st (A0.setP 0 6) d2763 = true := rfl
private def d2761_l6 : List DesubTree := d2763 :: d2761_l7
private theorem d2761_l6_ok : checkDesubChildren certSigmaS1Tbl h2760_st A0 0 F 6 d2761_l6 = true := checkDesubChildren_cons_of d2763_ok d2761_l7_ok
private def d2764 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2764_ok : checkDesubTree certSigmaS1Tbl h2760_st (A0.setP 0 5) d2764 = true := rfl
private def d2761_l5 : List DesubTree := d2764 :: d2761_l6
private theorem d2761_l5_ok : checkDesubChildren certSigmaS1Tbl h2760_st A0 0 F 5 d2761_l5 = true := checkDesubChildren_cons_of d2764_ok d2761_l6_ok
private def d2765 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d2765_ok : checkDesubTree certSigmaS1Tbl h2760_st (A0.setP 0 4) d2765 = true := rfl
private def d2761_l4 : List DesubTree := d2765 :: d2761_l5
private theorem d2761_l4_ok : checkDesubChildren certSigmaS1Tbl h2760_st A0 0 F 4 d2761_l4 = true := checkDesubChildren_cons_of d2765_ok d2761_l5_ok
private def d2766_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2766_tl_ok : checkDesubChildren certSigmaS1Tbl h2760_st (A0.setP 0 3) 1 T 5 d2766_tl = true := rfl
private def d2767 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2767_ok : checkDesubTree certSigmaS1Tbl h2760_st ((A0.setP 0 3).setS 1 4) d2767 = true := rfl
private def d2766_l4 : List DesubTree := d2767 :: d2766_tl
private theorem d2766_l4_ok : checkDesubChildren certSigmaS1Tbl h2760_st (A0.setP 0 3) 1 T 4 d2766_l4 = true := checkDesubChildren_cons_of d2767_ok d2766_tl_ok
private def d2768 : DesubTree := (DG 0 0)
private theorem d2768_ok : checkDesubTree certSigmaS1Tbl h2760_st ((A0.setP 0 3).setS 1 3) d2768 = true := rfl
private def d2766_l3 : List DesubTree := d2768 :: d2766_l4
private theorem d2766_l3_ok : checkDesubChildren certSigmaS1Tbl h2760_st (A0.setP 0 3) 1 T 3 d2766_l3 = true := checkDesubChildren_cons_of d2768_ok d2766_l4_ok
private def d2769 : DesubTree := (DG 0 0)
private theorem d2769_ok : checkDesubTree certSigmaS1Tbl h2760_st ((A0.setP 0 3).setS 1 2) d2769 = true := rfl
private def d2766_l2 : List DesubTree := d2769 :: d2766_l3
private theorem d2766_l2_ok : checkDesubChildren certSigmaS1Tbl h2760_st (A0.setP 0 3) 1 T 2 d2766_l2 = true := checkDesubChildren_cons_of d2769_ok d2766_l3_ok
private def d2770 : DesubTree := (DG 0 0)
private theorem d2770_ok : checkDesubTree certSigmaS1Tbl h2760_st ((A0.setP 0 3).setS 1 1) d2770 = true := rfl
private def d2766_l1 : List DesubTree := d2770 :: d2766_l2
private theorem d2766_l1_ok : checkDesubChildren certSigmaS1Tbl h2760_st (A0.setP 0 3) 1 T 1 d2766_l1 = true := checkDesubChildren_cons_of d2770_ok d2766_l2_ok
private def d2771 : DesubTree := (DG 0 0)
private theorem d2771_ok : checkDesubTree certSigmaS1Tbl h2760_st ((A0.setP 0 3).setS 1 0) d2771 = true := rfl
private def d2766_l0 : List DesubTree := d2771 :: d2766_l1
private theorem d2766_l0_ok : checkDesubChildren certSigmaS1Tbl h2760_st (A0.setP 0 3) 1 T 0 d2766_l0 = true := checkDesubChildren_cons_of d2771_ok d2766_l1_ok
private def d2766 : DesubTree := BS 1 d2766_l0
private theorem d2766_ok : checkDesubTree certSigmaS1Tbl h2760_st (A0.setP 0 3) d2766 = true := checkDesubTree_branchS_of rfl d2766_l0_ok
private def d2761_l3 : List DesubTree := d2766 :: d2761_l4
private theorem d2761_l3_ok : checkDesubChildren certSigmaS1Tbl h2760_st A0 0 F 3 d2761_l3 = true := checkDesubChildren_cons_of d2766_ok d2761_l4_ok
private def d2772_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d2772_tl_ok : checkDesubChildren certSigmaS1Tbl h2760_st (A0.setP 0 2) 1 T 6 d2772_tl = true := rfl
private def d2773 : DesubTree := (DG 0 0)
private theorem d2773_ok : checkDesubTree certSigmaS1Tbl h2760_st ((A0.setP 0 2).setS 1 5) d2773 = true := rfl
private def d2772_l5 : List DesubTree := d2773 :: d2772_tl
private theorem d2772_l5_ok : checkDesubChildren certSigmaS1Tbl h2760_st (A0.setP 0 2) 1 T 5 d2772_l5 = true := checkDesubChildren_cons_of d2773_ok d2772_tl_ok
private def d2774 : DesubTree := (DG 0 0)
private theorem d2774_ok : checkDesubTree certSigmaS1Tbl h2760_st ((A0.setP 0 2).setS 1 4) d2774 = true := rfl
private def d2772_l4 : List DesubTree := d2774 :: d2772_l5
private theorem d2772_l4_ok : checkDesubChildren certSigmaS1Tbl h2760_st (A0.setP 0 2) 1 T 4 d2772_l4 = true := checkDesubChildren_cons_of d2774_ok d2772_l5_ok
private def d2775 : DesubTree := (DG 0 0)
private theorem d2775_ok : checkDesubTree certSigmaS1Tbl h2760_st ((A0.setP 0 2).setS 1 3) d2775 = true := rfl
private def d2772_l3 : List DesubTree := d2775 :: d2772_l4
private theorem d2772_l3_ok : checkDesubChildren certSigmaS1Tbl h2760_st (A0.setP 0 2) 1 T 3 d2772_l3 = true := checkDesubChildren_cons_of d2775_ok d2772_l4_ok
private def d2776 : DesubTree := (DG 0 0)
private theorem d2776_ok : checkDesubTree certSigmaS1Tbl h2760_st ((A0.setP 0 2).setS 1 2) d2776 = true := rfl
private def d2772_l2 : List DesubTree := d2776 :: d2772_l3
private theorem d2772_l2_ok : checkDesubChildren certSigmaS1Tbl h2760_st (A0.setP 0 2) 1 T 2 d2772_l2 = true := checkDesubChildren_cons_of d2776_ok d2772_l3_ok
private def d2777 : DesubTree := (DG 0 0)
private theorem d2777_ok : checkDesubTree certSigmaS1Tbl h2760_st ((A0.setP 0 2).setS 1 1) d2777 = true := rfl
private def d2772_l1 : List DesubTree := d2777 :: d2772_l2
private theorem d2772_l1_ok : checkDesubChildren certSigmaS1Tbl h2760_st (A0.setP 0 2) 1 T 1 d2772_l1 = true := checkDesubChildren_cons_of d2777_ok d2772_l2_ok
private def d2778 : DesubTree := (DG 0 0)
private theorem d2778_ok : checkDesubTree certSigmaS1Tbl h2760_st ((A0.setP 0 2).setS 1 0) d2778 = true := rfl
private def d2772_l0 : List DesubTree := d2778 :: d2772_l1
private theorem d2772_l0_ok : checkDesubChildren certSigmaS1Tbl h2760_st (A0.setP 0 2) 1 T 0 d2772_l0 = true := checkDesubChildren_cons_of d2778_ok d2772_l1_ok
private def d2772 : DesubTree := BS 1 d2772_l0
private theorem d2772_ok : checkDesubTree certSigmaS1Tbl h2760_st (A0.setP 0 2) d2772 = true := checkDesubTree_branchS_of rfl d2772_l0_ok
private def d2761_l2 : List DesubTree := d2772 :: d2761_l3
private theorem d2761_l2_ok : checkDesubChildren certSigmaS1Tbl h2760_st A0 0 F 2 d2761_l2 = true := checkDesubChildren_cons_of d2772_ok d2761_l3_ok
private def d2779_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2779_tl_ok : checkDesubChildren certSigmaS1Tbl h2760_st (A0.setP 0 1) 1 T 4 d2779_tl = true := rfl
private def d2780 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2780_ok : checkDesubTree certSigmaS1Tbl h2760_st ((A0.setP 0 1).setS 1 3) d2780 = true := rfl
private def d2779_l3 : List DesubTree := d2780 :: d2779_tl
private theorem d2779_l3_ok : checkDesubChildren certSigmaS1Tbl h2760_st (A0.setP 0 1) 1 T 3 d2779_l3 = true := checkDesubChildren_cons_of d2780_ok d2779_tl_ok
private def d2781 : DesubTree := (DG 0 0)
private theorem d2781_ok : checkDesubTree certSigmaS1Tbl h2760_st ((A0.setP 0 1).setS 1 2) d2781 = true := rfl
private def d2779_l2 : List DesubTree := d2781 :: d2779_l3
private theorem d2779_l2_ok : checkDesubChildren certSigmaS1Tbl h2760_st (A0.setP 0 1) 1 T 2 d2779_l2 = true := checkDesubChildren_cons_of d2781_ok d2779_l3_ok
private def d2782 : DesubTree := (DG 0 0)
private theorem d2782_ok : checkDesubTree certSigmaS1Tbl h2760_st ((A0.setP 0 1).setS 1 1) d2782 = true := rfl
private def d2779_l1 : List DesubTree := d2782 :: d2779_l2
private theorem d2779_l1_ok : checkDesubChildren certSigmaS1Tbl h2760_st (A0.setP 0 1) 1 T 1 d2779_l1 = true := checkDesubChildren_cons_of d2782_ok d2779_l2_ok
private def d2783 : DesubTree := (DG 0 0)
private theorem d2783_ok : checkDesubTree certSigmaS1Tbl h2760_st ((A0.setP 0 1).setS 1 0) d2783 = true := rfl
private def d2779_l0 : List DesubTree := d2783 :: d2779_l1
private theorem d2779_l0_ok : checkDesubChildren certSigmaS1Tbl h2760_st (A0.setP 0 1) 1 T 0 d2779_l0 = true := checkDesubChildren_cons_of d2783_ok d2779_l1_ok
private def d2779 : DesubTree := BS 1 d2779_l0
private theorem d2779_ok : checkDesubTree certSigmaS1Tbl h2760_st (A0.setP 0 1) d2779 = true := checkDesubTree_branchS_of rfl d2779_l0_ok
private def d2761_l1 : List DesubTree := d2779 :: d2761_l2
private theorem d2761_l1_ok : checkDesubChildren certSigmaS1Tbl h2760_st A0 0 F 1 d2761_l1 = true := checkDesubChildren_cons_of d2779_ok d2761_l2_ok
private def d2784 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2784_ok : checkDesubTree certSigmaS1Tbl h2760_st (A0.setP 0 0) d2784 = true := rfl
private def d2761_l0 : List DesubTree := d2784 :: d2761_l1
private theorem d2761_l0_ok : checkDesubChildren certSigmaS1Tbl h2760_st A0 0 F 0 d2761_l0 = true := checkDesubChildren_cons_of d2784_ok d2761_l1_ok
private def d2761 : DesubTree := BP 0 d2761_l0
private theorem d2761_ok : checkDesubTree certSigmaS1Tbl h2760_st A0 d2761 = true := checkDesubTree_branchP_of rfl d2761_l0_ok
private def h2760 : HereWit := HD d2761
private theorem h2760_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,F,F,T,F,T,T,F,F,T] h2760 = true := checkHereWit_deadDesub_of (st' := h2760_st) rfl d2761_ok
private def h2786_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,F]] [] [])] 7)
private def d2787_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d2787_tl_ok : checkDesubChildren certSigmaS1Tbl h2786_st A0 0 F 8 d2787_tl = true := rfl
private def d2788 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2788_ok : checkDesubTree certSigmaS1Tbl h2786_st (A0.setP 0 7) d2788 = true := rfl
private def d2787_l7 : List DesubTree := d2788 :: d2787_tl
private theorem d2787_l7_ok : checkDesubChildren certSigmaS1Tbl h2786_st A0 0 F 7 d2787_l7 = true := checkDesubChildren_cons_of d2788_ok d2787_tl_ok
private def d2789 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2789_ok : checkDesubTree certSigmaS1Tbl h2786_st (A0.setP 0 6) d2789 = true := rfl
private def d2787_l6 : List DesubTree := d2789 :: d2787_l7
private theorem d2787_l6_ok : checkDesubChildren certSigmaS1Tbl h2786_st A0 0 F 6 d2787_l6 = true := checkDesubChildren_cons_of d2789_ok d2787_l7_ok
private def d2790 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2790_ok : checkDesubTree certSigmaS1Tbl h2786_st (A0.setP 0 5) d2790 = true := rfl
private def d2787_l5 : List DesubTree := d2790 :: d2787_l6
private theorem d2787_l5_ok : checkDesubChildren certSigmaS1Tbl h2786_st A0 0 F 5 d2787_l5 = true := checkDesubChildren_cons_of d2790_ok d2787_l6_ok
private def d2791 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d2791_ok : checkDesubTree certSigmaS1Tbl h2786_st (A0.setP 0 4) d2791 = true := rfl
private def d2787_l4 : List DesubTree := d2791 :: d2787_l5
private theorem d2787_l4_ok : checkDesubChildren certSigmaS1Tbl h2786_st A0 0 F 4 d2787_l4 = true := checkDesubChildren_cons_of d2791_ok d2787_l5_ok
private def d2792_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2792_tl_ok : checkDesubChildren certSigmaS1Tbl h2786_st (A0.setP 0 3) 1 T 5 d2792_tl = true := rfl
private def d2793 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2793_ok : checkDesubTree certSigmaS1Tbl h2786_st ((A0.setP 0 3).setS 1 4) d2793 = true := rfl
private def d2792_l4 : List DesubTree := d2793 :: d2792_tl
private theorem d2792_l4_ok : checkDesubChildren certSigmaS1Tbl h2786_st (A0.setP 0 3) 1 T 4 d2792_l4 = true := checkDesubChildren_cons_of d2793_ok d2792_tl_ok
private def d2794 : DesubTree := (DG 0 0)
private theorem d2794_ok : checkDesubTree certSigmaS1Tbl h2786_st ((A0.setP 0 3).setS 1 3) d2794 = true := rfl
private def d2792_l3 : List DesubTree := d2794 :: d2792_l4
private theorem d2792_l3_ok : checkDesubChildren certSigmaS1Tbl h2786_st (A0.setP 0 3) 1 T 3 d2792_l3 = true := checkDesubChildren_cons_of d2794_ok d2792_l4_ok
private def d2795 : DesubTree := (DG 0 0)
private theorem d2795_ok : checkDesubTree certSigmaS1Tbl h2786_st ((A0.setP 0 3).setS 1 2) d2795 = true := rfl
private def d2792_l2 : List DesubTree := d2795 :: d2792_l3
private theorem d2792_l2_ok : checkDesubChildren certSigmaS1Tbl h2786_st (A0.setP 0 3) 1 T 2 d2792_l2 = true := checkDesubChildren_cons_of d2795_ok d2792_l3_ok
private def d2796 : DesubTree := (DG 0 0)
private theorem d2796_ok : checkDesubTree certSigmaS1Tbl h2786_st ((A0.setP 0 3).setS 1 1) d2796 = true := rfl
private def d2792_l1 : List DesubTree := d2796 :: d2792_l2
private theorem d2792_l1_ok : checkDesubChildren certSigmaS1Tbl h2786_st (A0.setP 0 3) 1 T 1 d2792_l1 = true := checkDesubChildren_cons_of d2796_ok d2792_l2_ok
private def d2797 : DesubTree := (DG 0 0)
private theorem d2797_ok : checkDesubTree certSigmaS1Tbl h2786_st ((A0.setP 0 3).setS 1 0) d2797 = true := rfl
private def d2792_l0 : List DesubTree := d2797 :: d2792_l1
private theorem d2792_l0_ok : checkDesubChildren certSigmaS1Tbl h2786_st (A0.setP 0 3) 1 T 0 d2792_l0 = true := checkDesubChildren_cons_of d2797_ok d2792_l1_ok
private def d2792 : DesubTree := BS 1 d2792_l0
private theorem d2792_ok : checkDesubTree certSigmaS1Tbl h2786_st (A0.setP 0 3) d2792 = true := checkDesubTree_branchS_of rfl d2792_l0_ok
private def d2787_l3 : List DesubTree := d2792 :: d2787_l4
private theorem d2787_l3_ok : checkDesubChildren certSigmaS1Tbl h2786_st A0 0 F 3 d2787_l3 = true := checkDesubChildren_cons_of d2792_ok d2787_l4_ok
private def d2798_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d2798_tl_ok : checkDesubChildren certSigmaS1Tbl h2786_st (A0.setP 0 2) 1 T 6 d2798_tl = true := rfl
private def d2799 : DesubTree := (DG 0 0)
private theorem d2799_ok : checkDesubTree certSigmaS1Tbl h2786_st ((A0.setP 0 2).setS 1 5) d2799 = true := rfl
private def d2798_l5 : List DesubTree := d2799 :: d2798_tl
private theorem d2798_l5_ok : checkDesubChildren certSigmaS1Tbl h2786_st (A0.setP 0 2) 1 T 5 d2798_l5 = true := checkDesubChildren_cons_of d2799_ok d2798_tl_ok
private def d2800 : DesubTree := (DG 0 0)
private theorem d2800_ok : checkDesubTree certSigmaS1Tbl h2786_st ((A0.setP 0 2).setS 1 4) d2800 = true := rfl
private def d2798_l4 : List DesubTree := d2800 :: d2798_l5
private theorem d2798_l4_ok : checkDesubChildren certSigmaS1Tbl h2786_st (A0.setP 0 2) 1 T 4 d2798_l4 = true := checkDesubChildren_cons_of d2800_ok d2798_l5_ok
private def d2801 : DesubTree := (DG 0 0)
private theorem d2801_ok : checkDesubTree certSigmaS1Tbl h2786_st ((A0.setP 0 2).setS 1 3) d2801 = true := rfl
private def d2798_l3 : List DesubTree := d2801 :: d2798_l4
private theorem d2798_l3_ok : checkDesubChildren certSigmaS1Tbl h2786_st (A0.setP 0 2) 1 T 3 d2798_l3 = true := checkDesubChildren_cons_of d2801_ok d2798_l4_ok
private def d2802 : DesubTree := (DG 0 0)
private theorem d2802_ok : checkDesubTree certSigmaS1Tbl h2786_st ((A0.setP 0 2).setS 1 2) d2802 = true := rfl
private def d2798_l2 : List DesubTree := d2802 :: d2798_l3
private theorem d2798_l2_ok : checkDesubChildren certSigmaS1Tbl h2786_st (A0.setP 0 2) 1 T 2 d2798_l2 = true := checkDesubChildren_cons_of d2802_ok d2798_l3_ok
private def d2803 : DesubTree := (DG 0 0)
private theorem d2803_ok : checkDesubTree certSigmaS1Tbl h2786_st ((A0.setP 0 2).setS 1 1) d2803 = true := rfl
private def d2798_l1 : List DesubTree := d2803 :: d2798_l2
private theorem d2798_l1_ok : checkDesubChildren certSigmaS1Tbl h2786_st (A0.setP 0 2) 1 T 1 d2798_l1 = true := checkDesubChildren_cons_of d2803_ok d2798_l2_ok
private def d2804 : DesubTree := (DG 0 0)
private theorem d2804_ok : checkDesubTree certSigmaS1Tbl h2786_st ((A0.setP 0 2).setS 1 0) d2804 = true := rfl
private def d2798_l0 : List DesubTree := d2804 :: d2798_l1
private theorem d2798_l0_ok : checkDesubChildren certSigmaS1Tbl h2786_st (A0.setP 0 2) 1 T 0 d2798_l0 = true := checkDesubChildren_cons_of d2804_ok d2798_l1_ok
private def d2798 : DesubTree := BS 1 d2798_l0
private theorem d2798_ok : checkDesubTree certSigmaS1Tbl h2786_st (A0.setP 0 2) d2798 = true := checkDesubTree_branchS_of rfl d2798_l0_ok
private def d2787_l2 : List DesubTree := d2798 :: d2787_l3
private theorem d2787_l2_ok : checkDesubChildren certSigmaS1Tbl h2786_st A0 0 F 2 d2787_l2 = true := checkDesubChildren_cons_of d2798_ok d2787_l3_ok
private def d2805_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2805_tl_ok : checkDesubChildren certSigmaS1Tbl h2786_st (A0.setP 0 1) 1 T 4 d2805_tl = true := rfl
private def d2806 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2806_ok : checkDesubTree certSigmaS1Tbl h2786_st ((A0.setP 0 1).setS 1 3) d2806 = true := rfl
private def d2805_l3 : List DesubTree := d2806 :: d2805_tl
private theorem d2805_l3_ok : checkDesubChildren certSigmaS1Tbl h2786_st (A0.setP 0 1) 1 T 3 d2805_l3 = true := checkDesubChildren_cons_of d2806_ok d2805_tl_ok
private def d2807 : DesubTree := (DG 0 0)
private theorem d2807_ok : checkDesubTree certSigmaS1Tbl h2786_st ((A0.setP 0 1).setS 1 2) d2807 = true := rfl
private def d2805_l2 : List DesubTree := d2807 :: d2805_l3
private theorem d2805_l2_ok : checkDesubChildren certSigmaS1Tbl h2786_st (A0.setP 0 1) 1 T 2 d2805_l2 = true := checkDesubChildren_cons_of d2807_ok d2805_l3_ok
private def d2808 : DesubTree := (DG 0 0)
private theorem d2808_ok : checkDesubTree certSigmaS1Tbl h2786_st ((A0.setP 0 1).setS 1 1) d2808 = true := rfl
private def d2805_l1 : List DesubTree := d2808 :: d2805_l2
private theorem d2805_l1_ok : checkDesubChildren certSigmaS1Tbl h2786_st (A0.setP 0 1) 1 T 1 d2805_l1 = true := checkDesubChildren_cons_of d2808_ok d2805_l2_ok
private def d2809 : DesubTree := (DG 0 0)
private theorem d2809_ok : checkDesubTree certSigmaS1Tbl h2786_st ((A0.setP 0 1).setS 1 0) d2809 = true := rfl
private def d2805_l0 : List DesubTree := d2809 :: d2805_l1
private theorem d2805_l0_ok : checkDesubChildren certSigmaS1Tbl h2786_st (A0.setP 0 1) 1 T 0 d2805_l0 = true := checkDesubChildren_cons_of d2809_ok d2805_l1_ok
private def d2805 : DesubTree := BS 1 d2805_l0
private theorem d2805_ok : checkDesubTree certSigmaS1Tbl h2786_st (A0.setP 0 1) d2805 = true := checkDesubTree_branchS_of rfl d2805_l0_ok
private def d2787_l1 : List DesubTree := d2805 :: d2787_l2
private theorem d2787_l1_ok : checkDesubChildren certSigmaS1Tbl h2786_st A0 0 F 1 d2787_l1 = true := checkDesubChildren_cons_of d2805_ok d2787_l2_ok
private def d2810 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2810_ok : checkDesubTree certSigmaS1Tbl h2786_st (A0.setP 0 0) d2810 = true := rfl
private def d2787_l0 : List DesubTree := d2810 :: d2787_l1
private theorem d2787_l0_ok : checkDesubChildren certSigmaS1Tbl h2786_st A0 0 F 0 d2787_l0 = true := checkDesubChildren_cons_of d2810_ok d2787_l1_ok
private def d2787 : DesubTree := BP 0 d2787_l0
private theorem d2787_ok : checkDesubTree certSigmaS1Tbl h2786_st A0 d2787 = true := checkDesubTree_branchP_of rfl d2787_l0_ok
private def h2786 : HereWit := HD d2787
private theorem h2786_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,F,F,T,F,T,T,F,F,T,F] h2786 = true := checkHereWit_deadDesub_of (st' := h2786_st) rfl d2787_ok
private def t2811 : ShortTree := PF
private theorem t2811_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,F,T,T,F,F,T,F,F] t2811 = true := rfl
private def t2812 : ShortTree := (SL (HS (SW 546 0 1 2 0 [2,0,1,3,5,4,6,7,8])))
private theorem t2812_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,F,T,T,F,F,T,F,T] t2812 = true := rfl
private def t2785 : ShortTree := SN (some h2786) t2811 t2812
private theorem t2785_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,F,T,T,F,F,T,F] t2785 = true := checkShortTree_node_of h2786_ok t2811_ok t2812_ok
private def h2814_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,T]] [] [])] 7)
private def d2815_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d2815_tl_ok : checkDesubChildren certSigmaS1Tbl h2814_st A0 0 F 8 d2815_tl = true := rfl
private def d2816 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2816_ok : checkDesubTree certSigmaS1Tbl h2814_st (A0.setP 0 7) d2816 = true := rfl
private def d2815_l7 : List DesubTree := d2816 :: d2815_tl
private theorem d2815_l7_ok : checkDesubChildren certSigmaS1Tbl h2814_st A0 0 F 7 d2815_l7 = true := checkDesubChildren_cons_of d2816_ok d2815_tl_ok
private def d2817 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2817_ok : checkDesubTree certSigmaS1Tbl h2814_st (A0.setP 0 6) d2817 = true := rfl
private def d2815_l6 : List DesubTree := d2817 :: d2815_l7
private theorem d2815_l6_ok : checkDesubChildren certSigmaS1Tbl h2814_st A0 0 F 6 d2815_l6 = true := checkDesubChildren_cons_of d2817_ok d2815_l7_ok
private def d2818 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2818_ok : checkDesubTree certSigmaS1Tbl h2814_st (A0.setP 0 5) d2818 = true := rfl
private def d2815_l5 : List DesubTree := d2818 :: d2815_l6
private theorem d2815_l5_ok : checkDesubChildren certSigmaS1Tbl h2814_st A0 0 F 5 d2815_l5 = true := checkDesubChildren_cons_of d2818_ok d2815_l6_ok
private def d2819 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d2819_ok : checkDesubTree certSigmaS1Tbl h2814_st (A0.setP 0 4) d2819 = true := rfl
private def d2815_l4 : List DesubTree := d2819 :: d2815_l5
private theorem d2815_l4_ok : checkDesubChildren certSigmaS1Tbl h2814_st A0 0 F 4 d2815_l4 = true := checkDesubChildren_cons_of d2819_ok d2815_l5_ok
private def d2820_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2820_tl_ok : checkDesubChildren certSigmaS1Tbl h2814_st (A0.setP 0 3) 1 T 5 d2820_tl = true := rfl
private def d2821 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2821_ok : checkDesubTree certSigmaS1Tbl h2814_st ((A0.setP 0 3).setS 1 4) d2821 = true := rfl
private def d2820_l4 : List DesubTree := d2821 :: d2820_tl
private theorem d2820_l4_ok : checkDesubChildren certSigmaS1Tbl h2814_st (A0.setP 0 3) 1 T 4 d2820_l4 = true := checkDesubChildren_cons_of d2821_ok d2820_tl_ok
private def d2822 : DesubTree := (DG 0 0)
private theorem d2822_ok : checkDesubTree certSigmaS1Tbl h2814_st ((A0.setP 0 3).setS 1 3) d2822 = true := rfl
private def d2820_l3 : List DesubTree := d2822 :: d2820_l4
private theorem d2820_l3_ok : checkDesubChildren certSigmaS1Tbl h2814_st (A0.setP 0 3) 1 T 3 d2820_l3 = true := checkDesubChildren_cons_of d2822_ok d2820_l4_ok
private def d2823 : DesubTree := (DG 0 0)
private theorem d2823_ok : checkDesubTree certSigmaS1Tbl h2814_st ((A0.setP 0 3).setS 1 2) d2823 = true := rfl
private def d2820_l2 : List DesubTree := d2823 :: d2820_l3
private theorem d2820_l2_ok : checkDesubChildren certSigmaS1Tbl h2814_st (A0.setP 0 3) 1 T 2 d2820_l2 = true := checkDesubChildren_cons_of d2823_ok d2820_l3_ok
private def d2824 : DesubTree := (DG 0 0)
private theorem d2824_ok : checkDesubTree certSigmaS1Tbl h2814_st ((A0.setP 0 3).setS 1 1) d2824 = true := rfl
private def d2820_l1 : List DesubTree := d2824 :: d2820_l2
private theorem d2820_l1_ok : checkDesubChildren certSigmaS1Tbl h2814_st (A0.setP 0 3) 1 T 1 d2820_l1 = true := checkDesubChildren_cons_of d2824_ok d2820_l2_ok
private def d2825 : DesubTree := (DG 0 0)
private theorem d2825_ok : checkDesubTree certSigmaS1Tbl h2814_st ((A0.setP 0 3).setS 1 0) d2825 = true := rfl
private def d2820_l0 : List DesubTree := d2825 :: d2820_l1
private theorem d2820_l0_ok : checkDesubChildren certSigmaS1Tbl h2814_st (A0.setP 0 3) 1 T 0 d2820_l0 = true := checkDesubChildren_cons_of d2825_ok d2820_l1_ok
private def d2820 : DesubTree := BS 1 d2820_l0
private theorem d2820_ok : checkDesubTree certSigmaS1Tbl h2814_st (A0.setP 0 3) d2820 = true := checkDesubTree_branchS_of rfl d2820_l0_ok
private def d2815_l3 : List DesubTree := d2820 :: d2815_l4
private theorem d2815_l3_ok : checkDesubChildren certSigmaS1Tbl h2814_st A0 0 F 3 d2815_l3 = true := checkDesubChildren_cons_of d2820_ok d2815_l4_ok
private def d2826_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d2826_tl_ok : checkDesubChildren certSigmaS1Tbl h2814_st (A0.setP 0 2) 1 T 6 d2826_tl = true := rfl
private def d2827 : DesubTree := (DG 0 0)
private theorem d2827_ok : checkDesubTree certSigmaS1Tbl h2814_st ((A0.setP 0 2).setS 1 5) d2827 = true := rfl
private def d2826_l5 : List DesubTree := d2827 :: d2826_tl
private theorem d2826_l5_ok : checkDesubChildren certSigmaS1Tbl h2814_st (A0.setP 0 2) 1 T 5 d2826_l5 = true := checkDesubChildren_cons_of d2827_ok d2826_tl_ok
private def d2828 : DesubTree := (DG 0 0)
private theorem d2828_ok : checkDesubTree certSigmaS1Tbl h2814_st ((A0.setP 0 2).setS 1 4) d2828 = true := rfl
private def d2826_l4 : List DesubTree := d2828 :: d2826_l5
private theorem d2826_l4_ok : checkDesubChildren certSigmaS1Tbl h2814_st (A0.setP 0 2) 1 T 4 d2826_l4 = true := checkDesubChildren_cons_of d2828_ok d2826_l5_ok
private def d2829 : DesubTree := (DG 0 0)
private theorem d2829_ok : checkDesubTree certSigmaS1Tbl h2814_st ((A0.setP 0 2).setS 1 3) d2829 = true := rfl
private def d2826_l3 : List DesubTree := d2829 :: d2826_l4
private theorem d2826_l3_ok : checkDesubChildren certSigmaS1Tbl h2814_st (A0.setP 0 2) 1 T 3 d2826_l3 = true := checkDesubChildren_cons_of d2829_ok d2826_l4_ok
private def d2830 : DesubTree := (DG 0 0)
private theorem d2830_ok : checkDesubTree certSigmaS1Tbl h2814_st ((A0.setP 0 2).setS 1 2) d2830 = true := rfl
private def d2826_l2 : List DesubTree := d2830 :: d2826_l3
private theorem d2826_l2_ok : checkDesubChildren certSigmaS1Tbl h2814_st (A0.setP 0 2) 1 T 2 d2826_l2 = true := checkDesubChildren_cons_of d2830_ok d2826_l3_ok
private def d2831 : DesubTree := (DG 0 0)
private theorem d2831_ok : checkDesubTree certSigmaS1Tbl h2814_st ((A0.setP 0 2).setS 1 1) d2831 = true := rfl
private def d2826_l1 : List DesubTree := d2831 :: d2826_l2
private theorem d2826_l1_ok : checkDesubChildren certSigmaS1Tbl h2814_st (A0.setP 0 2) 1 T 1 d2826_l1 = true := checkDesubChildren_cons_of d2831_ok d2826_l2_ok
private def d2832 : DesubTree := (DG 0 0)
private theorem d2832_ok : checkDesubTree certSigmaS1Tbl h2814_st ((A0.setP 0 2).setS 1 0) d2832 = true := rfl
private def d2826_l0 : List DesubTree := d2832 :: d2826_l1
private theorem d2826_l0_ok : checkDesubChildren certSigmaS1Tbl h2814_st (A0.setP 0 2) 1 T 0 d2826_l0 = true := checkDesubChildren_cons_of d2832_ok d2826_l1_ok
private def d2826 : DesubTree := BS 1 d2826_l0
private theorem d2826_ok : checkDesubTree certSigmaS1Tbl h2814_st (A0.setP 0 2) d2826 = true := checkDesubTree_branchS_of rfl d2826_l0_ok
private def d2815_l2 : List DesubTree := d2826 :: d2815_l3
private theorem d2815_l2_ok : checkDesubChildren certSigmaS1Tbl h2814_st A0 0 F 2 d2815_l2 = true := checkDesubChildren_cons_of d2826_ok d2815_l3_ok
private def d2833_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2833_tl_ok : checkDesubChildren certSigmaS1Tbl h2814_st (A0.setP 0 1) 1 T 4 d2833_tl = true := rfl
private def d2834 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2834_ok : checkDesubTree certSigmaS1Tbl h2814_st ((A0.setP 0 1).setS 1 3) d2834 = true := rfl
private def d2833_l3 : List DesubTree := d2834 :: d2833_tl
private theorem d2833_l3_ok : checkDesubChildren certSigmaS1Tbl h2814_st (A0.setP 0 1) 1 T 3 d2833_l3 = true := checkDesubChildren_cons_of d2834_ok d2833_tl_ok
private def d2835 : DesubTree := (DG 0 0)
private theorem d2835_ok : checkDesubTree certSigmaS1Tbl h2814_st ((A0.setP 0 1).setS 1 2) d2835 = true := rfl
private def d2833_l2 : List DesubTree := d2835 :: d2833_l3
private theorem d2833_l2_ok : checkDesubChildren certSigmaS1Tbl h2814_st (A0.setP 0 1) 1 T 2 d2833_l2 = true := checkDesubChildren_cons_of d2835_ok d2833_l3_ok
private def d2836 : DesubTree := (DG 0 0)
private theorem d2836_ok : checkDesubTree certSigmaS1Tbl h2814_st ((A0.setP 0 1).setS 1 1) d2836 = true := rfl
private def d2833_l1 : List DesubTree := d2836 :: d2833_l2
private theorem d2833_l1_ok : checkDesubChildren certSigmaS1Tbl h2814_st (A0.setP 0 1) 1 T 1 d2833_l1 = true := checkDesubChildren_cons_of d2836_ok d2833_l2_ok
private def d2837 : DesubTree := (DG 0 0)
private theorem d2837_ok : checkDesubTree certSigmaS1Tbl h2814_st ((A0.setP 0 1).setS 1 0) d2837 = true := rfl
private def d2833_l0 : List DesubTree := d2837 :: d2833_l1
private theorem d2833_l0_ok : checkDesubChildren certSigmaS1Tbl h2814_st (A0.setP 0 1) 1 T 0 d2833_l0 = true := checkDesubChildren_cons_of d2837_ok d2833_l1_ok
private def d2833 : DesubTree := BS 1 d2833_l0
private theorem d2833_ok : checkDesubTree certSigmaS1Tbl h2814_st (A0.setP 0 1) d2833 = true := checkDesubTree_branchS_of rfl d2833_l0_ok
private def d2815_l1 : List DesubTree := d2833 :: d2815_l2
private theorem d2815_l1_ok : checkDesubChildren certSigmaS1Tbl h2814_st A0 0 F 1 d2815_l1 = true := checkDesubChildren_cons_of d2833_ok d2815_l2_ok
private def d2838 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2838_ok : checkDesubTree certSigmaS1Tbl h2814_st (A0.setP 0 0) d2838 = true := rfl
private def d2815_l0 : List DesubTree := d2838 :: d2815_l1
private theorem d2815_l0_ok : checkDesubChildren certSigmaS1Tbl h2814_st A0 0 F 0 d2815_l0 = true := checkDesubChildren_cons_of d2838_ok d2815_l1_ok
private def d2815 : DesubTree := BP 0 d2815_l0
private theorem d2815_ok : checkDesubTree certSigmaS1Tbl h2814_st A0 d2815 = true := checkDesubTree_branchP_of rfl d2815_l0_ok
private def h2814 : HereWit := HD d2815
private theorem h2814_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,F,F,T,F,T,T,F,F,T,T] h2814 = true := checkHereWit_deadDesub_of (st' := h2814_st) rfl d2815_ok
private def h2840_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,F,T,T,F,F,T,T,F]] [] [])] 7)
private def d2841_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d2841_tl_ok : checkDesubChildren certSigmaS1Tbl h2840_st A0 0 F 8 d2841_tl = true := rfl
private def d2842 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2842_ok : checkDesubTree certSigmaS1Tbl h2840_st (A0.setP 0 7) d2842 = true := rfl
private def d2841_l7 : List DesubTree := d2842 :: d2841_tl
private theorem d2841_l7_ok : checkDesubChildren certSigmaS1Tbl h2840_st A0 0 F 7 d2841_l7 = true := checkDesubChildren_cons_of d2842_ok d2841_tl_ok
private def d2843 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2843_ok : checkDesubTree certSigmaS1Tbl h2840_st (A0.setP 0 6) d2843 = true := rfl
private def d2841_l6 : List DesubTree := d2843 :: d2841_l7
private theorem d2841_l6_ok : checkDesubChildren certSigmaS1Tbl h2840_st A0 0 F 6 d2841_l6 = true := checkDesubChildren_cons_of d2843_ok d2841_l7_ok
private def d2844 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2844_ok : checkDesubTree certSigmaS1Tbl h2840_st (A0.setP 0 5) d2844 = true := rfl
private def d2841_l5 : List DesubTree := d2844 :: d2841_l6
private theorem d2841_l5_ok : checkDesubChildren certSigmaS1Tbl h2840_st A0 0 F 5 d2841_l5 = true := checkDesubChildren_cons_of d2844_ok d2841_l6_ok
private def d2845 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d2845_ok : checkDesubTree certSigmaS1Tbl h2840_st (A0.setP 0 4) d2845 = true := rfl
private def d2841_l4 : List DesubTree := d2845 :: d2841_l5
private theorem d2841_l4_ok : checkDesubChildren certSigmaS1Tbl h2840_st A0 0 F 4 d2841_l4 = true := checkDesubChildren_cons_of d2845_ok d2841_l5_ok
private def d2846_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2846_tl_ok : checkDesubChildren certSigmaS1Tbl h2840_st (A0.setP 0 3) 1 T 5 d2846_tl = true := rfl
private def d2847 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2847_ok : checkDesubTree certSigmaS1Tbl h2840_st ((A0.setP 0 3).setS 1 4) d2847 = true := rfl
private def d2846_l4 : List DesubTree := d2847 :: d2846_tl
private theorem d2846_l4_ok : checkDesubChildren certSigmaS1Tbl h2840_st (A0.setP 0 3) 1 T 4 d2846_l4 = true := checkDesubChildren_cons_of d2847_ok d2846_tl_ok
private def d2848 : DesubTree := (DG 0 0)
private theorem d2848_ok : checkDesubTree certSigmaS1Tbl h2840_st ((A0.setP 0 3).setS 1 3) d2848 = true := rfl
private def d2846_l3 : List DesubTree := d2848 :: d2846_l4
private theorem d2846_l3_ok : checkDesubChildren certSigmaS1Tbl h2840_st (A0.setP 0 3) 1 T 3 d2846_l3 = true := checkDesubChildren_cons_of d2848_ok d2846_l4_ok
private def d2849 : DesubTree := (DG 0 0)
private theorem d2849_ok : checkDesubTree certSigmaS1Tbl h2840_st ((A0.setP 0 3).setS 1 2) d2849 = true := rfl
private def d2846_l2 : List DesubTree := d2849 :: d2846_l3
private theorem d2846_l2_ok : checkDesubChildren certSigmaS1Tbl h2840_st (A0.setP 0 3) 1 T 2 d2846_l2 = true := checkDesubChildren_cons_of d2849_ok d2846_l3_ok
private def d2850 : DesubTree := (DG 0 0)
private theorem d2850_ok : checkDesubTree certSigmaS1Tbl h2840_st ((A0.setP 0 3).setS 1 1) d2850 = true := rfl
private def d2846_l1 : List DesubTree := d2850 :: d2846_l2
private theorem d2846_l1_ok : checkDesubChildren certSigmaS1Tbl h2840_st (A0.setP 0 3) 1 T 1 d2846_l1 = true := checkDesubChildren_cons_of d2850_ok d2846_l2_ok
private def d2851 : DesubTree := (DG 0 0)
private theorem d2851_ok : checkDesubTree certSigmaS1Tbl h2840_st ((A0.setP 0 3).setS 1 0) d2851 = true := rfl
private def d2846_l0 : List DesubTree := d2851 :: d2846_l1
private theorem d2846_l0_ok : checkDesubChildren certSigmaS1Tbl h2840_st (A0.setP 0 3) 1 T 0 d2846_l0 = true := checkDesubChildren_cons_of d2851_ok d2846_l1_ok
private def d2846 : DesubTree := BS 1 d2846_l0
private theorem d2846_ok : checkDesubTree certSigmaS1Tbl h2840_st (A0.setP 0 3) d2846 = true := checkDesubTree_branchS_of rfl d2846_l0_ok
private def d2841_l3 : List DesubTree := d2846 :: d2841_l4
private theorem d2841_l3_ok : checkDesubChildren certSigmaS1Tbl h2840_st A0 0 F 3 d2841_l3 = true := checkDesubChildren_cons_of d2846_ok d2841_l4_ok
private def d2852_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d2852_tl_ok : checkDesubChildren certSigmaS1Tbl h2840_st (A0.setP 0 2) 1 T 6 d2852_tl = true := rfl
private def d2853 : DesubTree := (DG 0 0)
private theorem d2853_ok : checkDesubTree certSigmaS1Tbl h2840_st ((A0.setP 0 2).setS 1 5) d2853 = true := rfl
private def d2852_l5 : List DesubTree := d2853 :: d2852_tl
private theorem d2852_l5_ok : checkDesubChildren certSigmaS1Tbl h2840_st (A0.setP 0 2) 1 T 5 d2852_l5 = true := checkDesubChildren_cons_of d2853_ok d2852_tl_ok
private def d2854 : DesubTree := (DG 0 0)
private theorem d2854_ok : checkDesubTree certSigmaS1Tbl h2840_st ((A0.setP 0 2).setS 1 4) d2854 = true := rfl
private def d2852_l4 : List DesubTree := d2854 :: d2852_l5
private theorem d2852_l4_ok : checkDesubChildren certSigmaS1Tbl h2840_st (A0.setP 0 2) 1 T 4 d2852_l4 = true := checkDesubChildren_cons_of d2854_ok d2852_l5_ok
private def d2855 : DesubTree := (DG 0 0)
private theorem d2855_ok : checkDesubTree certSigmaS1Tbl h2840_st ((A0.setP 0 2).setS 1 3) d2855 = true := rfl
private def d2852_l3 : List DesubTree := d2855 :: d2852_l4
private theorem d2852_l3_ok : checkDesubChildren certSigmaS1Tbl h2840_st (A0.setP 0 2) 1 T 3 d2852_l3 = true := checkDesubChildren_cons_of d2855_ok d2852_l4_ok
private def d2856 : DesubTree := (DG 0 0)
private theorem d2856_ok : checkDesubTree certSigmaS1Tbl h2840_st ((A0.setP 0 2).setS 1 2) d2856 = true := rfl
private def d2852_l2 : List DesubTree := d2856 :: d2852_l3
private theorem d2852_l2_ok : checkDesubChildren certSigmaS1Tbl h2840_st (A0.setP 0 2) 1 T 2 d2852_l2 = true := checkDesubChildren_cons_of d2856_ok d2852_l3_ok
private def d2857 : DesubTree := (DG 0 0)
private theorem d2857_ok : checkDesubTree certSigmaS1Tbl h2840_st ((A0.setP 0 2).setS 1 1) d2857 = true := rfl
private def d2852_l1 : List DesubTree := d2857 :: d2852_l2
private theorem d2852_l1_ok : checkDesubChildren certSigmaS1Tbl h2840_st (A0.setP 0 2) 1 T 1 d2852_l1 = true := checkDesubChildren_cons_of d2857_ok d2852_l2_ok
private def d2858 : DesubTree := (DG 0 0)
private theorem d2858_ok : checkDesubTree certSigmaS1Tbl h2840_st ((A0.setP 0 2).setS 1 0) d2858 = true := rfl
private def d2852_l0 : List DesubTree := d2858 :: d2852_l1
private theorem d2852_l0_ok : checkDesubChildren certSigmaS1Tbl h2840_st (A0.setP 0 2) 1 T 0 d2852_l0 = true := checkDesubChildren_cons_of d2858_ok d2852_l1_ok
private def d2852 : DesubTree := BS 1 d2852_l0
private theorem d2852_ok : checkDesubTree certSigmaS1Tbl h2840_st (A0.setP 0 2) d2852 = true := checkDesubTree_branchS_of rfl d2852_l0_ok
private def d2841_l2 : List DesubTree := d2852 :: d2841_l3
private theorem d2841_l2_ok : checkDesubChildren certSigmaS1Tbl h2840_st A0 0 F 2 d2841_l2 = true := checkDesubChildren_cons_of d2852_ok d2841_l3_ok
private def d2859_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2859_tl_ok : checkDesubChildren certSigmaS1Tbl h2840_st (A0.setP 0 1) 1 T 4 d2859_tl = true := rfl
private def d2860 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2860_ok : checkDesubTree certSigmaS1Tbl h2840_st ((A0.setP 0 1).setS 1 3) d2860 = true := rfl
private def d2859_l3 : List DesubTree := d2860 :: d2859_tl
private theorem d2859_l3_ok : checkDesubChildren certSigmaS1Tbl h2840_st (A0.setP 0 1) 1 T 3 d2859_l3 = true := checkDesubChildren_cons_of d2860_ok d2859_tl_ok
private def d2861 : DesubTree := (DG 0 0)
private theorem d2861_ok : checkDesubTree certSigmaS1Tbl h2840_st ((A0.setP 0 1).setS 1 2) d2861 = true := rfl
private def d2859_l2 : List DesubTree := d2861 :: d2859_l3
private theorem d2859_l2_ok : checkDesubChildren certSigmaS1Tbl h2840_st (A0.setP 0 1) 1 T 2 d2859_l2 = true := checkDesubChildren_cons_of d2861_ok d2859_l3_ok
private def d2862 : DesubTree := (DG 0 0)
private theorem d2862_ok : checkDesubTree certSigmaS1Tbl h2840_st ((A0.setP 0 1).setS 1 1) d2862 = true := rfl
private def d2859_l1 : List DesubTree := d2862 :: d2859_l2
private theorem d2859_l1_ok : checkDesubChildren certSigmaS1Tbl h2840_st (A0.setP 0 1) 1 T 1 d2859_l1 = true := checkDesubChildren_cons_of d2862_ok d2859_l2_ok
private def d2863 : DesubTree := (DG 0 0)
private theorem d2863_ok : checkDesubTree certSigmaS1Tbl h2840_st ((A0.setP 0 1).setS 1 0) d2863 = true := rfl
private def d2859_l0 : List DesubTree := d2863 :: d2859_l1
private theorem d2859_l0_ok : checkDesubChildren certSigmaS1Tbl h2840_st (A0.setP 0 1) 1 T 0 d2859_l0 = true := checkDesubChildren_cons_of d2863_ok d2859_l1_ok
private def d2859 : DesubTree := BS 1 d2859_l0
private theorem d2859_ok : checkDesubTree certSigmaS1Tbl h2840_st (A0.setP 0 1) d2859 = true := checkDesubTree_branchS_of rfl d2859_l0_ok
private def d2841_l1 : List DesubTree := d2859 :: d2841_l2
private theorem d2841_l1_ok : checkDesubChildren certSigmaS1Tbl h2840_st A0 0 F 1 d2841_l1 = true := checkDesubChildren_cons_of d2859_ok d2841_l2_ok
private def d2864 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2864_ok : checkDesubTree certSigmaS1Tbl h2840_st (A0.setP 0 0) d2864 = true := rfl
private def d2841_l0 : List DesubTree := d2864 :: d2841_l1
private theorem d2841_l0_ok : checkDesubChildren certSigmaS1Tbl h2840_st A0 0 F 0 d2841_l0 = true := checkDesubChildren_cons_of d2864_ok d2841_l1_ok
private def d2841 : DesubTree := BP 0 d2841_l0
private theorem d2841_ok : checkDesubTree certSigmaS1Tbl h2840_st A0 d2841 = true := checkDesubTree_branchP_of rfl d2841_l0_ok
private def h2840 : HereWit := HD d2841
private theorem h2840_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,F,F,T,F,T,T,F,F,T,T,F] h2840 = true := checkHereWit_deadDesub_of (st' := h2840_st) rfl d2841_ok
private def t2839 : ShortTree := SL h2840
private theorem t2839_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,F,T,T,F,F,T,T,F] t2839 = true := checkShortTree_leaf_of rfl h2840_ok
private def t2865 : ShortTree := PF
private theorem t2865_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,F,T,T,F,F,T,T,T] t2865 = true := rfl
private def t2813 : ShortTree := SN (some h2814) t2839 t2865
private theorem t2813_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,F,T,T,F,F,T,T] t2813 = true := checkShortTree_node_of h2814_ok t2839_ok t2865_ok
private def t2759 : ShortTree := SN (some h2760) t2785 t2813
private theorem t2759_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,F,T,T,F,F,T] t2759 = true := checkShortTree_node_of h2760_ok t2785_ok t2813_ok
private def t2732 : ShortTree := SN (some h2733) t2758 t2759
private theorem t2732_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,F,T,T,F,F] t2732 = true := checkShortTree_node_of h2733_ok t2758_ok t2759_ok
private def t2866 : ShortTree := PF
private theorem t2866_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,F,T,T,F,T] t2866 = true := rfl
private def t2706 : ShortTree := SN (some h2707) t2732 t2866
private theorem t2706_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,F,T,T,F] t2706 = true := checkShortTree_node_of h2707_ok t2732_ok t2866_ok
private def t2867 : ShortTree := PF
private theorem t2867_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,F,T,T,T] t2867 = true := rfl
private def t2680 : ShortTree := SN (some h2681) t2706 t2867
private theorem t2680_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,F,T,T] t2680 = true := checkShortTree_node_of h2681_ok t2706_ok t2867_ok
private def t2677 : ShortTree := SN (some h2678) t2679 t2680
private theorem t2677_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,F,T] t2677 = true := checkShortTree_node_of h2678_ok t2679_ok t2680_ok
private def t2354 : ShortTree := SN (some h2355) t2380 t2677
private theorem t2354_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,F] t2354 = true := checkShortTree_node_of h2355_ok t2380_ok t2677_ok
private def h2869_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,T]] [] [])] 7)
private def d2870_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d2870_tl_ok : checkDesubChildren certSigmaS1Tbl h2869_st A0 0 F 8 d2870_tl = true := rfl
private def d2871 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2871_ok : checkDesubTree certSigmaS1Tbl h2869_st (A0.setP 0 7) d2871 = true := rfl
private def d2870_l7 : List DesubTree := d2871 :: d2870_tl
private theorem d2870_l7_ok : checkDesubChildren certSigmaS1Tbl h2869_st A0 0 F 7 d2870_l7 = true := checkDesubChildren_cons_of d2871_ok d2870_tl_ok
private def d2872 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2872_ok : checkDesubTree certSigmaS1Tbl h2869_st (A0.setP 0 6) d2872 = true := rfl
private def d2870_l6 : List DesubTree := d2872 :: d2870_l7
private theorem d2870_l6_ok : checkDesubChildren certSigmaS1Tbl h2869_st A0 0 F 6 d2870_l6 = true := checkDesubChildren_cons_of d2872_ok d2870_l7_ok
private def d2873 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2873_ok : checkDesubTree certSigmaS1Tbl h2869_st (A0.setP 0 5) d2873 = true := rfl
private def d2870_l5 : List DesubTree := d2873 :: d2870_l6
private theorem d2870_l5_ok : checkDesubChildren certSigmaS1Tbl h2869_st A0 0 F 5 d2870_l5 = true := checkDesubChildren_cons_of d2873_ok d2870_l6_ok
private def d2874 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d2874_ok : checkDesubTree certSigmaS1Tbl h2869_st (A0.setP 0 4) d2874 = true := rfl
private def d2870_l4 : List DesubTree := d2874 :: d2870_l5
private theorem d2870_l4_ok : checkDesubChildren certSigmaS1Tbl h2869_st A0 0 F 4 d2870_l4 = true := checkDesubChildren_cons_of d2874_ok d2870_l5_ok
private def d2875_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2875_tl_ok : checkDesubChildren certSigmaS1Tbl h2869_st (A0.setP 0 3) 1 T 5 d2875_tl = true := rfl
private def d2876 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2876_ok : checkDesubTree certSigmaS1Tbl h2869_st ((A0.setP 0 3).setS 1 4) d2876 = true := rfl
private def d2875_l4 : List DesubTree := d2876 :: d2875_tl
private theorem d2875_l4_ok : checkDesubChildren certSigmaS1Tbl h2869_st (A0.setP 0 3) 1 T 4 d2875_l4 = true := checkDesubChildren_cons_of d2876_ok d2875_tl_ok
private def d2877 : DesubTree := (DG 0 0)
private theorem d2877_ok : checkDesubTree certSigmaS1Tbl h2869_st ((A0.setP 0 3).setS 1 3) d2877 = true := rfl
private def d2875_l3 : List DesubTree := d2877 :: d2875_l4
private theorem d2875_l3_ok : checkDesubChildren certSigmaS1Tbl h2869_st (A0.setP 0 3) 1 T 3 d2875_l3 = true := checkDesubChildren_cons_of d2877_ok d2875_l4_ok
private def d2878 : DesubTree := (DG 0 0)
private theorem d2878_ok : checkDesubTree certSigmaS1Tbl h2869_st ((A0.setP 0 3).setS 1 2) d2878 = true := rfl
private def d2875_l2 : List DesubTree := d2878 :: d2875_l3
private theorem d2875_l2_ok : checkDesubChildren certSigmaS1Tbl h2869_st (A0.setP 0 3) 1 T 2 d2875_l2 = true := checkDesubChildren_cons_of d2878_ok d2875_l3_ok
private def d2879 : DesubTree := (DG 0 0)
private theorem d2879_ok : checkDesubTree certSigmaS1Tbl h2869_st ((A0.setP 0 3).setS 1 1) d2879 = true := rfl
private def d2875_l1 : List DesubTree := d2879 :: d2875_l2
private theorem d2875_l1_ok : checkDesubChildren certSigmaS1Tbl h2869_st (A0.setP 0 3) 1 T 1 d2875_l1 = true := checkDesubChildren_cons_of d2879_ok d2875_l2_ok
private def d2880 : DesubTree := (DG 0 0)
private theorem d2880_ok : checkDesubTree certSigmaS1Tbl h2869_st ((A0.setP 0 3).setS 1 0) d2880 = true := rfl
private def d2875_l0 : List DesubTree := d2880 :: d2875_l1
private theorem d2875_l0_ok : checkDesubChildren certSigmaS1Tbl h2869_st (A0.setP 0 3) 1 T 0 d2875_l0 = true := checkDesubChildren_cons_of d2880_ok d2875_l1_ok
private def d2875 : DesubTree := BS 1 d2875_l0
private theorem d2875_ok : checkDesubTree certSigmaS1Tbl h2869_st (A0.setP 0 3) d2875 = true := checkDesubTree_branchS_of rfl d2875_l0_ok
private def d2870_l3 : List DesubTree := d2875 :: d2870_l4
private theorem d2870_l3_ok : checkDesubChildren certSigmaS1Tbl h2869_st A0 0 F 3 d2870_l3 = true := checkDesubChildren_cons_of d2875_ok d2870_l4_ok
private def d2881_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d2881_tl_ok : checkDesubChildren certSigmaS1Tbl h2869_st (A0.setP 0 2) 1 T 6 d2881_tl = true := rfl
private def d2882 : DesubTree := (DG 0 0)
private theorem d2882_ok : checkDesubTree certSigmaS1Tbl h2869_st ((A0.setP 0 2).setS 1 5) d2882 = true := rfl
private def d2881_l5 : List DesubTree := d2882 :: d2881_tl
private theorem d2881_l5_ok : checkDesubChildren certSigmaS1Tbl h2869_st (A0.setP 0 2) 1 T 5 d2881_l5 = true := checkDesubChildren_cons_of d2882_ok d2881_tl_ok
private def d2883 : DesubTree := (DG 0 0)
private theorem d2883_ok : checkDesubTree certSigmaS1Tbl h2869_st ((A0.setP 0 2).setS 1 4) d2883 = true := rfl
private def d2881_l4 : List DesubTree := d2883 :: d2881_l5
private theorem d2881_l4_ok : checkDesubChildren certSigmaS1Tbl h2869_st (A0.setP 0 2) 1 T 4 d2881_l4 = true := checkDesubChildren_cons_of d2883_ok d2881_l5_ok
private def d2884 : DesubTree := (DG 0 0)
private theorem d2884_ok : checkDesubTree certSigmaS1Tbl h2869_st ((A0.setP 0 2).setS 1 3) d2884 = true := rfl
private def d2881_l3 : List DesubTree := d2884 :: d2881_l4
private theorem d2881_l3_ok : checkDesubChildren certSigmaS1Tbl h2869_st (A0.setP 0 2) 1 T 3 d2881_l3 = true := checkDesubChildren_cons_of d2884_ok d2881_l4_ok
private def d2885 : DesubTree := (DG 0 0)
private theorem d2885_ok : checkDesubTree certSigmaS1Tbl h2869_st ((A0.setP 0 2).setS 1 2) d2885 = true := rfl
private def d2881_l2 : List DesubTree := d2885 :: d2881_l3
private theorem d2881_l2_ok : checkDesubChildren certSigmaS1Tbl h2869_st (A0.setP 0 2) 1 T 2 d2881_l2 = true := checkDesubChildren_cons_of d2885_ok d2881_l3_ok
private def d2886 : DesubTree := (DG 0 0)
private theorem d2886_ok : checkDesubTree certSigmaS1Tbl h2869_st ((A0.setP 0 2).setS 1 1) d2886 = true := rfl
private def d2881_l1 : List DesubTree := d2886 :: d2881_l2
private theorem d2881_l1_ok : checkDesubChildren certSigmaS1Tbl h2869_st (A0.setP 0 2) 1 T 1 d2881_l1 = true := checkDesubChildren_cons_of d2886_ok d2881_l2_ok
private def d2887 : DesubTree := (DG 0 0)
private theorem d2887_ok : checkDesubTree certSigmaS1Tbl h2869_st ((A0.setP 0 2).setS 1 0) d2887 = true := rfl
private def d2881_l0 : List DesubTree := d2887 :: d2881_l1
private theorem d2881_l0_ok : checkDesubChildren certSigmaS1Tbl h2869_st (A0.setP 0 2) 1 T 0 d2881_l0 = true := checkDesubChildren_cons_of d2887_ok d2881_l1_ok
private def d2881 : DesubTree := BS 1 d2881_l0
private theorem d2881_ok : checkDesubTree certSigmaS1Tbl h2869_st (A0.setP 0 2) d2881 = true := checkDesubTree_branchS_of rfl d2881_l0_ok
private def d2870_l2 : List DesubTree := d2881 :: d2870_l3
private theorem d2870_l2_ok : checkDesubChildren certSigmaS1Tbl h2869_st A0 0 F 2 d2870_l2 = true := checkDesubChildren_cons_of d2881_ok d2870_l3_ok
private def d2888_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2888_tl_ok : checkDesubChildren certSigmaS1Tbl h2869_st (A0.setP 0 1) 1 T 4 d2888_tl = true := rfl
private def d2889 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2889_ok : checkDesubTree certSigmaS1Tbl h2869_st ((A0.setP 0 1).setS 1 3) d2889 = true := rfl
private def d2888_l3 : List DesubTree := d2889 :: d2888_tl
private theorem d2888_l3_ok : checkDesubChildren certSigmaS1Tbl h2869_st (A0.setP 0 1) 1 T 3 d2888_l3 = true := checkDesubChildren_cons_of d2889_ok d2888_tl_ok
private def d2890 : DesubTree := (DG 0 0)
private theorem d2890_ok : checkDesubTree certSigmaS1Tbl h2869_st ((A0.setP 0 1).setS 1 2) d2890 = true := rfl
private def d2888_l2 : List DesubTree := d2890 :: d2888_l3
private theorem d2888_l2_ok : checkDesubChildren certSigmaS1Tbl h2869_st (A0.setP 0 1) 1 T 2 d2888_l2 = true := checkDesubChildren_cons_of d2890_ok d2888_l3_ok
private def d2891 : DesubTree := (DG 0 0)
private theorem d2891_ok : checkDesubTree certSigmaS1Tbl h2869_st ((A0.setP 0 1).setS 1 1) d2891 = true := rfl
private def d2888_l1 : List DesubTree := d2891 :: d2888_l2
private theorem d2888_l1_ok : checkDesubChildren certSigmaS1Tbl h2869_st (A0.setP 0 1) 1 T 1 d2888_l1 = true := checkDesubChildren_cons_of d2891_ok d2888_l2_ok
private def d2892 : DesubTree := (DG 0 0)
private theorem d2892_ok : checkDesubTree certSigmaS1Tbl h2869_st ((A0.setP 0 1).setS 1 0) d2892 = true := rfl
private def d2888_l0 : List DesubTree := d2892 :: d2888_l1
private theorem d2888_l0_ok : checkDesubChildren certSigmaS1Tbl h2869_st (A0.setP 0 1) 1 T 0 d2888_l0 = true := checkDesubChildren_cons_of d2892_ok d2888_l1_ok
private def d2888 : DesubTree := BS 1 d2888_l0
private theorem d2888_ok : checkDesubTree certSigmaS1Tbl h2869_st (A0.setP 0 1) d2888 = true := checkDesubTree_branchS_of rfl d2888_l0_ok
private def d2870_l1 : List DesubTree := d2888 :: d2870_l2
private theorem d2870_l1_ok : checkDesubChildren certSigmaS1Tbl h2869_st A0 0 F 1 d2870_l1 = true := checkDesubChildren_cons_of d2888_ok d2870_l2_ok
private def d2893 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2893_ok : checkDesubTree certSigmaS1Tbl h2869_st (A0.setP 0 0) d2893 = true := rfl
private def d2870_l0 : List DesubTree := d2893 :: d2870_l1
private theorem d2870_l0_ok : checkDesubChildren certSigmaS1Tbl h2869_st A0 0 F 0 d2870_l0 = true := checkDesubChildren_cons_of d2893_ok d2870_l1_ok
private def d2870 : DesubTree := BP 0 d2870_l0
private theorem d2870_ok : checkDesubTree certSigmaS1Tbl h2869_st A0 d2870 = true := checkDesubTree_branchP_of rfl d2870_l0_ok
private def h2869 : HereWit := HD d2870
private theorem h2869_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,F,F,T,T] h2869 = true := checkHereWit_deadDesub_of (st' := h2869_st) rfl d2870_ok
private def h2895_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,T,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,T,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,T,F]] [] [])] 7)
private def d2896_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d2896_tl_ok : checkDesubChildren certSigmaS1Tbl h2895_st A0 0 F 8 d2896_tl = true := rfl
private def d2897 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2897_ok : checkDesubTree certSigmaS1Tbl h2895_st (A0.setP 0 7) d2897 = true := rfl
private def d2896_l7 : List DesubTree := d2897 :: d2896_tl
private theorem d2896_l7_ok : checkDesubChildren certSigmaS1Tbl h2895_st A0 0 F 7 d2896_l7 = true := checkDesubChildren_cons_of d2897_ok d2896_tl_ok
private def d2898 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2898_ok : checkDesubTree certSigmaS1Tbl h2895_st (A0.setP 0 6) d2898 = true := rfl
private def d2896_l6 : List DesubTree := d2898 :: d2896_l7
private theorem d2896_l6_ok : checkDesubChildren certSigmaS1Tbl h2895_st A0 0 F 6 d2896_l6 = true := checkDesubChildren_cons_of d2898_ok d2896_l7_ok
private def d2899 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2899_ok : checkDesubTree certSigmaS1Tbl h2895_st (A0.setP 0 5) d2899 = true := rfl
private def d2896_l5 : List DesubTree := d2899 :: d2896_l6
private theorem d2896_l5_ok : checkDesubChildren certSigmaS1Tbl h2895_st A0 0 F 5 d2896_l5 = true := checkDesubChildren_cons_of d2899_ok d2896_l6_ok
private def d2900 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d2900_ok : checkDesubTree certSigmaS1Tbl h2895_st (A0.setP 0 4) d2900 = true := rfl
private def d2896_l4 : List DesubTree := d2900 :: d2896_l5
private theorem d2896_l4_ok : checkDesubChildren certSigmaS1Tbl h2895_st A0 0 F 4 d2896_l4 = true := checkDesubChildren_cons_of d2900_ok d2896_l5_ok
private def d2901_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2901_tl_ok : checkDesubChildren certSigmaS1Tbl h2895_st (A0.setP 0 3) 1 T 5 d2901_tl = true := rfl
private def d2902 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2902_ok : checkDesubTree certSigmaS1Tbl h2895_st ((A0.setP 0 3).setS 1 4) d2902 = true := rfl
private def d2901_l4 : List DesubTree := d2902 :: d2901_tl
private theorem d2901_l4_ok : checkDesubChildren certSigmaS1Tbl h2895_st (A0.setP 0 3) 1 T 4 d2901_l4 = true := checkDesubChildren_cons_of d2902_ok d2901_tl_ok
private def d2903 : DesubTree := (DG 0 0)
private theorem d2903_ok : checkDesubTree certSigmaS1Tbl h2895_st ((A0.setP 0 3).setS 1 3) d2903 = true := rfl
private def d2901_l3 : List DesubTree := d2903 :: d2901_l4
private theorem d2901_l3_ok : checkDesubChildren certSigmaS1Tbl h2895_st (A0.setP 0 3) 1 T 3 d2901_l3 = true := checkDesubChildren_cons_of d2903_ok d2901_l4_ok
private def d2904 : DesubTree := (DG 0 0)
private theorem d2904_ok : checkDesubTree certSigmaS1Tbl h2895_st ((A0.setP 0 3).setS 1 2) d2904 = true := rfl
private def d2901_l2 : List DesubTree := d2904 :: d2901_l3
private theorem d2901_l2_ok : checkDesubChildren certSigmaS1Tbl h2895_st (A0.setP 0 3) 1 T 2 d2901_l2 = true := checkDesubChildren_cons_of d2904_ok d2901_l3_ok
private def d2905 : DesubTree := (DG 0 0)
private theorem d2905_ok : checkDesubTree certSigmaS1Tbl h2895_st ((A0.setP 0 3).setS 1 1) d2905 = true := rfl
private def d2901_l1 : List DesubTree := d2905 :: d2901_l2
private theorem d2901_l1_ok : checkDesubChildren certSigmaS1Tbl h2895_st (A0.setP 0 3) 1 T 1 d2901_l1 = true := checkDesubChildren_cons_of d2905_ok d2901_l2_ok
private def d2906 : DesubTree := (DG 0 0)
private theorem d2906_ok : checkDesubTree certSigmaS1Tbl h2895_st ((A0.setP 0 3).setS 1 0) d2906 = true := rfl
private def d2901_l0 : List DesubTree := d2906 :: d2901_l1
private theorem d2901_l0_ok : checkDesubChildren certSigmaS1Tbl h2895_st (A0.setP 0 3) 1 T 0 d2901_l0 = true := checkDesubChildren_cons_of d2906_ok d2901_l1_ok
private def d2901 : DesubTree := BS 1 d2901_l0
private theorem d2901_ok : checkDesubTree certSigmaS1Tbl h2895_st (A0.setP 0 3) d2901 = true := checkDesubTree_branchS_of rfl d2901_l0_ok
private def d2896_l3 : List DesubTree := d2901 :: d2896_l4
private theorem d2896_l3_ok : checkDesubChildren certSigmaS1Tbl h2895_st A0 0 F 3 d2896_l3 = true := checkDesubChildren_cons_of d2901_ok d2896_l4_ok
private def d2907_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d2907_tl_ok : checkDesubChildren certSigmaS1Tbl h2895_st (A0.setP 0 2) 1 T 6 d2907_tl = true := rfl
private def d2908 : DesubTree := (DG 0 0)
private theorem d2908_ok : checkDesubTree certSigmaS1Tbl h2895_st ((A0.setP 0 2).setS 1 5) d2908 = true := rfl
private def d2907_l5 : List DesubTree := d2908 :: d2907_tl
private theorem d2907_l5_ok : checkDesubChildren certSigmaS1Tbl h2895_st (A0.setP 0 2) 1 T 5 d2907_l5 = true := checkDesubChildren_cons_of d2908_ok d2907_tl_ok
private def d2909 : DesubTree := (DG 0 0)
private theorem d2909_ok : checkDesubTree certSigmaS1Tbl h2895_st ((A0.setP 0 2).setS 1 4) d2909 = true := rfl
private def d2907_l4 : List DesubTree := d2909 :: d2907_l5
private theorem d2907_l4_ok : checkDesubChildren certSigmaS1Tbl h2895_st (A0.setP 0 2) 1 T 4 d2907_l4 = true := checkDesubChildren_cons_of d2909_ok d2907_l5_ok
private def d2910 : DesubTree := (DG 0 0)
private theorem d2910_ok : checkDesubTree certSigmaS1Tbl h2895_st ((A0.setP 0 2).setS 1 3) d2910 = true := rfl
private def d2907_l3 : List DesubTree := d2910 :: d2907_l4
private theorem d2907_l3_ok : checkDesubChildren certSigmaS1Tbl h2895_st (A0.setP 0 2) 1 T 3 d2907_l3 = true := checkDesubChildren_cons_of d2910_ok d2907_l4_ok
private def d2911 : DesubTree := (DG 0 0)
private theorem d2911_ok : checkDesubTree certSigmaS1Tbl h2895_st ((A0.setP 0 2).setS 1 2) d2911 = true := rfl
private def d2907_l2 : List DesubTree := d2911 :: d2907_l3
private theorem d2907_l2_ok : checkDesubChildren certSigmaS1Tbl h2895_st (A0.setP 0 2) 1 T 2 d2907_l2 = true := checkDesubChildren_cons_of d2911_ok d2907_l3_ok
private def d2912 : DesubTree := (DG 0 0)
private theorem d2912_ok : checkDesubTree certSigmaS1Tbl h2895_st ((A0.setP 0 2).setS 1 1) d2912 = true := rfl
private def d2907_l1 : List DesubTree := d2912 :: d2907_l2
private theorem d2907_l1_ok : checkDesubChildren certSigmaS1Tbl h2895_st (A0.setP 0 2) 1 T 1 d2907_l1 = true := checkDesubChildren_cons_of d2912_ok d2907_l2_ok
private def d2913 : DesubTree := (DG 0 0)
private theorem d2913_ok : checkDesubTree certSigmaS1Tbl h2895_st ((A0.setP 0 2).setS 1 0) d2913 = true := rfl
private def d2907_l0 : List DesubTree := d2913 :: d2907_l1
private theorem d2907_l0_ok : checkDesubChildren certSigmaS1Tbl h2895_st (A0.setP 0 2) 1 T 0 d2907_l0 = true := checkDesubChildren_cons_of d2913_ok d2907_l1_ok
private def d2907 : DesubTree := BS 1 d2907_l0
private theorem d2907_ok : checkDesubTree certSigmaS1Tbl h2895_st (A0.setP 0 2) d2907 = true := checkDesubTree_branchS_of rfl d2907_l0_ok
private def d2896_l2 : List DesubTree := d2907 :: d2896_l3
private theorem d2896_l2_ok : checkDesubChildren certSigmaS1Tbl h2895_st A0 0 F 2 d2896_l2 = true := checkDesubChildren_cons_of d2907_ok d2896_l3_ok
private def d2914_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2914_tl_ok : checkDesubChildren certSigmaS1Tbl h2895_st (A0.setP 0 1) 1 T 4 d2914_tl = true := rfl
private def d2915 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2915_ok : checkDesubTree certSigmaS1Tbl h2895_st ((A0.setP 0 1).setS 1 3) d2915 = true := rfl
private def d2914_l3 : List DesubTree := d2915 :: d2914_tl
private theorem d2914_l3_ok : checkDesubChildren certSigmaS1Tbl h2895_st (A0.setP 0 1) 1 T 3 d2914_l3 = true := checkDesubChildren_cons_of d2915_ok d2914_tl_ok
private def d2916 : DesubTree := (DG 0 0)
private theorem d2916_ok : checkDesubTree certSigmaS1Tbl h2895_st ((A0.setP 0 1).setS 1 2) d2916 = true := rfl
private def d2914_l2 : List DesubTree := d2916 :: d2914_l3
private theorem d2914_l2_ok : checkDesubChildren certSigmaS1Tbl h2895_st (A0.setP 0 1) 1 T 2 d2914_l2 = true := checkDesubChildren_cons_of d2916_ok d2914_l3_ok
private def d2917 : DesubTree := (DG 0 0)
private theorem d2917_ok : checkDesubTree certSigmaS1Tbl h2895_st ((A0.setP 0 1).setS 1 1) d2917 = true := rfl
private def d2914_l1 : List DesubTree := d2917 :: d2914_l2
private theorem d2914_l1_ok : checkDesubChildren certSigmaS1Tbl h2895_st (A0.setP 0 1) 1 T 1 d2914_l1 = true := checkDesubChildren_cons_of d2917_ok d2914_l2_ok
private def d2918 : DesubTree := (DG 0 0)
private theorem d2918_ok : checkDesubTree certSigmaS1Tbl h2895_st ((A0.setP 0 1).setS 1 0) d2918 = true := rfl
private def d2914_l0 : List DesubTree := d2918 :: d2914_l1
private theorem d2914_l0_ok : checkDesubChildren certSigmaS1Tbl h2895_st (A0.setP 0 1) 1 T 0 d2914_l0 = true := checkDesubChildren_cons_of d2918_ok d2914_l1_ok
private def d2914 : DesubTree := BS 1 d2914_l0
private theorem d2914_ok : checkDesubTree certSigmaS1Tbl h2895_st (A0.setP 0 1) d2914 = true := checkDesubTree_branchS_of rfl d2914_l0_ok
private def d2896_l1 : List DesubTree := d2914 :: d2896_l2
private theorem d2896_l1_ok : checkDesubChildren certSigmaS1Tbl h2895_st A0 0 F 1 d2896_l1 = true := checkDesubChildren_cons_of d2914_ok d2896_l2_ok
private def d2919 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2919_ok : checkDesubTree certSigmaS1Tbl h2895_st (A0.setP 0 0) d2919 = true := rfl
private def d2896_l0 : List DesubTree := d2919 :: d2896_l1
private theorem d2896_l0_ok : checkDesubChildren certSigmaS1Tbl h2895_st A0 0 F 0 d2896_l0 = true := checkDesubChildren_cons_of d2919_ok d2896_l1_ok
private def d2896 : DesubTree := BP 0 d2896_l0
private theorem d2896_ok : checkDesubTree certSigmaS1Tbl h2895_st A0 d2896 = true := checkDesubTree_branchP_of rfl d2896_l0_ok
private def h2895 : HereWit := HD d2896
private theorem h2895_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,F,F,T,T,F] h2895 = true := checkHereWit_deadDesub_of (st' := h2895_st) rfl d2896_ok
private def h2921 : HereWit := (HS (SW 547 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h2921_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,F,F,T,T,F,F] h2921 = true := rfl
private def t2922 : ShortTree := PF
private theorem t2922_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,T,F,F,F] t2922 = true := rfl
private def h2924_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,T,F,F,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,T,F,F,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,T,F,F,T]] [] [])] 7)
private def d2925_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d2925_tl_ok : checkDesubChildren certSigmaS1Tbl h2924_st A0 0 F 8 d2925_tl = true := rfl
private def d2926 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2926_ok : checkDesubTree certSigmaS1Tbl h2924_st (A0.setP 0 7) d2926 = true := rfl
private def d2925_l7 : List DesubTree := d2926 :: d2925_tl
private theorem d2925_l7_ok : checkDesubChildren certSigmaS1Tbl h2924_st A0 0 F 7 d2925_l7 = true := checkDesubChildren_cons_of d2926_ok d2925_tl_ok
private def d2927 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2927_ok : checkDesubTree certSigmaS1Tbl h2924_st (A0.setP 0 6) d2927 = true := rfl
private def d2925_l6 : List DesubTree := d2927 :: d2925_l7
private theorem d2925_l6_ok : checkDesubChildren certSigmaS1Tbl h2924_st A0 0 F 6 d2925_l6 = true := checkDesubChildren_cons_of d2927_ok d2925_l7_ok
private def d2928 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2928_ok : checkDesubTree certSigmaS1Tbl h2924_st (A0.setP 0 5) d2928 = true := rfl
private def d2925_l5 : List DesubTree := d2928 :: d2925_l6
private theorem d2925_l5_ok : checkDesubChildren certSigmaS1Tbl h2924_st A0 0 F 5 d2925_l5 = true := checkDesubChildren_cons_of d2928_ok d2925_l6_ok
private def d2929 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d2929_ok : checkDesubTree certSigmaS1Tbl h2924_st (A0.setP 0 4) d2929 = true := rfl
private def d2925_l4 : List DesubTree := d2929 :: d2925_l5
private theorem d2925_l4_ok : checkDesubChildren certSigmaS1Tbl h2924_st A0 0 F 4 d2925_l4 = true := checkDesubChildren_cons_of d2929_ok d2925_l5_ok
private def d2930_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2930_tl_ok : checkDesubChildren certSigmaS1Tbl h2924_st (A0.setP 0 3) 1 T 5 d2930_tl = true := rfl
private def d2931 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2931_ok : checkDesubTree certSigmaS1Tbl h2924_st ((A0.setP 0 3).setS 1 4) d2931 = true := rfl
private def d2930_l4 : List DesubTree := d2931 :: d2930_tl
private theorem d2930_l4_ok : checkDesubChildren certSigmaS1Tbl h2924_st (A0.setP 0 3) 1 T 4 d2930_l4 = true := checkDesubChildren_cons_of d2931_ok d2930_tl_ok
private def d2932 : DesubTree := (DG 0 0)
private theorem d2932_ok : checkDesubTree certSigmaS1Tbl h2924_st ((A0.setP 0 3).setS 1 3) d2932 = true := rfl
private def d2930_l3 : List DesubTree := d2932 :: d2930_l4
private theorem d2930_l3_ok : checkDesubChildren certSigmaS1Tbl h2924_st (A0.setP 0 3) 1 T 3 d2930_l3 = true := checkDesubChildren_cons_of d2932_ok d2930_l4_ok
private def d2933 : DesubTree := (DG 0 0)
private theorem d2933_ok : checkDesubTree certSigmaS1Tbl h2924_st ((A0.setP 0 3).setS 1 2) d2933 = true := rfl
private def d2930_l2 : List DesubTree := d2933 :: d2930_l3
private theorem d2930_l2_ok : checkDesubChildren certSigmaS1Tbl h2924_st (A0.setP 0 3) 1 T 2 d2930_l2 = true := checkDesubChildren_cons_of d2933_ok d2930_l3_ok
private def d2934 : DesubTree := (DG 0 0)
private theorem d2934_ok : checkDesubTree certSigmaS1Tbl h2924_st ((A0.setP 0 3).setS 1 1) d2934 = true := rfl
private def d2930_l1 : List DesubTree := d2934 :: d2930_l2
private theorem d2930_l1_ok : checkDesubChildren certSigmaS1Tbl h2924_st (A0.setP 0 3) 1 T 1 d2930_l1 = true := checkDesubChildren_cons_of d2934_ok d2930_l2_ok
private def d2935 : DesubTree := (DG 0 0)
private theorem d2935_ok : checkDesubTree certSigmaS1Tbl h2924_st ((A0.setP 0 3).setS 1 0) d2935 = true := rfl
private def d2930_l0 : List DesubTree := d2935 :: d2930_l1
private theorem d2930_l0_ok : checkDesubChildren certSigmaS1Tbl h2924_st (A0.setP 0 3) 1 T 0 d2930_l0 = true := checkDesubChildren_cons_of d2935_ok d2930_l1_ok
private def d2930 : DesubTree := BS 1 d2930_l0
private theorem d2930_ok : checkDesubTree certSigmaS1Tbl h2924_st (A0.setP 0 3) d2930 = true := checkDesubTree_branchS_of rfl d2930_l0_ok
private def d2925_l3 : List DesubTree := d2930 :: d2925_l4
private theorem d2925_l3_ok : checkDesubChildren certSigmaS1Tbl h2924_st A0 0 F 3 d2925_l3 = true := checkDesubChildren_cons_of d2930_ok d2925_l4_ok
private def d2936_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d2936_tl_ok : checkDesubChildren certSigmaS1Tbl h2924_st (A0.setP 0 2) 1 T 6 d2936_tl = true := rfl
private def d2937 : DesubTree := (DG 0 0)
private theorem d2937_ok : checkDesubTree certSigmaS1Tbl h2924_st ((A0.setP 0 2).setS 1 5) d2937 = true := rfl
private def d2936_l5 : List DesubTree := d2937 :: d2936_tl
private theorem d2936_l5_ok : checkDesubChildren certSigmaS1Tbl h2924_st (A0.setP 0 2) 1 T 5 d2936_l5 = true := checkDesubChildren_cons_of d2937_ok d2936_tl_ok
private def d2938 : DesubTree := (DG 0 0)
private theorem d2938_ok : checkDesubTree certSigmaS1Tbl h2924_st ((A0.setP 0 2).setS 1 4) d2938 = true := rfl
private def d2936_l4 : List DesubTree := d2938 :: d2936_l5
private theorem d2936_l4_ok : checkDesubChildren certSigmaS1Tbl h2924_st (A0.setP 0 2) 1 T 4 d2936_l4 = true := checkDesubChildren_cons_of d2938_ok d2936_l5_ok
private def d2939 : DesubTree := (DG 0 0)
private theorem d2939_ok : checkDesubTree certSigmaS1Tbl h2924_st ((A0.setP 0 2).setS 1 3) d2939 = true := rfl
private def d2936_l3 : List DesubTree := d2939 :: d2936_l4
private theorem d2936_l3_ok : checkDesubChildren certSigmaS1Tbl h2924_st (A0.setP 0 2) 1 T 3 d2936_l3 = true := checkDesubChildren_cons_of d2939_ok d2936_l4_ok
private def d2940 : DesubTree := (DG 0 0)
private theorem d2940_ok : checkDesubTree certSigmaS1Tbl h2924_st ((A0.setP 0 2).setS 1 2) d2940 = true := rfl
private def d2936_l2 : List DesubTree := d2940 :: d2936_l3
private theorem d2936_l2_ok : checkDesubChildren certSigmaS1Tbl h2924_st (A0.setP 0 2) 1 T 2 d2936_l2 = true := checkDesubChildren_cons_of d2940_ok d2936_l3_ok
private def d2941 : DesubTree := (DG 0 0)
private theorem d2941_ok : checkDesubTree certSigmaS1Tbl h2924_st ((A0.setP 0 2).setS 1 1) d2941 = true := rfl
private def d2936_l1 : List DesubTree := d2941 :: d2936_l2
private theorem d2936_l1_ok : checkDesubChildren certSigmaS1Tbl h2924_st (A0.setP 0 2) 1 T 1 d2936_l1 = true := checkDesubChildren_cons_of d2941_ok d2936_l2_ok
private def d2942 : DesubTree := (DG 0 0)
private theorem d2942_ok : checkDesubTree certSigmaS1Tbl h2924_st ((A0.setP 0 2).setS 1 0) d2942 = true := rfl
private def d2936_l0 : List DesubTree := d2942 :: d2936_l1
private theorem d2936_l0_ok : checkDesubChildren certSigmaS1Tbl h2924_st (A0.setP 0 2) 1 T 0 d2936_l0 = true := checkDesubChildren_cons_of d2942_ok d2936_l1_ok
private def d2936 : DesubTree := BS 1 d2936_l0
private theorem d2936_ok : checkDesubTree certSigmaS1Tbl h2924_st (A0.setP 0 2) d2936 = true := checkDesubTree_branchS_of rfl d2936_l0_ok
private def d2925_l2 : List DesubTree := d2936 :: d2925_l3
private theorem d2925_l2_ok : checkDesubChildren certSigmaS1Tbl h2924_st A0 0 F 2 d2925_l2 = true := checkDesubChildren_cons_of d2936_ok d2925_l3_ok
private def d2943_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2943_tl_ok : checkDesubChildren certSigmaS1Tbl h2924_st (A0.setP 0 1) 1 T 4 d2943_tl = true := rfl
private def d2944 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2944_ok : checkDesubTree certSigmaS1Tbl h2924_st ((A0.setP 0 1).setS 1 3) d2944 = true := rfl
private def d2943_l3 : List DesubTree := d2944 :: d2943_tl
private theorem d2943_l3_ok : checkDesubChildren certSigmaS1Tbl h2924_st (A0.setP 0 1) 1 T 3 d2943_l3 = true := checkDesubChildren_cons_of d2944_ok d2943_tl_ok
private def d2945 : DesubTree := (DG 0 0)
private theorem d2945_ok : checkDesubTree certSigmaS1Tbl h2924_st ((A0.setP 0 1).setS 1 2) d2945 = true := rfl
private def d2943_l2 : List DesubTree := d2945 :: d2943_l3
private theorem d2943_l2_ok : checkDesubChildren certSigmaS1Tbl h2924_st (A0.setP 0 1) 1 T 2 d2943_l2 = true := checkDesubChildren_cons_of d2945_ok d2943_l3_ok
private def d2946 : DesubTree := (DG 0 0)
private theorem d2946_ok : checkDesubTree certSigmaS1Tbl h2924_st ((A0.setP 0 1).setS 1 1) d2946 = true := rfl
private def d2943_l1 : List DesubTree := d2946 :: d2943_l2
private theorem d2943_l1_ok : checkDesubChildren certSigmaS1Tbl h2924_st (A0.setP 0 1) 1 T 1 d2943_l1 = true := checkDesubChildren_cons_of d2946_ok d2943_l2_ok
private def d2947 : DesubTree := (DG 0 0)
private theorem d2947_ok : checkDesubTree certSigmaS1Tbl h2924_st ((A0.setP 0 1).setS 1 0) d2947 = true := rfl
private def d2943_l0 : List DesubTree := d2947 :: d2943_l1
private theorem d2943_l0_ok : checkDesubChildren certSigmaS1Tbl h2924_st (A0.setP 0 1) 1 T 0 d2943_l0 = true := checkDesubChildren_cons_of d2947_ok d2943_l1_ok
private def d2943 : DesubTree := BS 1 d2943_l0
private theorem d2943_ok : checkDesubTree certSigmaS1Tbl h2924_st (A0.setP 0 1) d2943 = true := checkDesubTree_branchS_of rfl d2943_l0_ok
private def d2925_l1 : List DesubTree := d2943 :: d2925_l2
private theorem d2925_l1_ok : checkDesubChildren certSigmaS1Tbl h2924_st A0 0 F 1 d2925_l1 = true := checkDesubChildren_cons_of d2943_ok d2925_l2_ok
private def d2948 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2948_ok : checkDesubTree certSigmaS1Tbl h2924_st (A0.setP 0 0) d2948 = true := rfl
private def d2925_l0 : List DesubTree := d2948 :: d2925_l1
private theorem d2925_l0_ok : checkDesubChildren certSigmaS1Tbl h2924_st A0 0 F 0 d2925_l0 = true := checkDesubChildren_cons_of d2948_ok d2925_l1_ok
private def d2925 : DesubTree := BP 0 d2925_l0
private theorem d2925_ok : checkDesubTree certSigmaS1Tbl h2924_st A0 d2925 = true := checkDesubTree_branchP_of rfl d2925_l0_ok
private def h2924 : HereWit := HD d2925
private theorem h2924_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,F,F,T,T,F,F,T] h2924 = true := checkHereWit_deadDesub_of (st' := h2924_st) rfl d2925_ok
private def h2950_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,T,F,F,T,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,T,F,F,T,F]] [] [])] 7)
private def d2951_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d2951_tl_ok : checkDesubChildren certSigmaS1Tbl h2950_st A0 0 F 8 d2951_tl = true := rfl
private def d2952 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2952_ok : checkDesubTree certSigmaS1Tbl h2950_st (A0.setP 0 7) d2952 = true := rfl
private def d2951_l7 : List DesubTree := d2952 :: d2951_tl
private theorem d2951_l7_ok : checkDesubChildren certSigmaS1Tbl h2950_st A0 0 F 7 d2951_l7 = true := checkDesubChildren_cons_of d2952_ok d2951_tl_ok
private def d2953 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2953_ok : checkDesubTree certSigmaS1Tbl h2950_st (A0.setP 0 6) d2953 = true := rfl
private def d2951_l6 : List DesubTree := d2953 :: d2951_l7
private theorem d2951_l6_ok : checkDesubChildren certSigmaS1Tbl h2950_st A0 0 F 6 d2951_l6 = true := checkDesubChildren_cons_of d2953_ok d2951_l7_ok
private def d2954 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2954_ok : checkDesubTree certSigmaS1Tbl h2950_st (A0.setP 0 5) d2954 = true := rfl
private def d2951_l5 : List DesubTree := d2954 :: d2951_l6
private theorem d2951_l5_ok : checkDesubChildren certSigmaS1Tbl h2950_st A0 0 F 5 d2951_l5 = true := checkDesubChildren_cons_of d2954_ok d2951_l6_ok
private def d2955 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d2955_ok : checkDesubTree certSigmaS1Tbl h2950_st (A0.setP 0 4) d2955 = true := rfl
private def d2951_l4 : List DesubTree := d2955 :: d2951_l5
private theorem d2951_l4_ok : checkDesubChildren certSigmaS1Tbl h2950_st A0 0 F 4 d2951_l4 = true := checkDesubChildren_cons_of d2955_ok d2951_l5_ok
private def d2956_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2956_tl_ok : checkDesubChildren certSigmaS1Tbl h2950_st (A0.setP 0 3) 1 T 5 d2956_tl = true := rfl
private def d2957 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2957_ok : checkDesubTree certSigmaS1Tbl h2950_st ((A0.setP 0 3).setS 1 4) d2957 = true := rfl
private def d2956_l4 : List DesubTree := d2957 :: d2956_tl
private theorem d2956_l4_ok : checkDesubChildren certSigmaS1Tbl h2950_st (A0.setP 0 3) 1 T 4 d2956_l4 = true := checkDesubChildren_cons_of d2957_ok d2956_tl_ok
private def d2958 : DesubTree := (DG 0 0)
private theorem d2958_ok : checkDesubTree certSigmaS1Tbl h2950_st ((A0.setP 0 3).setS 1 3) d2958 = true := rfl
private def d2956_l3 : List DesubTree := d2958 :: d2956_l4
private theorem d2956_l3_ok : checkDesubChildren certSigmaS1Tbl h2950_st (A0.setP 0 3) 1 T 3 d2956_l3 = true := checkDesubChildren_cons_of d2958_ok d2956_l4_ok
private def d2959 : DesubTree := (DG 0 0)
private theorem d2959_ok : checkDesubTree certSigmaS1Tbl h2950_st ((A0.setP 0 3).setS 1 2) d2959 = true := rfl
private def d2956_l2 : List DesubTree := d2959 :: d2956_l3
private theorem d2956_l2_ok : checkDesubChildren certSigmaS1Tbl h2950_st (A0.setP 0 3) 1 T 2 d2956_l2 = true := checkDesubChildren_cons_of d2959_ok d2956_l3_ok
private def d2960 : DesubTree := (DG 0 0)
private theorem d2960_ok : checkDesubTree certSigmaS1Tbl h2950_st ((A0.setP 0 3).setS 1 1) d2960 = true := rfl
private def d2956_l1 : List DesubTree := d2960 :: d2956_l2
private theorem d2956_l1_ok : checkDesubChildren certSigmaS1Tbl h2950_st (A0.setP 0 3) 1 T 1 d2956_l1 = true := checkDesubChildren_cons_of d2960_ok d2956_l2_ok
private def d2961 : DesubTree := (DG 0 0)
private theorem d2961_ok : checkDesubTree certSigmaS1Tbl h2950_st ((A0.setP 0 3).setS 1 0) d2961 = true := rfl
private def d2956_l0 : List DesubTree := d2961 :: d2956_l1
private theorem d2956_l0_ok : checkDesubChildren certSigmaS1Tbl h2950_st (A0.setP 0 3) 1 T 0 d2956_l0 = true := checkDesubChildren_cons_of d2961_ok d2956_l1_ok
private def d2956 : DesubTree := BS 1 d2956_l0
private theorem d2956_ok : checkDesubTree certSigmaS1Tbl h2950_st (A0.setP 0 3) d2956 = true := checkDesubTree_branchS_of rfl d2956_l0_ok
private def d2951_l3 : List DesubTree := d2956 :: d2951_l4
private theorem d2951_l3_ok : checkDesubChildren certSigmaS1Tbl h2950_st A0 0 F 3 d2951_l3 = true := checkDesubChildren_cons_of d2956_ok d2951_l4_ok
private def d2962_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d2962_tl_ok : checkDesubChildren certSigmaS1Tbl h2950_st (A0.setP 0 2) 1 T 6 d2962_tl = true := rfl
private def d2963 : DesubTree := (DG 0 0)
private theorem d2963_ok : checkDesubTree certSigmaS1Tbl h2950_st ((A0.setP 0 2).setS 1 5) d2963 = true := rfl
private def d2962_l5 : List DesubTree := d2963 :: d2962_tl
private theorem d2962_l5_ok : checkDesubChildren certSigmaS1Tbl h2950_st (A0.setP 0 2) 1 T 5 d2962_l5 = true := checkDesubChildren_cons_of d2963_ok d2962_tl_ok
private def d2964 : DesubTree := (DG 0 0)
private theorem d2964_ok : checkDesubTree certSigmaS1Tbl h2950_st ((A0.setP 0 2).setS 1 4) d2964 = true := rfl
private def d2962_l4 : List DesubTree := d2964 :: d2962_l5
private theorem d2962_l4_ok : checkDesubChildren certSigmaS1Tbl h2950_st (A0.setP 0 2) 1 T 4 d2962_l4 = true := checkDesubChildren_cons_of d2964_ok d2962_l5_ok
private def d2965 : DesubTree := (DG 0 0)
private theorem d2965_ok : checkDesubTree certSigmaS1Tbl h2950_st ((A0.setP 0 2).setS 1 3) d2965 = true := rfl
private def d2962_l3 : List DesubTree := d2965 :: d2962_l4
private theorem d2962_l3_ok : checkDesubChildren certSigmaS1Tbl h2950_st (A0.setP 0 2) 1 T 3 d2962_l3 = true := checkDesubChildren_cons_of d2965_ok d2962_l4_ok
private def d2966 : DesubTree := (DG 0 0)
private theorem d2966_ok : checkDesubTree certSigmaS1Tbl h2950_st ((A0.setP 0 2).setS 1 2) d2966 = true := rfl
private def d2962_l2 : List DesubTree := d2966 :: d2962_l3
private theorem d2962_l2_ok : checkDesubChildren certSigmaS1Tbl h2950_st (A0.setP 0 2) 1 T 2 d2962_l2 = true := checkDesubChildren_cons_of d2966_ok d2962_l3_ok
private def d2967 : DesubTree := (DG 0 0)
private theorem d2967_ok : checkDesubTree certSigmaS1Tbl h2950_st ((A0.setP 0 2).setS 1 1) d2967 = true := rfl
private def d2962_l1 : List DesubTree := d2967 :: d2962_l2
private theorem d2962_l1_ok : checkDesubChildren certSigmaS1Tbl h2950_st (A0.setP 0 2) 1 T 1 d2962_l1 = true := checkDesubChildren_cons_of d2967_ok d2962_l2_ok
private def d2968 : DesubTree := (DG 0 0)
private theorem d2968_ok : checkDesubTree certSigmaS1Tbl h2950_st ((A0.setP 0 2).setS 1 0) d2968 = true := rfl
private def d2962_l0 : List DesubTree := d2968 :: d2962_l1
private theorem d2962_l0_ok : checkDesubChildren certSigmaS1Tbl h2950_st (A0.setP 0 2) 1 T 0 d2962_l0 = true := checkDesubChildren_cons_of d2968_ok d2962_l1_ok
private def d2962 : DesubTree := BS 1 d2962_l0
private theorem d2962_ok : checkDesubTree certSigmaS1Tbl h2950_st (A0.setP 0 2) d2962 = true := checkDesubTree_branchS_of rfl d2962_l0_ok
private def d2951_l2 : List DesubTree := d2962 :: d2951_l3
private theorem d2951_l2_ok : checkDesubChildren certSigmaS1Tbl h2950_st A0 0 F 2 d2951_l2 = true := checkDesubChildren_cons_of d2962_ok d2951_l3_ok
private def d2969_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2969_tl_ok : checkDesubChildren certSigmaS1Tbl h2950_st (A0.setP 0 1) 1 T 4 d2969_tl = true := rfl
private def d2970 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2970_ok : checkDesubTree certSigmaS1Tbl h2950_st ((A0.setP 0 1).setS 1 3) d2970 = true := rfl
private def d2969_l3 : List DesubTree := d2970 :: d2969_tl
private theorem d2969_l3_ok : checkDesubChildren certSigmaS1Tbl h2950_st (A0.setP 0 1) 1 T 3 d2969_l3 = true := checkDesubChildren_cons_of d2970_ok d2969_tl_ok
private def d2971 : DesubTree := (DG 0 0)
private theorem d2971_ok : checkDesubTree certSigmaS1Tbl h2950_st ((A0.setP 0 1).setS 1 2) d2971 = true := rfl
private def d2969_l2 : List DesubTree := d2971 :: d2969_l3
private theorem d2969_l2_ok : checkDesubChildren certSigmaS1Tbl h2950_st (A0.setP 0 1) 1 T 2 d2969_l2 = true := checkDesubChildren_cons_of d2971_ok d2969_l3_ok
private def d2972 : DesubTree := (DG 0 0)
private theorem d2972_ok : checkDesubTree certSigmaS1Tbl h2950_st ((A0.setP 0 1).setS 1 1) d2972 = true := rfl
private def d2969_l1 : List DesubTree := d2972 :: d2969_l2
private theorem d2969_l1_ok : checkDesubChildren certSigmaS1Tbl h2950_st (A0.setP 0 1) 1 T 1 d2969_l1 = true := checkDesubChildren_cons_of d2972_ok d2969_l2_ok
private def d2973 : DesubTree := (DG 0 0)
private theorem d2973_ok : checkDesubTree certSigmaS1Tbl h2950_st ((A0.setP 0 1).setS 1 0) d2973 = true := rfl
private def d2969_l0 : List DesubTree := d2973 :: d2969_l1
private theorem d2969_l0_ok : checkDesubChildren certSigmaS1Tbl h2950_st (A0.setP 0 1) 1 T 0 d2969_l0 = true := checkDesubChildren_cons_of d2973_ok d2969_l1_ok
private def d2969 : DesubTree := BS 1 d2969_l0
private theorem d2969_ok : checkDesubTree certSigmaS1Tbl h2950_st (A0.setP 0 1) d2969 = true := checkDesubTree_branchS_of rfl d2969_l0_ok
private def d2951_l1 : List DesubTree := d2969 :: d2951_l2
private theorem d2951_l1_ok : checkDesubChildren certSigmaS1Tbl h2950_st A0 0 F 1 d2951_l1 = true := checkDesubChildren_cons_of d2969_ok d2951_l2_ok
private def d2974 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2974_ok : checkDesubTree certSigmaS1Tbl h2950_st (A0.setP 0 0) d2974 = true := rfl
private def d2951_l0 : List DesubTree := d2974 :: d2951_l1
private theorem d2951_l0_ok : checkDesubChildren certSigmaS1Tbl h2950_st A0 0 F 0 d2951_l0 = true := checkDesubChildren_cons_of d2974_ok d2951_l1_ok
private def d2951 : DesubTree := BP 0 d2951_l0
private theorem d2951_ok : checkDesubTree certSigmaS1Tbl h2950_st A0 d2951 = true := checkDesubTree_branchP_of rfl d2951_l0_ok
private def h2950 : HereWit := HD d2951
private theorem h2950_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,F,F,T,T,F,F,T,F] h2950 = true := checkHereWit_deadDesub_of (st' := h2950_st) rfl d2951_ok
private def h2976_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F]] [] [])] 7)
private def d2977_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d2977_tl_ok : checkDesubChildren certSigmaS1Tbl h2976_st A0 0 F 8 d2977_tl = true := rfl
private def d2978 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2978_ok : checkDesubTree certSigmaS1Tbl h2976_st (A0.setP 0 7) d2978 = true := rfl
private def d2977_l7 : List DesubTree := d2978 :: d2977_tl
private theorem d2977_l7_ok : checkDesubChildren certSigmaS1Tbl h2976_st A0 0 F 7 d2977_l7 = true := checkDesubChildren_cons_of d2978_ok d2977_tl_ok
private def d2979 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2979_ok : checkDesubTree certSigmaS1Tbl h2976_st (A0.setP 0 6) d2979 = true := rfl
private def d2977_l6 : List DesubTree := d2979 :: d2977_l7
private theorem d2977_l6_ok : checkDesubChildren certSigmaS1Tbl h2976_st A0 0 F 6 d2977_l6 = true := checkDesubChildren_cons_of d2979_ok d2977_l7_ok
private def d2980 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d2980_ok : checkDesubTree certSigmaS1Tbl h2976_st (A0.setP 0 5) d2980 = true := rfl
private def d2977_l5 : List DesubTree := d2980 :: d2977_l6
private theorem d2977_l5_ok : checkDesubChildren certSigmaS1Tbl h2976_st A0 0 F 5 d2977_l5 = true := checkDesubChildren_cons_of d2980_ok d2977_l6_ok
private def d2981 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d2981_ok : checkDesubTree certSigmaS1Tbl h2976_st (A0.setP 0 4) d2981 = true := rfl
private def d2977_l4 : List DesubTree := d2981 :: d2977_l5
private theorem d2977_l4_ok : checkDesubChildren certSigmaS1Tbl h2976_st A0 0 F 4 d2977_l4 = true := checkDesubChildren_cons_of d2981_ok d2977_l5_ok
private def d2982_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2982_tl_ok : checkDesubChildren certSigmaS1Tbl h2976_st (A0.setP 0 3) 1 T 5 d2982_tl = true := rfl
private def d2983 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2983_ok : checkDesubTree certSigmaS1Tbl h2976_st ((A0.setP 0 3).setS 1 4) d2983 = true := rfl
private def d2982_l4 : List DesubTree := d2983 :: d2982_tl
private theorem d2982_l4_ok : checkDesubChildren certSigmaS1Tbl h2976_st (A0.setP 0 3) 1 T 4 d2982_l4 = true := checkDesubChildren_cons_of d2983_ok d2982_tl_ok
private def d2984 : DesubTree := (DG 0 0)
private theorem d2984_ok : checkDesubTree certSigmaS1Tbl h2976_st ((A0.setP 0 3).setS 1 3) d2984 = true := rfl
private def d2982_l3 : List DesubTree := d2984 :: d2982_l4
private theorem d2982_l3_ok : checkDesubChildren certSigmaS1Tbl h2976_st (A0.setP 0 3) 1 T 3 d2982_l3 = true := checkDesubChildren_cons_of d2984_ok d2982_l4_ok
private def d2985 : DesubTree := (DG 0 0)
private theorem d2985_ok : checkDesubTree certSigmaS1Tbl h2976_st ((A0.setP 0 3).setS 1 2) d2985 = true := rfl
private def d2982_l2 : List DesubTree := d2985 :: d2982_l3
private theorem d2982_l2_ok : checkDesubChildren certSigmaS1Tbl h2976_st (A0.setP 0 3) 1 T 2 d2982_l2 = true := checkDesubChildren_cons_of d2985_ok d2982_l3_ok
private def d2986 : DesubTree := (DG 0 0)
private theorem d2986_ok : checkDesubTree certSigmaS1Tbl h2976_st ((A0.setP 0 3).setS 1 1) d2986 = true := rfl
private def d2982_l1 : List DesubTree := d2986 :: d2982_l2
private theorem d2982_l1_ok : checkDesubChildren certSigmaS1Tbl h2976_st (A0.setP 0 3) 1 T 1 d2982_l1 = true := checkDesubChildren_cons_of d2986_ok d2982_l2_ok
private def d2987 : DesubTree := (DG 0 0)
private theorem d2987_ok : checkDesubTree certSigmaS1Tbl h2976_st ((A0.setP 0 3).setS 1 0) d2987 = true := rfl
private def d2982_l0 : List DesubTree := d2987 :: d2982_l1
private theorem d2982_l0_ok : checkDesubChildren certSigmaS1Tbl h2976_st (A0.setP 0 3) 1 T 0 d2982_l0 = true := checkDesubChildren_cons_of d2987_ok d2982_l1_ok
private def d2982 : DesubTree := BS 1 d2982_l0
private theorem d2982_ok : checkDesubTree certSigmaS1Tbl h2976_st (A0.setP 0 3) d2982 = true := checkDesubTree_branchS_of rfl d2982_l0_ok
private def d2977_l3 : List DesubTree := d2982 :: d2977_l4
private theorem d2977_l3_ok : checkDesubChildren certSigmaS1Tbl h2976_st A0 0 F 3 d2977_l3 = true := checkDesubChildren_cons_of d2982_ok d2977_l4_ok
private def d2988_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d2988_tl_ok : checkDesubChildren certSigmaS1Tbl h2976_st (A0.setP 0 2) 1 T 6 d2988_tl = true := rfl
private def d2989 : DesubTree := (DG 0 0)
private theorem d2989_ok : checkDesubTree certSigmaS1Tbl h2976_st ((A0.setP 0 2).setS 1 5) d2989 = true := rfl
private def d2988_l5 : List DesubTree := d2989 :: d2988_tl
private theorem d2988_l5_ok : checkDesubChildren certSigmaS1Tbl h2976_st (A0.setP 0 2) 1 T 5 d2988_l5 = true := checkDesubChildren_cons_of d2989_ok d2988_tl_ok
private def d2990 : DesubTree := (DG 0 0)
private theorem d2990_ok : checkDesubTree certSigmaS1Tbl h2976_st ((A0.setP 0 2).setS 1 4) d2990 = true := rfl
private def d2988_l4 : List DesubTree := d2990 :: d2988_l5
private theorem d2988_l4_ok : checkDesubChildren certSigmaS1Tbl h2976_st (A0.setP 0 2) 1 T 4 d2988_l4 = true := checkDesubChildren_cons_of d2990_ok d2988_l5_ok
private def d2991 : DesubTree := (DG 0 0)
private theorem d2991_ok : checkDesubTree certSigmaS1Tbl h2976_st ((A0.setP 0 2).setS 1 3) d2991 = true := rfl
private def d2988_l3 : List DesubTree := d2991 :: d2988_l4
private theorem d2988_l3_ok : checkDesubChildren certSigmaS1Tbl h2976_st (A0.setP 0 2) 1 T 3 d2988_l3 = true := checkDesubChildren_cons_of d2991_ok d2988_l4_ok
private def d2992 : DesubTree := (DG 0 0)
private theorem d2992_ok : checkDesubTree certSigmaS1Tbl h2976_st ((A0.setP 0 2).setS 1 2) d2992 = true := rfl
private def d2988_l2 : List DesubTree := d2992 :: d2988_l3
private theorem d2988_l2_ok : checkDesubChildren certSigmaS1Tbl h2976_st (A0.setP 0 2) 1 T 2 d2988_l2 = true := checkDesubChildren_cons_of d2992_ok d2988_l3_ok
private def d2993 : DesubTree := (DG 0 0)
private theorem d2993_ok : checkDesubTree certSigmaS1Tbl h2976_st ((A0.setP 0 2).setS 1 1) d2993 = true := rfl
private def d2988_l1 : List DesubTree := d2993 :: d2988_l2
private theorem d2988_l1_ok : checkDesubChildren certSigmaS1Tbl h2976_st (A0.setP 0 2) 1 T 1 d2988_l1 = true := checkDesubChildren_cons_of d2993_ok d2988_l2_ok
private def d2994 : DesubTree := (DG 0 0)
private theorem d2994_ok : checkDesubTree certSigmaS1Tbl h2976_st ((A0.setP 0 2).setS 1 0) d2994 = true := rfl
private def d2988_l0 : List DesubTree := d2994 :: d2988_l1
private theorem d2988_l0_ok : checkDesubChildren certSigmaS1Tbl h2976_st (A0.setP 0 2) 1 T 0 d2988_l0 = true := checkDesubChildren_cons_of d2994_ok d2988_l1_ok
private def d2988 : DesubTree := BS 1 d2988_l0
private theorem d2988_ok : checkDesubTree certSigmaS1Tbl h2976_st (A0.setP 0 2) d2988 = true := checkDesubTree_branchS_of rfl d2988_l0_ok
private def d2977_l2 : List DesubTree := d2988 :: d2977_l3
private theorem d2977_l2_ok : checkDesubChildren certSigmaS1Tbl h2976_st A0 0 F 2 d2977_l2 = true := checkDesubChildren_cons_of d2988_ok d2977_l3_ok
private def d2995_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d2995_tl_ok : checkDesubChildren certSigmaS1Tbl h2976_st (A0.setP 0 1) 1 T 4 d2995_tl = true := rfl
private def d2996 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d2996_ok : checkDesubTree certSigmaS1Tbl h2976_st ((A0.setP 0 1).setS 1 3) d2996 = true := rfl
private def d2995_l3 : List DesubTree := d2996 :: d2995_tl
private theorem d2995_l3_ok : checkDesubChildren certSigmaS1Tbl h2976_st (A0.setP 0 1) 1 T 3 d2995_l3 = true := checkDesubChildren_cons_of d2996_ok d2995_tl_ok
private def d2997 : DesubTree := (DG 0 0)
private theorem d2997_ok : checkDesubTree certSigmaS1Tbl h2976_st ((A0.setP 0 1).setS 1 2) d2997 = true := rfl
private def d2995_l2 : List DesubTree := d2997 :: d2995_l3
private theorem d2995_l2_ok : checkDesubChildren certSigmaS1Tbl h2976_st (A0.setP 0 1) 1 T 2 d2995_l2 = true := checkDesubChildren_cons_of d2997_ok d2995_l3_ok
private def d2998 : DesubTree := (DG 0 0)
private theorem d2998_ok : checkDesubTree certSigmaS1Tbl h2976_st ((A0.setP 0 1).setS 1 1) d2998 = true := rfl
private def d2995_l1 : List DesubTree := d2998 :: d2995_l2
private theorem d2995_l1_ok : checkDesubChildren certSigmaS1Tbl h2976_st (A0.setP 0 1) 1 T 1 d2995_l1 = true := checkDesubChildren_cons_of d2998_ok d2995_l2_ok
private def d2999 : DesubTree := (DG 0 0)
private theorem d2999_ok : checkDesubTree certSigmaS1Tbl h2976_st ((A0.setP 0 1).setS 1 0) d2999 = true := rfl
private def d2995_l0 : List DesubTree := d2999 :: d2995_l1
private theorem d2995_l0_ok : checkDesubChildren certSigmaS1Tbl h2976_st (A0.setP 0 1) 1 T 0 d2995_l0 = true := checkDesubChildren_cons_of d2999_ok d2995_l1_ok
private def d2995 : DesubTree := BS 1 d2995_l0
private theorem d2995_ok : checkDesubTree certSigmaS1Tbl h2976_st (A0.setP 0 1) d2995 = true := checkDesubTree_branchS_of rfl d2995_l0_ok
private def d2977_l1 : List DesubTree := d2995 :: d2977_l2
private theorem d2977_l1_ok : checkDesubChildren certSigmaS1Tbl h2976_st A0 0 F 1 d2977_l1 = true := checkDesubChildren_cons_of d2995_ok d2977_l2_ok
private def d3000 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3000_ok : checkDesubTree certSigmaS1Tbl h2976_st (A0.setP 0 0) d3000 = true := rfl
private def d2977_l0 : List DesubTree := d3000 :: d2977_l1
private theorem d2977_l0_ok : checkDesubChildren certSigmaS1Tbl h2976_st A0 0 F 0 d2977_l0 = true := checkDesubChildren_cons_of d3000_ok d2977_l1_ok
private def d2977 : DesubTree := BP 0 d2977_l0
private theorem d2977_ok : checkDesubTree certSigmaS1Tbl h2976_st A0 d2977 = true := checkDesubTree_branchP_of rfl d2977_l0_ok
private def h2976 : HereWit := HD d2977
private theorem h2976_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,F,F,T,T,F,F,T,F,F] h2976 = true := checkHereWit_deadDesub_of (st' := h2976_st) rfl d2977_ok
private def t3001 : ShortTree := PF
private theorem t3001_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,T,F,F,T,F,F,F] t3001 = true := rfl
private def h3003_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T]] [] [])] 7)
private def d3004_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d3004_tl_ok : checkDesubChildren certSigmaS1Tbl h3003_st A0 0 F 8 d3004_tl = true := rfl
private def d3005 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3005_ok : checkDesubTree certSigmaS1Tbl h3003_st (A0.setP 0 7) d3005 = true := rfl
private def d3004_l7 : List DesubTree := d3005 :: d3004_tl
private theorem d3004_l7_ok : checkDesubChildren certSigmaS1Tbl h3003_st A0 0 F 7 d3004_l7 = true := checkDesubChildren_cons_of d3005_ok d3004_tl_ok
private def d3006 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3006_ok : checkDesubTree certSigmaS1Tbl h3003_st (A0.setP 0 6) d3006 = true := rfl
private def d3004_l6 : List DesubTree := d3006 :: d3004_l7
private theorem d3004_l6_ok : checkDesubChildren certSigmaS1Tbl h3003_st A0 0 F 6 d3004_l6 = true := checkDesubChildren_cons_of d3006_ok d3004_l7_ok
private def d3007 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3007_ok : checkDesubTree certSigmaS1Tbl h3003_st (A0.setP 0 5) d3007 = true := rfl
private def d3004_l5 : List DesubTree := d3007 :: d3004_l6
private theorem d3004_l5_ok : checkDesubChildren certSigmaS1Tbl h3003_st A0 0 F 5 d3004_l5 = true := checkDesubChildren_cons_of d3007_ok d3004_l6_ok
private def d3008 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d3008_ok : checkDesubTree certSigmaS1Tbl h3003_st (A0.setP 0 4) d3008 = true := rfl
private def d3004_l4 : List DesubTree := d3008 :: d3004_l5
private theorem d3004_l4_ok : checkDesubChildren certSigmaS1Tbl h3003_st A0 0 F 4 d3004_l4 = true := checkDesubChildren_cons_of d3008_ok d3004_l5_ok
private def d3009_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3009_tl_ok : checkDesubChildren certSigmaS1Tbl h3003_st (A0.setP 0 3) 1 T 5 d3009_tl = true := rfl
private def d3010 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3010_ok : checkDesubTree certSigmaS1Tbl h3003_st ((A0.setP 0 3).setS 1 4) d3010 = true := rfl
private def d3009_l4 : List DesubTree := d3010 :: d3009_tl
private theorem d3009_l4_ok : checkDesubChildren certSigmaS1Tbl h3003_st (A0.setP 0 3) 1 T 4 d3009_l4 = true := checkDesubChildren_cons_of d3010_ok d3009_tl_ok
private def d3011 : DesubTree := (DG 0 0)
private theorem d3011_ok : checkDesubTree certSigmaS1Tbl h3003_st ((A0.setP 0 3).setS 1 3) d3011 = true := rfl
private def d3009_l3 : List DesubTree := d3011 :: d3009_l4
private theorem d3009_l3_ok : checkDesubChildren certSigmaS1Tbl h3003_st (A0.setP 0 3) 1 T 3 d3009_l3 = true := checkDesubChildren_cons_of d3011_ok d3009_l4_ok
private def d3012 : DesubTree := (DG 0 0)
private theorem d3012_ok : checkDesubTree certSigmaS1Tbl h3003_st ((A0.setP 0 3).setS 1 2) d3012 = true := rfl
private def d3009_l2 : List DesubTree := d3012 :: d3009_l3
private theorem d3009_l2_ok : checkDesubChildren certSigmaS1Tbl h3003_st (A0.setP 0 3) 1 T 2 d3009_l2 = true := checkDesubChildren_cons_of d3012_ok d3009_l3_ok
private def d3013 : DesubTree := (DG 0 0)
private theorem d3013_ok : checkDesubTree certSigmaS1Tbl h3003_st ((A0.setP 0 3).setS 1 1) d3013 = true := rfl
private def d3009_l1 : List DesubTree := d3013 :: d3009_l2
private theorem d3009_l1_ok : checkDesubChildren certSigmaS1Tbl h3003_st (A0.setP 0 3) 1 T 1 d3009_l1 = true := checkDesubChildren_cons_of d3013_ok d3009_l2_ok
private def d3014 : DesubTree := (DG 0 0)
private theorem d3014_ok : checkDesubTree certSigmaS1Tbl h3003_st ((A0.setP 0 3).setS 1 0) d3014 = true := rfl
private def d3009_l0 : List DesubTree := d3014 :: d3009_l1
private theorem d3009_l0_ok : checkDesubChildren certSigmaS1Tbl h3003_st (A0.setP 0 3) 1 T 0 d3009_l0 = true := checkDesubChildren_cons_of d3014_ok d3009_l1_ok
private def d3009 : DesubTree := BS 1 d3009_l0
private theorem d3009_ok : checkDesubTree certSigmaS1Tbl h3003_st (A0.setP 0 3) d3009 = true := checkDesubTree_branchS_of rfl d3009_l0_ok
private def d3004_l3 : List DesubTree := d3009 :: d3004_l4
private theorem d3004_l3_ok : checkDesubChildren certSigmaS1Tbl h3003_st A0 0 F 3 d3004_l3 = true := checkDesubChildren_cons_of d3009_ok d3004_l4_ok
private def d3015_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d3015_tl_ok : checkDesubChildren certSigmaS1Tbl h3003_st (A0.setP 0 2) 1 T 6 d3015_tl = true := rfl
private def d3016 : DesubTree := (DG 0 0)
private theorem d3016_ok : checkDesubTree certSigmaS1Tbl h3003_st ((A0.setP 0 2).setS 1 5) d3016 = true := rfl
private def d3015_l5 : List DesubTree := d3016 :: d3015_tl
private theorem d3015_l5_ok : checkDesubChildren certSigmaS1Tbl h3003_st (A0.setP 0 2) 1 T 5 d3015_l5 = true := checkDesubChildren_cons_of d3016_ok d3015_tl_ok
private def d3017 : DesubTree := (DG 0 0)
private theorem d3017_ok : checkDesubTree certSigmaS1Tbl h3003_st ((A0.setP 0 2).setS 1 4) d3017 = true := rfl
private def d3015_l4 : List DesubTree := d3017 :: d3015_l5
private theorem d3015_l4_ok : checkDesubChildren certSigmaS1Tbl h3003_st (A0.setP 0 2) 1 T 4 d3015_l4 = true := checkDesubChildren_cons_of d3017_ok d3015_l5_ok
private def d3018 : DesubTree := (DG 0 0)
private theorem d3018_ok : checkDesubTree certSigmaS1Tbl h3003_st ((A0.setP 0 2).setS 1 3) d3018 = true := rfl
private def d3015_l3 : List DesubTree := d3018 :: d3015_l4
private theorem d3015_l3_ok : checkDesubChildren certSigmaS1Tbl h3003_st (A0.setP 0 2) 1 T 3 d3015_l3 = true := checkDesubChildren_cons_of d3018_ok d3015_l4_ok
private def d3019 : DesubTree := (DG 0 0)
private theorem d3019_ok : checkDesubTree certSigmaS1Tbl h3003_st ((A0.setP 0 2).setS 1 2) d3019 = true := rfl
private def d3015_l2 : List DesubTree := d3019 :: d3015_l3
private theorem d3015_l2_ok : checkDesubChildren certSigmaS1Tbl h3003_st (A0.setP 0 2) 1 T 2 d3015_l2 = true := checkDesubChildren_cons_of d3019_ok d3015_l3_ok
private def d3020 : DesubTree := (DG 0 0)
private theorem d3020_ok : checkDesubTree certSigmaS1Tbl h3003_st ((A0.setP 0 2).setS 1 1) d3020 = true := rfl
private def d3015_l1 : List DesubTree := d3020 :: d3015_l2
private theorem d3015_l1_ok : checkDesubChildren certSigmaS1Tbl h3003_st (A0.setP 0 2) 1 T 1 d3015_l1 = true := checkDesubChildren_cons_of d3020_ok d3015_l2_ok
private def d3021 : DesubTree := (DG 0 0)
private theorem d3021_ok : checkDesubTree certSigmaS1Tbl h3003_st ((A0.setP 0 2).setS 1 0) d3021 = true := rfl
private def d3015_l0 : List DesubTree := d3021 :: d3015_l1
private theorem d3015_l0_ok : checkDesubChildren certSigmaS1Tbl h3003_st (A0.setP 0 2) 1 T 0 d3015_l0 = true := checkDesubChildren_cons_of d3021_ok d3015_l1_ok
private def d3015 : DesubTree := BS 1 d3015_l0
private theorem d3015_ok : checkDesubTree certSigmaS1Tbl h3003_st (A0.setP 0 2) d3015 = true := checkDesubTree_branchS_of rfl d3015_l0_ok
private def d3004_l2 : List DesubTree := d3015 :: d3004_l3
private theorem d3004_l2_ok : checkDesubChildren certSigmaS1Tbl h3003_st A0 0 F 2 d3004_l2 = true := checkDesubChildren_cons_of d3015_ok d3004_l3_ok
private def d3022_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3022_tl_ok : checkDesubChildren certSigmaS1Tbl h3003_st (A0.setP 0 1) 1 T 4 d3022_tl = true := rfl
private def d3023 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3023_ok : checkDesubTree certSigmaS1Tbl h3003_st ((A0.setP 0 1).setS 1 3) d3023 = true := rfl
private def d3022_l3 : List DesubTree := d3023 :: d3022_tl
private theorem d3022_l3_ok : checkDesubChildren certSigmaS1Tbl h3003_st (A0.setP 0 1) 1 T 3 d3022_l3 = true := checkDesubChildren_cons_of d3023_ok d3022_tl_ok
private def d3024 : DesubTree := (DG 0 0)
private theorem d3024_ok : checkDesubTree certSigmaS1Tbl h3003_st ((A0.setP 0 1).setS 1 2) d3024 = true := rfl
private def d3022_l2 : List DesubTree := d3024 :: d3022_l3
private theorem d3022_l2_ok : checkDesubChildren certSigmaS1Tbl h3003_st (A0.setP 0 1) 1 T 2 d3022_l2 = true := checkDesubChildren_cons_of d3024_ok d3022_l3_ok
private def d3025 : DesubTree := (DG 0 0)
private theorem d3025_ok : checkDesubTree certSigmaS1Tbl h3003_st ((A0.setP 0 1).setS 1 1) d3025 = true := rfl
private def d3022_l1 : List DesubTree := d3025 :: d3022_l2
private theorem d3022_l1_ok : checkDesubChildren certSigmaS1Tbl h3003_st (A0.setP 0 1) 1 T 1 d3022_l1 = true := checkDesubChildren_cons_of d3025_ok d3022_l2_ok
private def d3026 : DesubTree := (DG 0 0)
private theorem d3026_ok : checkDesubTree certSigmaS1Tbl h3003_st ((A0.setP 0 1).setS 1 0) d3026 = true := rfl
private def d3022_l0 : List DesubTree := d3026 :: d3022_l1
private theorem d3022_l0_ok : checkDesubChildren certSigmaS1Tbl h3003_st (A0.setP 0 1) 1 T 0 d3022_l0 = true := checkDesubChildren_cons_of d3026_ok d3022_l1_ok
private def d3022 : DesubTree := BS 1 d3022_l0
private theorem d3022_ok : checkDesubTree certSigmaS1Tbl h3003_st (A0.setP 0 1) d3022 = true := checkDesubTree_branchS_of rfl d3022_l0_ok
private def d3004_l1 : List DesubTree := d3022 :: d3004_l2
private theorem d3004_l1_ok : checkDesubChildren certSigmaS1Tbl h3003_st A0 0 F 1 d3004_l1 = true := checkDesubChildren_cons_of d3022_ok d3004_l2_ok
private def d3027 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3027_ok : checkDesubTree certSigmaS1Tbl h3003_st (A0.setP 0 0) d3027 = true := rfl
private def d3004_l0 : List DesubTree := d3027 :: d3004_l1
private theorem d3004_l0_ok : checkDesubChildren certSigmaS1Tbl h3003_st A0 0 F 0 d3004_l0 = true := checkDesubChildren_cons_of d3027_ok d3004_l1_ok
private def d3004 : DesubTree := BP 0 d3004_l0
private theorem d3004_ok : checkDesubTree certSigmaS1Tbl h3003_st A0 d3004 = true := checkDesubTree_branchP_of rfl d3004_l0_ok
private def h3003 : HereWit := HD d3004
private theorem h3003_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,F,F,T,T,F,F,T,F,F,T] h3003 = true := checkHereWit_deadDesub_of (st' := h3003_st) rfl d3004_ok
private def h3029_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T,F]] [] [])] 7)
private def d3030_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d3030_tl_ok : checkDesubChildren certSigmaS1Tbl h3029_st A0 0 F 8 d3030_tl = true := rfl
private def d3031 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3031_ok : checkDesubTree certSigmaS1Tbl h3029_st (A0.setP 0 7) d3031 = true := rfl
private def d3030_l7 : List DesubTree := d3031 :: d3030_tl
private theorem d3030_l7_ok : checkDesubChildren certSigmaS1Tbl h3029_st A0 0 F 7 d3030_l7 = true := checkDesubChildren_cons_of d3031_ok d3030_tl_ok
private def d3032 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3032_ok : checkDesubTree certSigmaS1Tbl h3029_st (A0.setP 0 6) d3032 = true := rfl
private def d3030_l6 : List DesubTree := d3032 :: d3030_l7
private theorem d3030_l6_ok : checkDesubChildren certSigmaS1Tbl h3029_st A0 0 F 6 d3030_l6 = true := checkDesubChildren_cons_of d3032_ok d3030_l7_ok
private def d3033 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3033_ok : checkDesubTree certSigmaS1Tbl h3029_st (A0.setP 0 5) d3033 = true := rfl
private def d3030_l5 : List DesubTree := d3033 :: d3030_l6
private theorem d3030_l5_ok : checkDesubChildren certSigmaS1Tbl h3029_st A0 0 F 5 d3030_l5 = true := checkDesubChildren_cons_of d3033_ok d3030_l6_ok
private def d3034 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d3034_ok : checkDesubTree certSigmaS1Tbl h3029_st (A0.setP 0 4) d3034 = true := rfl
private def d3030_l4 : List DesubTree := d3034 :: d3030_l5
private theorem d3030_l4_ok : checkDesubChildren certSigmaS1Tbl h3029_st A0 0 F 4 d3030_l4 = true := checkDesubChildren_cons_of d3034_ok d3030_l5_ok
private def d3035_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3035_tl_ok : checkDesubChildren certSigmaS1Tbl h3029_st (A0.setP 0 3) 1 T 5 d3035_tl = true := rfl
private def d3036 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3036_ok : checkDesubTree certSigmaS1Tbl h3029_st ((A0.setP 0 3).setS 1 4) d3036 = true := rfl
private def d3035_l4 : List DesubTree := d3036 :: d3035_tl
private theorem d3035_l4_ok : checkDesubChildren certSigmaS1Tbl h3029_st (A0.setP 0 3) 1 T 4 d3035_l4 = true := checkDesubChildren_cons_of d3036_ok d3035_tl_ok
private def d3037 : DesubTree := (DG 0 0)
private theorem d3037_ok : checkDesubTree certSigmaS1Tbl h3029_st ((A0.setP 0 3).setS 1 3) d3037 = true := rfl
private def d3035_l3 : List DesubTree := d3037 :: d3035_l4
private theorem d3035_l3_ok : checkDesubChildren certSigmaS1Tbl h3029_st (A0.setP 0 3) 1 T 3 d3035_l3 = true := checkDesubChildren_cons_of d3037_ok d3035_l4_ok
private def d3038 : DesubTree := (DG 0 0)
private theorem d3038_ok : checkDesubTree certSigmaS1Tbl h3029_st ((A0.setP 0 3).setS 1 2) d3038 = true := rfl
private def d3035_l2 : List DesubTree := d3038 :: d3035_l3
private theorem d3035_l2_ok : checkDesubChildren certSigmaS1Tbl h3029_st (A0.setP 0 3) 1 T 2 d3035_l2 = true := checkDesubChildren_cons_of d3038_ok d3035_l3_ok
private def d3039 : DesubTree := (DG 0 0)
private theorem d3039_ok : checkDesubTree certSigmaS1Tbl h3029_st ((A0.setP 0 3).setS 1 1) d3039 = true := rfl
private def d3035_l1 : List DesubTree := d3039 :: d3035_l2
private theorem d3035_l1_ok : checkDesubChildren certSigmaS1Tbl h3029_st (A0.setP 0 3) 1 T 1 d3035_l1 = true := checkDesubChildren_cons_of d3039_ok d3035_l2_ok
private def d3040 : DesubTree := (DG 0 0)
private theorem d3040_ok : checkDesubTree certSigmaS1Tbl h3029_st ((A0.setP 0 3).setS 1 0) d3040 = true := rfl
private def d3035_l0 : List DesubTree := d3040 :: d3035_l1
private theorem d3035_l0_ok : checkDesubChildren certSigmaS1Tbl h3029_st (A0.setP 0 3) 1 T 0 d3035_l0 = true := checkDesubChildren_cons_of d3040_ok d3035_l1_ok
private def d3035 : DesubTree := BS 1 d3035_l0
private theorem d3035_ok : checkDesubTree certSigmaS1Tbl h3029_st (A0.setP 0 3) d3035 = true := checkDesubTree_branchS_of rfl d3035_l0_ok
private def d3030_l3 : List DesubTree := d3035 :: d3030_l4
private theorem d3030_l3_ok : checkDesubChildren certSigmaS1Tbl h3029_st A0 0 F 3 d3030_l3 = true := checkDesubChildren_cons_of d3035_ok d3030_l4_ok
private def d3041_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d3041_tl_ok : checkDesubChildren certSigmaS1Tbl h3029_st (A0.setP 0 2) 1 T 6 d3041_tl = true := rfl
private def d3042 : DesubTree := (DG 0 0)
private theorem d3042_ok : checkDesubTree certSigmaS1Tbl h3029_st ((A0.setP 0 2).setS 1 5) d3042 = true := rfl
private def d3041_l5 : List DesubTree := d3042 :: d3041_tl
private theorem d3041_l5_ok : checkDesubChildren certSigmaS1Tbl h3029_st (A0.setP 0 2) 1 T 5 d3041_l5 = true := checkDesubChildren_cons_of d3042_ok d3041_tl_ok
private def d3043 : DesubTree := (DG 0 0)
private theorem d3043_ok : checkDesubTree certSigmaS1Tbl h3029_st ((A0.setP 0 2).setS 1 4) d3043 = true := rfl
private def d3041_l4 : List DesubTree := d3043 :: d3041_l5
private theorem d3041_l4_ok : checkDesubChildren certSigmaS1Tbl h3029_st (A0.setP 0 2) 1 T 4 d3041_l4 = true := checkDesubChildren_cons_of d3043_ok d3041_l5_ok
private def d3044 : DesubTree := (DG 0 0)
private theorem d3044_ok : checkDesubTree certSigmaS1Tbl h3029_st ((A0.setP 0 2).setS 1 3) d3044 = true := rfl
private def d3041_l3 : List DesubTree := d3044 :: d3041_l4
private theorem d3041_l3_ok : checkDesubChildren certSigmaS1Tbl h3029_st (A0.setP 0 2) 1 T 3 d3041_l3 = true := checkDesubChildren_cons_of d3044_ok d3041_l4_ok
private def d3045 : DesubTree := (DG 0 0)
private theorem d3045_ok : checkDesubTree certSigmaS1Tbl h3029_st ((A0.setP 0 2).setS 1 2) d3045 = true := rfl
private def d3041_l2 : List DesubTree := d3045 :: d3041_l3
private theorem d3041_l2_ok : checkDesubChildren certSigmaS1Tbl h3029_st (A0.setP 0 2) 1 T 2 d3041_l2 = true := checkDesubChildren_cons_of d3045_ok d3041_l3_ok
private def d3046 : DesubTree := (DG 0 0)
private theorem d3046_ok : checkDesubTree certSigmaS1Tbl h3029_st ((A0.setP 0 2).setS 1 1) d3046 = true := rfl
private def d3041_l1 : List DesubTree := d3046 :: d3041_l2
private theorem d3041_l1_ok : checkDesubChildren certSigmaS1Tbl h3029_st (A0.setP 0 2) 1 T 1 d3041_l1 = true := checkDesubChildren_cons_of d3046_ok d3041_l2_ok
private def d3047 : DesubTree := (DG 0 0)
private theorem d3047_ok : checkDesubTree certSigmaS1Tbl h3029_st ((A0.setP 0 2).setS 1 0) d3047 = true := rfl
private def d3041_l0 : List DesubTree := d3047 :: d3041_l1
private theorem d3041_l0_ok : checkDesubChildren certSigmaS1Tbl h3029_st (A0.setP 0 2) 1 T 0 d3041_l0 = true := checkDesubChildren_cons_of d3047_ok d3041_l1_ok
private def d3041 : DesubTree := BS 1 d3041_l0
private theorem d3041_ok : checkDesubTree certSigmaS1Tbl h3029_st (A0.setP 0 2) d3041 = true := checkDesubTree_branchS_of rfl d3041_l0_ok
private def d3030_l2 : List DesubTree := d3041 :: d3030_l3
private theorem d3030_l2_ok : checkDesubChildren certSigmaS1Tbl h3029_st A0 0 F 2 d3030_l2 = true := checkDesubChildren_cons_of d3041_ok d3030_l3_ok
private def d3048_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3048_tl_ok : checkDesubChildren certSigmaS1Tbl h3029_st (A0.setP 0 1) 1 T 4 d3048_tl = true := rfl
private def d3049 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3049_ok : checkDesubTree certSigmaS1Tbl h3029_st ((A0.setP 0 1).setS 1 3) d3049 = true := rfl
private def d3048_l3 : List DesubTree := d3049 :: d3048_tl
private theorem d3048_l3_ok : checkDesubChildren certSigmaS1Tbl h3029_st (A0.setP 0 1) 1 T 3 d3048_l3 = true := checkDesubChildren_cons_of d3049_ok d3048_tl_ok
private def d3050 : DesubTree := (DG 0 0)
private theorem d3050_ok : checkDesubTree certSigmaS1Tbl h3029_st ((A0.setP 0 1).setS 1 2) d3050 = true := rfl
private def d3048_l2 : List DesubTree := d3050 :: d3048_l3
private theorem d3048_l2_ok : checkDesubChildren certSigmaS1Tbl h3029_st (A0.setP 0 1) 1 T 2 d3048_l2 = true := checkDesubChildren_cons_of d3050_ok d3048_l3_ok
private def d3051 : DesubTree := (DG 0 0)
private theorem d3051_ok : checkDesubTree certSigmaS1Tbl h3029_st ((A0.setP 0 1).setS 1 1) d3051 = true := rfl
private def d3048_l1 : List DesubTree := d3051 :: d3048_l2
private theorem d3048_l1_ok : checkDesubChildren certSigmaS1Tbl h3029_st (A0.setP 0 1) 1 T 1 d3048_l1 = true := checkDesubChildren_cons_of d3051_ok d3048_l2_ok
private def d3052 : DesubTree := (DG 0 0)
private theorem d3052_ok : checkDesubTree certSigmaS1Tbl h3029_st ((A0.setP 0 1).setS 1 0) d3052 = true := rfl
private def d3048_l0 : List DesubTree := d3052 :: d3048_l1
private theorem d3048_l0_ok : checkDesubChildren certSigmaS1Tbl h3029_st (A0.setP 0 1) 1 T 0 d3048_l0 = true := checkDesubChildren_cons_of d3052_ok d3048_l1_ok
private def d3048 : DesubTree := BS 1 d3048_l0
private theorem d3048_ok : checkDesubTree certSigmaS1Tbl h3029_st (A0.setP 0 1) d3048 = true := checkDesubTree_branchS_of rfl d3048_l0_ok
private def d3030_l1 : List DesubTree := d3048 :: d3030_l2
private theorem d3030_l1_ok : checkDesubChildren certSigmaS1Tbl h3029_st A0 0 F 1 d3030_l1 = true := checkDesubChildren_cons_of d3048_ok d3030_l2_ok
private def d3053 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3053_ok : checkDesubTree certSigmaS1Tbl h3029_st (A0.setP 0 0) d3053 = true := rfl
private def d3030_l0 : List DesubTree := d3053 :: d3030_l1
private theorem d3030_l0_ok : checkDesubChildren certSigmaS1Tbl h3029_st A0 0 F 0 d3030_l0 = true := checkDesubChildren_cons_of d3053_ok d3030_l1_ok
private def d3030 : DesubTree := BP 0 d3030_l0
private theorem d3030_ok : checkDesubTree certSigmaS1Tbl h3029_st A0 d3030 = true := checkDesubTree_branchP_of rfl d3030_l0_ok
private def h3029 : HereWit := HD d3030
private theorem h3029_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,F,F,T,T,F,F,T,F,F,T,F] h3029 = true := checkHereWit_deadDesub_of (st' := h3029_st) rfl d3030_ok
private def t3028 : ShortTree := SL h3029
private theorem t3028_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,T,F,F,T,F,F,T,F] t3028 = true := checkShortTree_leaf_of rfl h3029_ok
private def h3055_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,F,T,T,F,F,T,F,F,T,T]] [] [])] 7)
private def d3056_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d3056_tl_ok : checkDesubChildren certSigmaS1Tbl h3055_st A0 0 F 8 d3056_tl = true := rfl
private def d3057 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3057_ok : checkDesubTree certSigmaS1Tbl h3055_st (A0.setP 0 7) d3057 = true := rfl
private def d3056_l7 : List DesubTree := d3057 :: d3056_tl
private theorem d3056_l7_ok : checkDesubChildren certSigmaS1Tbl h3055_st A0 0 F 7 d3056_l7 = true := checkDesubChildren_cons_of d3057_ok d3056_tl_ok
private def d3058 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3058_ok : checkDesubTree certSigmaS1Tbl h3055_st (A0.setP 0 6) d3058 = true := rfl
private def d3056_l6 : List DesubTree := d3058 :: d3056_l7
private theorem d3056_l6_ok : checkDesubChildren certSigmaS1Tbl h3055_st A0 0 F 6 d3056_l6 = true := checkDesubChildren_cons_of d3058_ok d3056_l7_ok
private def d3059 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3059_ok : checkDesubTree certSigmaS1Tbl h3055_st (A0.setP 0 5) d3059 = true := rfl
private def d3056_l5 : List DesubTree := d3059 :: d3056_l6
private theorem d3056_l5_ok : checkDesubChildren certSigmaS1Tbl h3055_st A0 0 F 5 d3056_l5 = true := checkDesubChildren_cons_of d3059_ok d3056_l6_ok
private def d3060 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d3060_ok : checkDesubTree certSigmaS1Tbl h3055_st (A0.setP 0 4) d3060 = true := rfl
private def d3056_l4 : List DesubTree := d3060 :: d3056_l5
private theorem d3056_l4_ok : checkDesubChildren certSigmaS1Tbl h3055_st A0 0 F 4 d3056_l4 = true := checkDesubChildren_cons_of d3060_ok d3056_l5_ok
private def d3061_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3061_tl_ok : checkDesubChildren certSigmaS1Tbl h3055_st (A0.setP 0 3) 1 T 5 d3061_tl = true := rfl
private def d3062 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3062_ok : checkDesubTree certSigmaS1Tbl h3055_st ((A0.setP 0 3).setS 1 4) d3062 = true := rfl
private def d3061_l4 : List DesubTree := d3062 :: d3061_tl
private theorem d3061_l4_ok : checkDesubChildren certSigmaS1Tbl h3055_st (A0.setP 0 3) 1 T 4 d3061_l4 = true := checkDesubChildren_cons_of d3062_ok d3061_tl_ok
private def d3063 : DesubTree := (DG 0 0)
private theorem d3063_ok : checkDesubTree certSigmaS1Tbl h3055_st ((A0.setP 0 3).setS 1 3) d3063 = true := rfl
private def d3061_l3 : List DesubTree := d3063 :: d3061_l4
private theorem d3061_l3_ok : checkDesubChildren certSigmaS1Tbl h3055_st (A0.setP 0 3) 1 T 3 d3061_l3 = true := checkDesubChildren_cons_of d3063_ok d3061_l4_ok
private def d3064 : DesubTree := (DG 0 0)
private theorem d3064_ok : checkDesubTree certSigmaS1Tbl h3055_st ((A0.setP 0 3).setS 1 2) d3064 = true := rfl
private def d3061_l2 : List DesubTree := d3064 :: d3061_l3
private theorem d3061_l2_ok : checkDesubChildren certSigmaS1Tbl h3055_st (A0.setP 0 3) 1 T 2 d3061_l2 = true := checkDesubChildren_cons_of d3064_ok d3061_l3_ok
private def d3065 : DesubTree := (DG 0 0)
private theorem d3065_ok : checkDesubTree certSigmaS1Tbl h3055_st ((A0.setP 0 3).setS 1 1) d3065 = true := rfl
private def d3061_l1 : List DesubTree := d3065 :: d3061_l2
private theorem d3061_l1_ok : checkDesubChildren certSigmaS1Tbl h3055_st (A0.setP 0 3) 1 T 1 d3061_l1 = true := checkDesubChildren_cons_of d3065_ok d3061_l2_ok
private def d3066 : DesubTree := (DG 0 0)
private theorem d3066_ok : checkDesubTree certSigmaS1Tbl h3055_st ((A0.setP 0 3).setS 1 0) d3066 = true := rfl
private def d3061_l0 : List DesubTree := d3066 :: d3061_l1
private theorem d3061_l0_ok : checkDesubChildren certSigmaS1Tbl h3055_st (A0.setP 0 3) 1 T 0 d3061_l0 = true := checkDesubChildren_cons_of d3066_ok d3061_l1_ok
private def d3061 : DesubTree := BS 1 d3061_l0
private theorem d3061_ok : checkDesubTree certSigmaS1Tbl h3055_st (A0.setP 0 3) d3061 = true := checkDesubTree_branchS_of rfl d3061_l0_ok
private def d3056_l3 : List DesubTree := d3061 :: d3056_l4
private theorem d3056_l3_ok : checkDesubChildren certSigmaS1Tbl h3055_st A0 0 F 3 d3056_l3 = true := checkDesubChildren_cons_of d3061_ok d3056_l4_ok
private def d3067_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d3067_tl_ok : checkDesubChildren certSigmaS1Tbl h3055_st (A0.setP 0 2) 1 T 6 d3067_tl = true := rfl
private def d3068 : DesubTree := (DG 0 0)
private theorem d3068_ok : checkDesubTree certSigmaS1Tbl h3055_st ((A0.setP 0 2).setS 1 5) d3068 = true := rfl
private def d3067_l5 : List DesubTree := d3068 :: d3067_tl
private theorem d3067_l5_ok : checkDesubChildren certSigmaS1Tbl h3055_st (A0.setP 0 2) 1 T 5 d3067_l5 = true := checkDesubChildren_cons_of d3068_ok d3067_tl_ok
private def d3069 : DesubTree := (DG 0 0)
private theorem d3069_ok : checkDesubTree certSigmaS1Tbl h3055_st ((A0.setP 0 2).setS 1 4) d3069 = true := rfl
private def d3067_l4 : List DesubTree := d3069 :: d3067_l5
private theorem d3067_l4_ok : checkDesubChildren certSigmaS1Tbl h3055_st (A0.setP 0 2) 1 T 4 d3067_l4 = true := checkDesubChildren_cons_of d3069_ok d3067_l5_ok
private def d3070 : DesubTree := (DG 0 0)
private theorem d3070_ok : checkDesubTree certSigmaS1Tbl h3055_st ((A0.setP 0 2).setS 1 3) d3070 = true := rfl
private def d3067_l3 : List DesubTree := d3070 :: d3067_l4
private theorem d3067_l3_ok : checkDesubChildren certSigmaS1Tbl h3055_st (A0.setP 0 2) 1 T 3 d3067_l3 = true := checkDesubChildren_cons_of d3070_ok d3067_l4_ok
private def d3071 : DesubTree := (DG 0 0)
private theorem d3071_ok : checkDesubTree certSigmaS1Tbl h3055_st ((A0.setP 0 2).setS 1 2) d3071 = true := rfl
private def d3067_l2 : List DesubTree := d3071 :: d3067_l3
private theorem d3067_l2_ok : checkDesubChildren certSigmaS1Tbl h3055_st (A0.setP 0 2) 1 T 2 d3067_l2 = true := checkDesubChildren_cons_of d3071_ok d3067_l3_ok
private def d3072 : DesubTree := (DG 0 0)
private theorem d3072_ok : checkDesubTree certSigmaS1Tbl h3055_st ((A0.setP 0 2).setS 1 1) d3072 = true := rfl
private def d3067_l1 : List DesubTree := d3072 :: d3067_l2
private theorem d3067_l1_ok : checkDesubChildren certSigmaS1Tbl h3055_st (A0.setP 0 2) 1 T 1 d3067_l1 = true := checkDesubChildren_cons_of d3072_ok d3067_l2_ok
private def d3073 : DesubTree := (DG 0 0)
private theorem d3073_ok : checkDesubTree certSigmaS1Tbl h3055_st ((A0.setP 0 2).setS 1 0) d3073 = true := rfl
private def d3067_l0 : List DesubTree := d3073 :: d3067_l1
private theorem d3067_l0_ok : checkDesubChildren certSigmaS1Tbl h3055_st (A0.setP 0 2) 1 T 0 d3067_l0 = true := checkDesubChildren_cons_of d3073_ok d3067_l1_ok
private def d3067 : DesubTree := BS 1 d3067_l0
private theorem d3067_ok : checkDesubTree certSigmaS1Tbl h3055_st (A0.setP 0 2) d3067 = true := checkDesubTree_branchS_of rfl d3067_l0_ok
private def d3056_l2 : List DesubTree := d3067 :: d3056_l3
private theorem d3056_l2_ok : checkDesubChildren certSigmaS1Tbl h3055_st A0 0 F 2 d3056_l2 = true := checkDesubChildren_cons_of d3067_ok d3056_l3_ok
private def d3074_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3074_tl_ok : checkDesubChildren certSigmaS1Tbl h3055_st (A0.setP 0 1) 1 T 4 d3074_tl = true := rfl
private def d3075 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3075_ok : checkDesubTree certSigmaS1Tbl h3055_st ((A0.setP 0 1).setS 1 3) d3075 = true := rfl
private def d3074_l3 : List DesubTree := d3075 :: d3074_tl
private theorem d3074_l3_ok : checkDesubChildren certSigmaS1Tbl h3055_st (A0.setP 0 1) 1 T 3 d3074_l3 = true := checkDesubChildren_cons_of d3075_ok d3074_tl_ok
private def d3076 : DesubTree := (DG 0 0)
private theorem d3076_ok : checkDesubTree certSigmaS1Tbl h3055_st ((A0.setP 0 1).setS 1 2) d3076 = true := rfl
private def d3074_l2 : List DesubTree := d3076 :: d3074_l3
private theorem d3074_l2_ok : checkDesubChildren certSigmaS1Tbl h3055_st (A0.setP 0 1) 1 T 2 d3074_l2 = true := checkDesubChildren_cons_of d3076_ok d3074_l3_ok
private def d3077 : DesubTree := (DG 0 0)
private theorem d3077_ok : checkDesubTree certSigmaS1Tbl h3055_st ((A0.setP 0 1).setS 1 1) d3077 = true := rfl
private def d3074_l1 : List DesubTree := d3077 :: d3074_l2
private theorem d3074_l1_ok : checkDesubChildren certSigmaS1Tbl h3055_st (A0.setP 0 1) 1 T 1 d3074_l1 = true := checkDesubChildren_cons_of d3077_ok d3074_l2_ok
private def d3078 : DesubTree := (DG 0 0)
private theorem d3078_ok : checkDesubTree certSigmaS1Tbl h3055_st ((A0.setP 0 1).setS 1 0) d3078 = true := rfl
private def d3074_l0 : List DesubTree := d3078 :: d3074_l1
private theorem d3074_l0_ok : checkDesubChildren certSigmaS1Tbl h3055_st (A0.setP 0 1) 1 T 0 d3074_l0 = true := checkDesubChildren_cons_of d3078_ok d3074_l1_ok
private def d3074 : DesubTree := BS 1 d3074_l0
private theorem d3074_ok : checkDesubTree certSigmaS1Tbl h3055_st (A0.setP 0 1) d3074 = true := checkDesubTree_branchS_of rfl d3074_l0_ok
private def d3056_l1 : List DesubTree := d3074 :: d3056_l2
private theorem d3056_l1_ok : checkDesubChildren certSigmaS1Tbl h3055_st A0 0 F 1 d3056_l1 = true := checkDesubChildren_cons_of d3074_ok d3056_l2_ok
private def d3079 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3079_ok : checkDesubTree certSigmaS1Tbl h3055_st (A0.setP 0 0) d3079 = true := rfl
private def d3056_l0 : List DesubTree := d3079 :: d3056_l1
private theorem d3056_l0_ok : checkDesubChildren certSigmaS1Tbl h3055_st A0 0 F 0 d3056_l0 = true := checkDesubChildren_cons_of d3079_ok d3056_l1_ok
private def d3056 : DesubTree := BP 0 d3056_l0
private theorem d3056_ok : checkDesubTree certSigmaS1Tbl h3055_st A0 d3056 = true := checkDesubTree_branchP_of rfl d3056_l0_ok
private def h3055 : HereWit := HD d3056
private theorem h3055_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,F,F,T,T,F,F,T,F,F,T,T] h3055 = true := checkHereWit_deadDesub_of (st' := h3055_st) rfl d3056_ok
private def t3054 : ShortTree := SL h3055
private theorem t3054_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,T,F,F,T,F,F,T,T] t3054 = true := checkShortTree_leaf_of rfl h3055_ok
private def t3002 : ShortTree := SN (some h3003) t3028 t3054
private theorem t3002_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,T,F,F,T,F,F,T] t3002 = true := checkShortTree_node_of h3003_ok t3028_ok t3054_ok
private def t2975 : ShortTree := SN (some h2976) t3001 t3002
private theorem t2975_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,T,F,F,T,F,F] t2975 = true := checkShortTree_node_of h2976_ok t3001_ok t3002_ok
private def t3080 : ShortTree := PF
private theorem t3080_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,T,F,F,T,F,T] t3080 = true := rfl
private def t2949 : ShortTree := SN (some h2950) t2975 t3080
private theorem t2949_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,T,F,F,T,F] t2949 = true := checkShortTree_node_of h2950_ok t2975_ok t3080_ok
private def t3081 : ShortTree := PF
private theorem t3081_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,T,F,F,T,T] t3081 = true := rfl
private def t2923 : ShortTree := SN (some h2924) t2949 t3081
private theorem t2923_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,T,F,F,T] t2923 = true := checkShortTree_node_of h2924_ok t2949_ok t3081_ok
private def t2920 : ShortTree := SN (some h2921) t2922 t2923
private theorem t2920_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,T,F,F] t2920 = true := checkShortTree_node_of h2921_ok t2922_ok t2923_ok
private def t3082 : ShortTree := PF
private theorem t3082_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,T,F,T] t3082 = true := rfl
private def t2894 : ShortTree := SN (some h2895) t2920 t3082
private theorem t2894_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,T,F] t2894 = true := checkShortTree_node_of h2895_ok t2920_ok t3082_ok
private def t3083 : ShortTree := PF
private theorem t3083_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,T,T] t3083 = true := rfl
private def t2868 : ShortTree := SN (some h2869) t2894 t3083
private theorem t2868_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T,T] t2868 = true := checkShortTree_node_of h2869_ok t2894_ok t3083_ok
private def t2328 : ShortTree := SN (some h2329) t2354 t2868
private theorem t2328_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F,T] t2328 = true := checkShortTree_node_of h2329_ok t2354_ok t2868_ok
private def t2301 : ShortTree := SN (some h2302) t2327 t2328
private theorem t2301_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,F] t2301 = true := checkShortTree_node_of h2302_ok t2327_ok t2328_ok
private def h3085_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,T]] [] [])] 7)
private def d3086_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d3086_tl_ok : checkDesubChildren certSigmaS1Tbl h3085_st A0 0 F 8 d3086_tl = true := rfl
private def d3087 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3087_ok : checkDesubTree certSigmaS1Tbl h3085_st (A0.setP 0 7) d3087 = true := rfl
private def d3086_l7 : List DesubTree := d3087 :: d3086_tl
private theorem d3086_l7_ok : checkDesubChildren certSigmaS1Tbl h3085_st A0 0 F 7 d3086_l7 = true := checkDesubChildren_cons_of d3087_ok d3086_tl_ok
private def d3088 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3088_ok : checkDesubTree certSigmaS1Tbl h3085_st (A0.setP 0 6) d3088 = true := rfl
private def d3086_l6 : List DesubTree := d3088 :: d3086_l7
private theorem d3086_l6_ok : checkDesubChildren certSigmaS1Tbl h3085_st A0 0 F 6 d3086_l6 = true := checkDesubChildren_cons_of d3088_ok d3086_l7_ok
private def d3089 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3089_ok : checkDesubTree certSigmaS1Tbl h3085_st (A0.setP 0 5) d3089 = true := rfl
private def d3086_l5 : List DesubTree := d3089 :: d3086_l6
private theorem d3086_l5_ok : checkDesubChildren certSigmaS1Tbl h3085_st A0 0 F 5 d3086_l5 = true := checkDesubChildren_cons_of d3089_ok d3086_l6_ok
private def d3090 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d3090_ok : checkDesubTree certSigmaS1Tbl h3085_st (A0.setP 0 4) d3090 = true := rfl
private def d3086_l4 : List DesubTree := d3090 :: d3086_l5
private theorem d3086_l4_ok : checkDesubChildren certSigmaS1Tbl h3085_st A0 0 F 4 d3086_l4 = true := checkDesubChildren_cons_of d3090_ok d3086_l5_ok
private def d3091_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3091_tl_ok : checkDesubChildren certSigmaS1Tbl h3085_st (A0.setP 0 3) 1 T 5 d3091_tl = true := rfl
private def d3092 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3092_ok : checkDesubTree certSigmaS1Tbl h3085_st ((A0.setP 0 3).setS 1 4) d3092 = true := rfl
private def d3091_l4 : List DesubTree := d3092 :: d3091_tl
private theorem d3091_l4_ok : checkDesubChildren certSigmaS1Tbl h3085_st (A0.setP 0 3) 1 T 4 d3091_l4 = true := checkDesubChildren_cons_of d3092_ok d3091_tl_ok
private def d3093 : DesubTree := (DG 0 0)
private theorem d3093_ok : checkDesubTree certSigmaS1Tbl h3085_st ((A0.setP 0 3).setS 1 3) d3093 = true := rfl
private def d3091_l3 : List DesubTree := d3093 :: d3091_l4
private theorem d3091_l3_ok : checkDesubChildren certSigmaS1Tbl h3085_st (A0.setP 0 3) 1 T 3 d3091_l3 = true := checkDesubChildren_cons_of d3093_ok d3091_l4_ok
private def d3094 : DesubTree := (DG 0 0)
private theorem d3094_ok : checkDesubTree certSigmaS1Tbl h3085_st ((A0.setP 0 3).setS 1 2) d3094 = true := rfl
private def d3091_l2 : List DesubTree := d3094 :: d3091_l3
private theorem d3091_l2_ok : checkDesubChildren certSigmaS1Tbl h3085_st (A0.setP 0 3) 1 T 2 d3091_l2 = true := checkDesubChildren_cons_of d3094_ok d3091_l3_ok
private def d3095 : DesubTree := (DG 0 0)
private theorem d3095_ok : checkDesubTree certSigmaS1Tbl h3085_st ((A0.setP 0 3).setS 1 1) d3095 = true := rfl
private def d3091_l1 : List DesubTree := d3095 :: d3091_l2
private theorem d3091_l1_ok : checkDesubChildren certSigmaS1Tbl h3085_st (A0.setP 0 3) 1 T 1 d3091_l1 = true := checkDesubChildren_cons_of d3095_ok d3091_l2_ok
private def d3096 : DesubTree := (DG 0 0)
private theorem d3096_ok : checkDesubTree certSigmaS1Tbl h3085_st ((A0.setP 0 3).setS 1 0) d3096 = true := rfl
private def d3091_l0 : List DesubTree := d3096 :: d3091_l1
private theorem d3091_l0_ok : checkDesubChildren certSigmaS1Tbl h3085_st (A0.setP 0 3) 1 T 0 d3091_l0 = true := checkDesubChildren_cons_of d3096_ok d3091_l1_ok
private def d3091 : DesubTree := BS 1 d3091_l0
private theorem d3091_ok : checkDesubTree certSigmaS1Tbl h3085_st (A0.setP 0 3) d3091 = true := checkDesubTree_branchS_of rfl d3091_l0_ok
private def d3086_l3 : List DesubTree := d3091 :: d3086_l4
private theorem d3086_l3_ok : checkDesubChildren certSigmaS1Tbl h3085_st A0 0 F 3 d3086_l3 = true := checkDesubChildren_cons_of d3091_ok d3086_l4_ok
private def d3097_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d3097_tl_ok : checkDesubChildren certSigmaS1Tbl h3085_st (A0.setP 0 2) 1 T 6 d3097_tl = true := rfl
private def d3098 : DesubTree := (DG 0 0)
private theorem d3098_ok : checkDesubTree certSigmaS1Tbl h3085_st ((A0.setP 0 2).setS 1 5) d3098 = true := rfl
private def d3097_l5 : List DesubTree := d3098 :: d3097_tl
private theorem d3097_l5_ok : checkDesubChildren certSigmaS1Tbl h3085_st (A0.setP 0 2) 1 T 5 d3097_l5 = true := checkDesubChildren_cons_of d3098_ok d3097_tl_ok
private def d3099 : DesubTree := (DG 0 0)
private theorem d3099_ok : checkDesubTree certSigmaS1Tbl h3085_st ((A0.setP 0 2).setS 1 4) d3099 = true := rfl
private def d3097_l4 : List DesubTree := d3099 :: d3097_l5
private theorem d3097_l4_ok : checkDesubChildren certSigmaS1Tbl h3085_st (A0.setP 0 2) 1 T 4 d3097_l4 = true := checkDesubChildren_cons_of d3099_ok d3097_l5_ok
private def d3100 : DesubTree := (DG 0 0)
private theorem d3100_ok : checkDesubTree certSigmaS1Tbl h3085_st ((A0.setP 0 2).setS 1 3) d3100 = true := rfl
private def d3097_l3 : List DesubTree := d3100 :: d3097_l4
private theorem d3097_l3_ok : checkDesubChildren certSigmaS1Tbl h3085_st (A0.setP 0 2) 1 T 3 d3097_l3 = true := checkDesubChildren_cons_of d3100_ok d3097_l4_ok
private def d3101 : DesubTree := (DG 0 0)
private theorem d3101_ok : checkDesubTree certSigmaS1Tbl h3085_st ((A0.setP 0 2).setS 1 2) d3101 = true := rfl
private def d3097_l2 : List DesubTree := d3101 :: d3097_l3
private theorem d3097_l2_ok : checkDesubChildren certSigmaS1Tbl h3085_st (A0.setP 0 2) 1 T 2 d3097_l2 = true := checkDesubChildren_cons_of d3101_ok d3097_l3_ok
private def d3102 : DesubTree := (DG 0 0)
private theorem d3102_ok : checkDesubTree certSigmaS1Tbl h3085_st ((A0.setP 0 2).setS 1 1) d3102 = true := rfl
private def d3097_l1 : List DesubTree := d3102 :: d3097_l2
private theorem d3097_l1_ok : checkDesubChildren certSigmaS1Tbl h3085_st (A0.setP 0 2) 1 T 1 d3097_l1 = true := checkDesubChildren_cons_of d3102_ok d3097_l2_ok
private def d3103 : DesubTree := (DG 0 0)
private theorem d3103_ok : checkDesubTree certSigmaS1Tbl h3085_st ((A0.setP 0 2).setS 1 0) d3103 = true := rfl
private def d3097_l0 : List DesubTree := d3103 :: d3097_l1
private theorem d3097_l0_ok : checkDesubChildren certSigmaS1Tbl h3085_st (A0.setP 0 2) 1 T 0 d3097_l0 = true := checkDesubChildren_cons_of d3103_ok d3097_l1_ok
private def d3097 : DesubTree := BS 1 d3097_l0
private theorem d3097_ok : checkDesubTree certSigmaS1Tbl h3085_st (A0.setP 0 2) d3097 = true := checkDesubTree_branchS_of rfl d3097_l0_ok
private def d3086_l2 : List DesubTree := d3097 :: d3086_l3
private theorem d3086_l2_ok : checkDesubChildren certSigmaS1Tbl h3085_st A0 0 F 2 d3086_l2 = true := checkDesubChildren_cons_of d3097_ok d3086_l3_ok
private def d3104_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3104_tl_ok : checkDesubChildren certSigmaS1Tbl h3085_st (A0.setP 0 1) 1 T 4 d3104_tl = true := rfl
private def d3105 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3105_ok : checkDesubTree certSigmaS1Tbl h3085_st ((A0.setP 0 1).setS 1 3) d3105 = true := rfl
private def d3104_l3 : List DesubTree := d3105 :: d3104_tl
private theorem d3104_l3_ok : checkDesubChildren certSigmaS1Tbl h3085_st (A0.setP 0 1) 1 T 3 d3104_l3 = true := checkDesubChildren_cons_of d3105_ok d3104_tl_ok
private def d3106 : DesubTree := (DG 0 0)
private theorem d3106_ok : checkDesubTree certSigmaS1Tbl h3085_st ((A0.setP 0 1).setS 1 2) d3106 = true := rfl
private def d3104_l2 : List DesubTree := d3106 :: d3104_l3
private theorem d3104_l2_ok : checkDesubChildren certSigmaS1Tbl h3085_st (A0.setP 0 1) 1 T 2 d3104_l2 = true := checkDesubChildren_cons_of d3106_ok d3104_l3_ok
private def d3107 : DesubTree := (DG 0 0)
private theorem d3107_ok : checkDesubTree certSigmaS1Tbl h3085_st ((A0.setP 0 1).setS 1 1) d3107 = true := rfl
private def d3104_l1 : List DesubTree := d3107 :: d3104_l2
private theorem d3104_l1_ok : checkDesubChildren certSigmaS1Tbl h3085_st (A0.setP 0 1) 1 T 1 d3104_l1 = true := checkDesubChildren_cons_of d3107_ok d3104_l2_ok
private def d3108 : DesubTree := (DG 0 0)
private theorem d3108_ok : checkDesubTree certSigmaS1Tbl h3085_st ((A0.setP 0 1).setS 1 0) d3108 = true := rfl
private def d3104_l0 : List DesubTree := d3108 :: d3104_l1
private theorem d3104_l0_ok : checkDesubChildren certSigmaS1Tbl h3085_st (A0.setP 0 1) 1 T 0 d3104_l0 = true := checkDesubChildren_cons_of d3108_ok d3104_l1_ok
private def d3104 : DesubTree := BS 1 d3104_l0
private theorem d3104_ok : checkDesubTree certSigmaS1Tbl h3085_st (A0.setP 0 1) d3104 = true := checkDesubTree_branchS_of rfl d3104_l0_ok
private def d3086_l1 : List DesubTree := d3104 :: d3086_l2
private theorem d3086_l1_ok : checkDesubChildren certSigmaS1Tbl h3085_st A0 0 F 1 d3086_l1 = true := checkDesubChildren_cons_of d3104_ok d3086_l2_ok
private def d3109 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3109_ok : checkDesubTree certSigmaS1Tbl h3085_st (A0.setP 0 0) d3109 = true := rfl
private def d3086_l0 : List DesubTree := d3109 :: d3086_l1
private theorem d3086_l0_ok : checkDesubChildren certSigmaS1Tbl h3085_st A0 0 F 0 d3086_l0 = true := checkDesubChildren_cons_of d3109_ok d3086_l1_ok
private def d3086 : DesubTree := BP 0 d3086_l0
private theorem d3086_ok : checkDesubTree certSigmaS1Tbl h3085_st A0 d3086 = true := checkDesubTree_branchP_of rfl d3086_l0_ok
private def h3085 : HereWit := HD d3086
private theorem h3085_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,F,T] h3085 = true := checkHereWit_deadDesub_of (st' := h3085_st) rfl d3086_ok
private def t3110 : ShortTree := PF
private theorem t3110_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,T,F] t3110 = true := rfl
private def h3112_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,T,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,T,T]] [] [])] 7)
private def d3113_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d3113_tl_ok : checkDesubChildren certSigmaS1Tbl h3112_st A0 0 F 8 d3113_tl = true := rfl
private def d3114 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3114_ok : checkDesubTree certSigmaS1Tbl h3112_st (A0.setP 0 7) d3114 = true := rfl
private def d3113_l7 : List DesubTree := d3114 :: d3113_tl
private theorem d3113_l7_ok : checkDesubChildren certSigmaS1Tbl h3112_st A0 0 F 7 d3113_l7 = true := checkDesubChildren_cons_of d3114_ok d3113_tl_ok
private def d3115 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3115_ok : checkDesubTree certSigmaS1Tbl h3112_st (A0.setP 0 6) d3115 = true := rfl
private def d3113_l6 : List DesubTree := d3115 :: d3113_l7
private theorem d3113_l6_ok : checkDesubChildren certSigmaS1Tbl h3112_st A0 0 F 6 d3113_l6 = true := checkDesubChildren_cons_of d3115_ok d3113_l7_ok
private def d3116 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3116_ok : checkDesubTree certSigmaS1Tbl h3112_st (A0.setP 0 5) d3116 = true := rfl
private def d3113_l5 : List DesubTree := d3116 :: d3113_l6
private theorem d3113_l5_ok : checkDesubChildren certSigmaS1Tbl h3112_st A0 0 F 5 d3113_l5 = true := checkDesubChildren_cons_of d3116_ok d3113_l6_ok
private def d3117 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d3117_ok : checkDesubTree certSigmaS1Tbl h3112_st (A0.setP 0 4) d3117 = true := rfl
private def d3113_l4 : List DesubTree := d3117 :: d3113_l5
private theorem d3113_l4_ok : checkDesubChildren certSigmaS1Tbl h3112_st A0 0 F 4 d3113_l4 = true := checkDesubChildren_cons_of d3117_ok d3113_l5_ok
private def d3118_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3118_tl_ok : checkDesubChildren certSigmaS1Tbl h3112_st (A0.setP 0 3) 1 T 5 d3118_tl = true := rfl
private def d3119 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3119_ok : checkDesubTree certSigmaS1Tbl h3112_st ((A0.setP 0 3).setS 1 4) d3119 = true := rfl
private def d3118_l4 : List DesubTree := d3119 :: d3118_tl
private theorem d3118_l4_ok : checkDesubChildren certSigmaS1Tbl h3112_st (A0.setP 0 3) 1 T 4 d3118_l4 = true := checkDesubChildren_cons_of d3119_ok d3118_tl_ok
private def d3120 : DesubTree := (DG 0 0)
private theorem d3120_ok : checkDesubTree certSigmaS1Tbl h3112_st ((A0.setP 0 3).setS 1 3) d3120 = true := rfl
private def d3118_l3 : List DesubTree := d3120 :: d3118_l4
private theorem d3118_l3_ok : checkDesubChildren certSigmaS1Tbl h3112_st (A0.setP 0 3) 1 T 3 d3118_l3 = true := checkDesubChildren_cons_of d3120_ok d3118_l4_ok
private def d3121 : DesubTree := (DG 0 0)
private theorem d3121_ok : checkDesubTree certSigmaS1Tbl h3112_st ((A0.setP 0 3).setS 1 2) d3121 = true := rfl
private def d3118_l2 : List DesubTree := d3121 :: d3118_l3
private theorem d3118_l2_ok : checkDesubChildren certSigmaS1Tbl h3112_st (A0.setP 0 3) 1 T 2 d3118_l2 = true := checkDesubChildren_cons_of d3121_ok d3118_l3_ok
private def d3122 : DesubTree := (DG 0 0)
private theorem d3122_ok : checkDesubTree certSigmaS1Tbl h3112_st ((A0.setP 0 3).setS 1 1) d3122 = true := rfl
private def d3118_l1 : List DesubTree := d3122 :: d3118_l2
private theorem d3118_l1_ok : checkDesubChildren certSigmaS1Tbl h3112_st (A0.setP 0 3) 1 T 1 d3118_l1 = true := checkDesubChildren_cons_of d3122_ok d3118_l2_ok
private def d3123 : DesubTree := (DG 0 0)
private theorem d3123_ok : checkDesubTree certSigmaS1Tbl h3112_st ((A0.setP 0 3).setS 1 0) d3123 = true := rfl
private def d3118_l0 : List DesubTree := d3123 :: d3118_l1
private theorem d3118_l0_ok : checkDesubChildren certSigmaS1Tbl h3112_st (A0.setP 0 3) 1 T 0 d3118_l0 = true := checkDesubChildren_cons_of d3123_ok d3118_l1_ok
private def d3118 : DesubTree := BS 1 d3118_l0
private theorem d3118_ok : checkDesubTree certSigmaS1Tbl h3112_st (A0.setP 0 3) d3118 = true := checkDesubTree_branchS_of rfl d3118_l0_ok
private def d3113_l3 : List DesubTree := d3118 :: d3113_l4
private theorem d3113_l3_ok : checkDesubChildren certSigmaS1Tbl h3112_st A0 0 F 3 d3113_l3 = true := checkDesubChildren_cons_of d3118_ok d3113_l4_ok
private def d3124_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d3124_tl_ok : checkDesubChildren certSigmaS1Tbl h3112_st (A0.setP 0 2) 1 T 6 d3124_tl = true := rfl
private def d3125 : DesubTree := (DG 0 0)
private theorem d3125_ok : checkDesubTree certSigmaS1Tbl h3112_st ((A0.setP 0 2).setS 1 5) d3125 = true := rfl
private def d3124_l5 : List DesubTree := d3125 :: d3124_tl
private theorem d3124_l5_ok : checkDesubChildren certSigmaS1Tbl h3112_st (A0.setP 0 2) 1 T 5 d3124_l5 = true := checkDesubChildren_cons_of d3125_ok d3124_tl_ok
private def d3126 : DesubTree := (DG 0 0)
private theorem d3126_ok : checkDesubTree certSigmaS1Tbl h3112_st ((A0.setP 0 2).setS 1 4) d3126 = true := rfl
private def d3124_l4 : List DesubTree := d3126 :: d3124_l5
private theorem d3124_l4_ok : checkDesubChildren certSigmaS1Tbl h3112_st (A0.setP 0 2) 1 T 4 d3124_l4 = true := checkDesubChildren_cons_of d3126_ok d3124_l5_ok
private def d3127 : DesubTree := (DG 0 0)
private theorem d3127_ok : checkDesubTree certSigmaS1Tbl h3112_st ((A0.setP 0 2).setS 1 3) d3127 = true := rfl
private def d3124_l3 : List DesubTree := d3127 :: d3124_l4
private theorem d3124_l3_ok : checkDesubChildren certSigmaS1Tbl h3112_st (A0.setP 0 2) 1 T 3 d3124_l3 = true := checkDesubChildren_cons_of d3127_ok d3124_l4_ok
private def d3128 : DesubTree := (DG 0 0)
private theorem d3128_ok : checkDesubTree certSigmaS1Tbl h3112_st ((A0.setP 0 2).setS 1 2) d3128 = true := rfl
private def d3124_l2 : List DesubTree := d3128 :: d3124_l3
private theorem d3124_l2_ok : checkDesubChildren certSigmaS1Tbl h3112_st (A0.setP 0 2) 1 T 2 d3124_l2 = true := checkDesubChildren_cons_of d3128_ok d3124_l3_ok
private def d3129 : DesubTree := (DG 0 0)
private theorem d3129_ok : checkDesubTree certSigmaS1Tbl h3112_st ((A0.setP 0 2).setS 1 1) d3129 = true := rfl
private def d3124_l1 : List DesubTree := d3129 :: d3124_l2
private theorem d3124_l1_ok : checkDesubChildren certSigmaS1Tbl h3112_st (A0.setP 0 2) 1 T 1 d3124_l1 = true := checkDesubChildren_cons_of d3129_ok d3124_l2_ok
private def d3130 : DesubTree := (DG 0 0)
private theorem d3130_ok : checkDesubTree certSigmaS1Tbl h3112_st ((A0.setP 0 2).setS 1 0) d3130 = true := rfl
private def d3124_l0 : List DesubTree := d3130 :: d3124_l1
private theorem d3124_l0_ok : checkDesubChildren certSigmaS1Tbl h3112_st (A0.setP 0 2) 1 T 0 d3124_l0 = true := checkDesubChildren_cons_of d3130_ok d3124_l1_ok
private def d3124 : DesubTree := BS 1 d3124_l0
private theorem d3124_ok : checkDesubTree certSigmaS1Tbl h3112_st (A0.setP 0 2) d3124 = true := checkDesubTree_branchS_of rfl d3124_l0_ok
private def d3113_l2 : List DesubTree := d3124 :: d3113_l3
private theorem d3113_l2_ok : checkDesubChildren certSigmaS1Tbl h3112_st A0 0 F 2 d3113_l2 = true := checkDesubChildren_cons_of d3124_ok d3113_l3_ok
private def d3131_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3131_tl_ok : checkDesubChildren certSigmaS1Tbl h3112_st (A0.setP 0 1) 1 T 4 d3131_tl = true := rfl
private def d3132 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3132_ok : checkDesubTree certSigmaS1Tbl h3112_st ((A0.setP 0 1).setS 1 3) d3132 = true := rfl
private def d3131_l3 : List DesubTree := d3132 :: d3131_tl
private theorem d3131_l3_ok : checkDesubChildren certSigmaS1Tbl h3112_st (A0.setP 0 1) 1 T 3 d3131_l3 = true := checkDesubChildren_cons_of d3132_ok d3131_tl_ok
private def d3133 : DesubTree := (DG 0 0)
private theorem d3133_ok : checkDesubTree certSigmaS1Tbl h3112_st ((A0.setP 0 1).setS 1 2) d3133 = true := rfl
private def d3131_l2 : List DesubTree := d3133 :: d3131_l3
private theorem d3131_l2_ok : checkDesubChildren certSigmaS1Tbl h3112_st (A0.setP 0 1) 1 T 2 d3131_l2 = true := checkDesubChildren_cons_of d3133_ok d3131_l3_ok
private def d3134 : DesubTree := (DG 0 0)
private theorem d3134_ok : checkDesubTree certSigmaS1Tbl h3112_st ((A0.setP 0 1).setS 1 1) d3134 = true := rfl
private def d3131_l1 : List DesubTree := d3134 :: d3131_l2
private theorem d3131_l1_ok : checkDesubChildren certSigmaS1Tbl h3112_st (A0.setP 0 1) 1 T 1 d3131_l1 = true := checkDesubChildren_cons_of d3134_ok d3131_l2_ok
private def d3135 : DesubTree := (DG 0 0)
private theorem d3135_ok : checkDesubTree certSigmaS1Tbl h3112_st ((A0.setP 0 1).setS 1 0) d3135 = true := rfl
private def d3131_l0 : List DesubTree := d3135 :: d3131_l1
private theorem d3131_l0_ok : checkDesubChildren certSigmaS1Tbl h3112_st (A0.setP 0 1) 1 T 0 d3131_l0 = true := checkDesubChildren_cons_of d3135_ok d3131_l1_ok
private def d3131 : DesubTree := BS 1 d3131_l0
private theorem d3131_ok : checkDesubTree certSigmaS1Tbl h3112_st (A0.setP 0 1) d3131 = true := checkDesubTree_branchS_of rfl d3131_l0_ok
private def d3113_l1 : List DesubTree := d3131 :: d3113_l2
private theorem d3113_l1_ok : checkDesubChildren certSigmaS1Tbl h3112_st A0 0 F 1 d3113_l1 = true := checkDesubChildren_cons_of d3131_ok d3113_l2_ok
private def d3136 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3136_ok : checkDesubTree certSigmaS1Tbl h3112_st (A0.setP 0 0) d3136 = true := rfl
private def d3113_l0 : List DesubTree := d3136 :: d3113_l1
private theorem d3113_l0_ok : checkDesubChildren certSigmaS1Tbl h3112_st A0 0 F 0 d3113_l0 = true := checkDesubChildren_cons_of d3136_ok d3113_l1_ok
private def d3113 : DesubTree := BP 0 d3113_l0
private theorem d3113_ok : checkDesubTree certSigmaS1Tbl h3112_st A0 d3113 = true := checkDesubTree_branchP_of rfl d3113_l0_ok
private def h3112 : HereWit := HD d3113
private theorem h3112_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,F,T,T] h3112 = true := checkHereWit_deadDesub_of (st' := h3112_st) rfl d3113_ok
private def h3138_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,T,T,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,T,T,F]] [] [])] 7)
private def d3139_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d3139_tl_ok : checkDesubChildren certSigmaS1Tbl h3138_st A0 0 F 8 d3139_tl = true := rfl
private def d3140 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3140_ok : checkDesubTree certSigmaS1Tbl h3138_st (A0.setP 0 7) d3140 = true := rfl
private def d3139_l7 : List DesubTree := d3140 :: d3139_tl
private theorem d3139_l7_ok : checkDesubChildren certSigmaS1Tbl h3138_st A0 0 F 7 d3139_l7 = true := checkDesubChildren_cons_of d3140_ok d3139_tl_ok
private def d3141 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3141_ok : checkDesubTree certSigmaS1Tbl h3138_st (A0.setP 0 6) d3141 = true := rfl
private def d3139_l6 : List DesubTree := d3141 :: d3139_l7
private theorem d3139_l6_ok : checkDesubChildren certSigmaS1Tbl h3138_st A0 0 F 6 d3139_l6 = true := checkDesubChildren_cons_of d3141_ok d3139_l7_ok
private def d3142 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3142_ok : checkDesubTree certSigmaS1Tbl h3138_st (A0.setP 0 5) d3142 = true := rfl
private def d3139_l5 : List DesubTree := d3142 :: d3139_l6
private theorem d3139_l5_ok : checkDesubChildren certSigmaS1Tbl h3138_st A0 0 F 5 d3139_l5 = true := checkDesubChildren_cons_of d3142_ok d3139_l6_ok
private def d3143 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d3143_ok : checkDesubTree certSigmaS1Tbl h3138_st (A0.setP 0 4) d3143 = true := rfl
private def d3139_l4 : List DesubTree := d3143 :: d3139_l5
private theorem d3139_l4_ok : checkDesubChildren certSigmaS1Tbl h3138_st A0 0 F 4 d3139_l4 = true := checkDesubChildren_cons_of d3143_ok d3139_l5_ok
private def d3144_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3144_tl_ok : checkDesubChildren certSigmaS1Tbl h3138_st (A0.setP 0 3) 1 T 5 d3144_tl = true := rfl
private def d3145 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3145_ok : checkDesubTree certSigmaS1Tbl h3138_st ((A0.setP 0 3).setS 1 4) d3145 = true := rfl
private def d3144_l4 : List DesubTree := d3145 :: d3144_tl
private theorem d3144_l4_ok : checkDesubChildren certSigmaS1Tbl h3138_st (A0.setP 0 3) 1 T 4 d3144_l4 = true := checkDesubChildren_cons_of d3145_ok d3144_tl_ok
private def d3146 : DesubTree := (DG 0 0)
private theorem d3146_ok : checkDesubTree certSigmaS1Tbl h3138_st ((A0.setP 0 3).setS 1 3) d3146 = true := rfl
private def d3144_l3 : List DesubTree := d3146 :: d3144_l4
private theorem d3144_l3_ok : checkDesubChildren certSigmaS1Tbl h3138_st (A0.setP 0 3) 1 T 3 d3144_l3 = true := checkDesubChildren_cons_of d3146_ok d3144_l4_ok
private def d3147 : DesubTree := (DG 0 0)
private theorem d3147_ok : checkDesubTree certSigmaS1Tbl h3138_st ((A0.setP 0 3).setS 1 2) d3147 = true := rfl
private def d3144_l2 : List DesubTree := d3147 :: d3144_l3
private theorem d3144_l2_ok : checkDesubChildren certSigmaS1Tbl h3138_st (A0.setP 0 3) 1 T 2 d3144_l2 = true := checkDesubChildren_cons_of d3147_ok d3144_l3_ok
private def d3148 : DesubTree := (DG 0 0)
private theorem d3148_ok : checkDesubTree certSigmaS1Tbl h3138_st ((A0.setP 0 3).setS 1 1) d3148 = true := rfl
private def d3144_l1 : List DesubTree := d3148 :: d3144_l2
private theorem d3144_l1_ok : checkDesubChildren certSigmaS1Tbl h3138_st (A0.setP 0 3) 1 T 1 d3144_l1 = true := checkDesubChildren_cons_of d3148_ok d3144_l2_ok
private def d3149 : DesubTree := (DG 0 0)
private theorem d3149_ok : checkDesubTree certSigmaS1Tbl h3138_st ((A0.setP 0 3).setS 1 0) d3149 = true := rfl
private def d3144_l0 : List DesubTree := d3149 :: d3144_l1
private theorem d3144_l0_ok : checkDesubChildren certSigmaS1Tbl h3138_st (A0.setP 0 3) 1 T 0 d3144_l0 = true := checkDesubChildren_cons_of d3149_ok d3144_l1_ok
private def d3144 : DesubTree := BS 1 d3144_l0
private theorem d3144_ok : checkDesubTree certSigmaS1Tbl h3138_st (A0.setP 0 3) d3144 = true := checkDesubTree_branchS_of rfl d3144_l0_ok
private def d3139_l3 : List DesubTree := d3144 :: d3139_l4
private theorem d3139_l3_ok : checkDesubChildren certSigmaS1Tbl h3138_st A0 0 F 3 d3139_l3 = true := checkDesubChildren_cons_of d3144_ok d3139_l4_ok
private def d3150_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d3150_tl_ok : checkDesubChildren certSigmaS1Tbl h3138_st (A0.setP 0 2) 1 T 6 d3150_tl = true := rfl
private def d3151 : DesubTree := (DG 0 0)
private theorem d3151_ok : checkDesubTree certSigmaS1Tbl h3138_st ((A0.setP 0 2).setS 1 5) d3151 = true := rfl
private def d3150_l5 : List DesubTree := d3151 :: d3150_tl
private theorem d3150_l5_ok : checkDesubChildren certSigmaS1Tbl h3138_st (A0.setP 0 2) 1 T 5 d3150_l5 = true := checkDesubChildren_cons_of d3151_ok d3150_tl_ok
private def d3152 : DesubTree := (DG 0 0)
private theorem d3152_ok : checkDesubTree certSigmaS1Tbl h3138_st ((A0.setP 0 2).setS 1 4) d3152 = true := rfl
private def d3150_l4 : List DesubTree := d3152 :: d3150_l5
private theorem d3150_l4_ok : checkDesubChildren certSigmaS1Tbl h3138_st (A0.setP 0 2) 1 T 4 d3150_l4 = true := checkDesubChildren_cons_of d3152_ok d3150_l5_ok
private def d3153 : DesubTree := (DG 0 0)
private theorem d3153_ok : checkDesubTree certSigmaS1Tbl h3138_st ((A0.setP 0 2).setS 1 3) d3153 = true := rfl
private def d3150_l3 : List DesubTree := d3153 :: d3150_l4
private theorem d3150_l3_ok : checkDesubChildren certSigmaS1Tbl h3138_st (A0.setP 0 2) 1 T 3 d3150_l3 = true := checkDesubChildren_cons_of d3153_ok d3150_l4_ok
private def d3154 : DesubTree := (DG 0 0)
private theorem d3154_ok : checkDesubTree certSigmaS1Tbl h3138_st ((A0.setP 0 2).setS 1 2) d3154 = true := rfl
private def d3150_l2 : List DesubTree := d3154 :: d3150_l3
private theorem d3150_l2_ok : checkDesubChildren certSigmaS1Tbl h3138_st (A0.setP 0 2) 1 T 2 d3150_l2 = true := checkDesubChildren_cons_of d3154_ok d3150_l3_ok
private def d3155 : DesubTree := (DG 0 0)
private theorem d3155_ok : checkDesubTree certSigmaS1Tbl h3138_st ((A0.setP 0 2).setS 1 1) d3155 = true := rfl
private def d3150_l1 : List DesubTree := d3155 :: d3150_l2
private theorem d3150_l1_ok : checkDesubChildren certSigmaS1Tbl h3138_st (A0.setP 0 2) 1 T 1 d3150_l1 = true := checkDesubChildren_cons_of d3155_ok d3150_l2_ok
private def d3156 : DesubTree := (DG 0 0)
private theorem d3156_ok : checkDesubTree certSigmaS1Tbl h3138_st ((A0.setP 0 2).setS 1 0) d3156 = true := rfl
private def d3150_l0 : List DesubTree := d3156 :: d3150_l1
private theorem d3150_l0_ok : checkDesubChildren certSigmaS1Tbl h3138_st (A0.setP 0 2) 1 T 0 d3150_l0 = true := checkDesubChildren_cons_of d3156_ok d3150_l1_ok
private def d3150 : DesubTree := BS 1 d3150_l0
private theorem d3150_ok : checkDesubTree certSigmaS1Tbl h3138_st (A0.setP 0 2) d3150 = true := checkDesubTree_branchS_of rfl d3150_l0_ok
private def d3139_l2 : List DesubTree := d3150 :: d3139_l3
private theorem d3139_l2_ok : checkDesubChildren certSigmaS1Tbl h3138_st A0 0 F 2 d3139_l2 = true := checkDesubChildren_cons_of d3150_ok d3139_l3_ok
private def d3157_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3157_tl_ok : checkDesubChildren certSigmaS1Tbl h3138_st (A0.setP 0 1) 1 T 4 d3157_tl = true := rfl
private def d3158 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3158_ok : checkDesubTree certSigmaS1Tbl h3138_st ((A0.setP 0 1).setS 1 3) d3158 = true := rfl
private def d3157_l3 : List DesubTree := d3158 :: d3157_tl
private theorem d3157_l3_ok : checkDesubChildren certSigmaS1Tbl h3138_st (A0.setP 0 1) 1 T 3 d3157_l3 = true := checkDesubChildren_cons_of d3158_ok d3157_tl_ok
private def d3159 : DesubTree := (DG 0 0)
private theorem d3159_ok : checkDesubTree certSigmaS1Tbl h3138_st ((A0.setP 0 1).setS 1 2) d3159 = true := rfl
private def d3157_l2 : List DesubTree := d3159 :: d3157_l3
private theorem d3157_l2_ok : checkDesubChildren certSigmaS1Tbl h3138_st (A0.setP 0 1) 1 T 2 d3157_l2 = true := checkDesubChildren_cons_of d3159_ok d3157_l3_ok
private def d3160 : DesubTree := (DG 0 0)
private theorem d3160_ok : checkDesubTree certSigmaS1Tbl h3138_st ((A0.setP 0 1).setS 1 1) d3160 = true := rfl
private def d3157_l1 : List DesubTree := d3160 :: d3157_l2
private theorem d3157_l1_ok : checkDesubChildren certSigmaS1Tbl h3138_st (A0.setP 0 1) 1 T 1 d3157_l1 = true := checkDesubChildren_cons_of d3160_ok d3157_l2_ok
private def d3161 : DesubTree := (DG 0 0)
private theorem d3161_ok : checkDesubTree certSigmaS1Tbl h3138_st ((A0.setP 0 1).setS 1 0) d3161 = true := rfl
private def d3157_l0 : List DesubTree := d3161 :: d3157_l1
private theorem d3157_l0_ok : checkDesubChildren certSigmaS1Tbl h3138_st (A0.setP 0 1) 1 T 0 d3157_l0 = true := checkDesubChildren_cons_of d3161_ok d3157_l1_ok
private def d3157 : DesubTree := BS 1 d3157_l0
private theorem d3157_ok : checkDesubTree certSigmaS1Tbl h3138_st (A0.setP 0 1) d3157 = true := checkDesubTree_branchS_of rfl d3157_l0_ok
private def d3139_l1 : List DesubTree := d3157 :: d3139_l2
private theorem d3139_l1_ok : checkDesubChildren certSigmaS1Tbl h3138_st A0 0 F 1 d3139_l1 = true := checkDesubChildren_cons_of d3157_ok d3139_l2_ok
private def d3162 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3162_ok : checkDesubTree certSigmaS1Tbl h3138_st (A0.setP 0 0) d3162 = true := rfl
private def d3139_l0 : List DesubTree := d3162 :: d3139_l1
private theorem d3139_l0_ok : checkDesubChildren certSigmaS1Tbl h3138_st A0 0 F 0 d3139_l0 = true := checkDesubChildren_cons_of d3162_ok d3139_l1_ok
private def d3139 : DesubTree := BP 0 d3139_l0
private theorem d3139_ok : checkDesubTree certSigmaS1Tbl h3138_st A0 d3139 = true := checkDesubTree_branchP_of rfl d3139_l0_ok
private def h3138 : HereWit := HD d3139
private theorem h3138_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,F,T,T,F] h3138 = true := checkHereWit_deadDesub_of (st' := h3138_st) rfl d3139_ok
private def h3164 : HereWit := (HS (SW 548 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h3164_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,F,T,T,F,F] h3164 = true := rfl
private def t3165 : ShortTree := PF
private theorem t3165_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,T,T,F,F,F] t3165 = true := rfl
private def h3167_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,T,T,F,F,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,T,T,F,F,T]] [] [])] 7)
private def d3168_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d3168_tl_ok : checkDesubChildren certSigmaS1Tbl h3167_st A0 0 F 8 d3168_tl = true := rfl
private def d3169 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3169_ok : checkDesubTree certSigmaS1Tbl h3167_st (A0.setP 0 7) d3169 = true := rfl
private def d3168_l7 : List DesubTree := d3169 :: d3168_tl
private theorem d3168_l7_ok : checkDesubChildren certSigmaS1Tbl h3167_st A0 0 F 7 d3168_l7 = true := checkDesubChildren_cons_of d3169_ok d3168_tl_ok
private def d3170 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3170_ok : checkDesubTree certSigmaS1Tbl h3167_st (A0.setP 0 6) d3170 = true := rfl
private def d3168_l6 : List DesubTree := d3170 :: d3168_l7
private theorem d3168_l6_ok : checkDesubChildren certSigmaS1Tbl h3167_st A0 0 F 6 d3168_l6 = true := checkDesubChildren_cons_of d3170_ok d3168_l7_ok
private def d3171 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3171_ok : checkDesubTree certSigmaS1Tbl h3167_st (A0.setP 0 5) d3171 = true := rfl
private def d3168_l5 : List DesubTree := d3171 :: d3168_l6
private theorem d3168_l5_ok : checkDesubChildren certSigmaS1Tbl h3167_st A0 0 F 5 d3168_l5 = true := checkDesubChildren_cons_of d3171_ok d3168_l6_ok
private def d3172 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d3172_ok : checkDesubTree certSigmaS1Tbl h3167_st (A0.setP 0 4) d3172 = true := rfl
private def d3168_l4 : List DesubTree := d3172 :: d3168_l5
private theorem d3168_l4_ok : checkDesubChildren certSigmaS1Tbl h3167_st A0 0 F 4 d3168_l4 = true := checkDesubChildren_cons_of d3172_ok d3168_l5_ok
private def d3173_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3173_tl_ok : checkDesubChildren certSigmaS1Tbl h3167_st (A0.setP 0 3) 1 T 5 d3173_tl = true := rfl
private def d3174 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3174_ok : checkDesubTree certSigmaS1Tbl h3167_st ((A0.setP 0 3).setS 1 4) d3174 = true := rfl
private def d3173_l4 : List DesubTree := d3174 :: d3173_tl
private theorem d3173_l4_ok : checkDesubChildren certSigmaS1Tbl h3167_st (A0.setP 0 3) 1 T 4 d3173_l4 = true := checkDesubChildren_cons_of d3174_ok d3173_tl_ok
private def d3175 : DesubTree := (DG 0 0)
private theorem d3175_ok : checkDesubTree certSigmaS1Tbl h3167_st ((A0.setP 0 3).setS 1 3) d3175 = true := rfl
private def d3173_l3 : List DesubTree := d3175 :: d3173_l4
private theorem d3173_l3_ok : checkDesubChildren certSigmaS1Tbl h3167_st (A0.setP 0 3) 1 T 3 d3173_l3 = true := checkDesubChildren_cons_of d3175_ok d3173_l4_ok
private def d3176 : DesubTree := (DG 0 0)
private theorem d3176_ok : checkDesubTree certSigmaS1Tbl h3167_st ((A0.setP 0 3).setS 1 2) d3176 = true := rfl
private def d3173_l2 : List DesubTree := d3176 :: d3173_l3
private theorem d3173_l2_ok : checkDesubChildren certSigmaS1Tbl h3167_st (A0.setP 0 3) 1 T 2 d3173_l2 = true := checkDesubChildren_cons_of d3176_ok d3173_l3_ok
private def d3177 : DesubTree := (DG 0 0)
private theorem d3177_ok : checkDesubTree certSigmaS1Tbl h3167_st ((A0.setP 0 3).setS 1 1) d3177 = true := rfl
private def d3173_l1 : List DesubTree := d3177 :: d3173_l2
private theorem d3173_l1_ok : checkDesubChildren certSigmaS1Tbl h3167_st (A0.setP 0 3) 1 T 1 d3173_l1 = true := checkDesubChildren_cons_of d3177_ok d3173_l2_ok
private def d3178 : DesubTree := (DG 0 0)
private theorem d3178_ok : checkDesubTree certSigmaS1Tbl h3167_st ((A0.setP 0 3).setS 1 0) d3178 = true := rfl
private def d3173_l0 : List DesubTree := d3178 :: d3173_l1
private theorem d3173_l0_ok : checkDesubChildren certSigmaS1Tbl h3167_st (A0.setP 0 3) 1 T 0 d3173_l0 = true := checkDesubChildren_cons_of d3178_ok d3173_l1_ok
private def d3173 : DesubTree := BS 1 d3173_l0
private theorem d3173_ok : checkDesubTree certSigmaS1Tbl h3167_st (A0.setP 0 3) d3173 = true := checkDesubTree_branchS_of rfl d3173_l0_ok
private def d3168_l3 : List DesubTree := d3173 :: d3168_l4
private theorem d3168_l3_ok : checkDesubChildren certSigmaS1Tbl h3167_st A0 0 F 3 d3168_l3 = true := checkDesubChildren_cons_of d3173_ok d3168_l4_ok
private def d3179_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d3179_tl_ok : checkDesubChildren certSigmaS1Tbl h3167_st (A0.setP 0 2) 1 T 6 d3179_tl = true := rfl
private def d3180 : DesubTree := (DG 0 0)
private theorem d3180_ok : checkDesubTree certSigmaS1Tbl h3167_st ((A0.setP 0 2).setS 1 5) d3180 = true := rfl
private def d3179_l5 : List DesubTree := d3180 :: d3179_tl
private theorem d3179_l5_ok : checkDesubChildren certSigmaS1Tbl h3167_st (A0.setP 0 2) 1 T 5 d3179_l5 = true := checkDesubChildren_cons_of d3180_ok d3179_tl_ok
private def d3181 : DesubTree := (DG 0 0)
private theorem d3181_ok : checkDesubTree certSigmaS1Tbl h3167_st ((A0.setP 0 2).setS 1 4) d3181 = true := rfl
private def d3179_l4 : List DesubTree := d3181 :: d3179_l5
private theorem d3179_l4_ok : checkDesubChildren certSigmaS1Tbl h3167_st (A0.setP 0 2) 1 T 4 d3179_l4 = true := checkDesubChildren_cons_of d3181_ok d3179_l5_ok
private def d3182 : DesubTree := (DG 0 0)
private theorem d3182_ok : checkDesubTree certSigmaS1Tbl h3167_st ((A0.setP 0 2).setS 1 3) d3182 = true := rfl
private def d3179_l3 : List DesubTree := d3182 :: d3179_l4
private theorem d3179_l3_ok : checkDesubChildren certSigmaS1Tbl h3167_st (A0.setP 0 2) 1 T 3 d3179_l3 = true := checkDesubChildren_cons_of d3182_ok d3179_l4_ok
private def d3183 : DesubTree := (DG 0 0)
private theorem d3183_ok : checkDesubTree certSigmaS1Tbl h3167_st ((A0.setP 0 2).setS 1 2) d3183 = true := rfl
private def d3179_l2 : List DesubTree := d3183 :: d3179_l3
private theorem d3179_l2_ok : checkDesubChildren certSigmaS1Tbl h3167_st (A0.setP 0 2) 1 T 2 d3179_l2 = true := checkDesubChildren_cons_of d3183_ok d3179_l3_ok
private def d3184 : DesubTree := (DG 0 0)
private theorem d3184_ok : checkDesubTree certSigmaS1Tbl h3167_st ((A0.setP 0 2).setS 1 1) d3184 = true := rfl
private def d3179_l1 : List DesubTree := d3184 :: d3179_l2
private theorem d3179_l1_ok : checkDesubChildren certSigmaS1Tbl h3167_st (A0.setP 0 2) 1 T 1 d3179_l1 = true := checkDesubChildren_cons_of d3184_ok d3179_l2_ok
private def d3185 : DesubTree := (DG 0 0)
private theorem d3185_ok : checkDesubTree certSigmaS1Tbl h3167_st ((A0.setP 0 2).setS 1 0) d3185 = true := rfl
private def d3179_l0 : List DesubTree := d3185 :: d3179_l1
private theorem d3179_l0_ok : checkDesubChildren certSigmaS1Tbl h3167_st (A0.setP 0 2) 1 T 0 d3179_l0 = true := checkDesubChildren_cons_of d3185_ok d3179_l1_ok
private def d3179 : DesubTree := BS 1 d3179_l0
private theorem d3179_ok : checkDesubTree certSigmaS1Tbl h3167_st (A0.setP 0 2) d3179 = true := checkDesubTree_branchS_of rfl d3179_l0_ok
private def d3168_l2 : List DesubTree := d3179 :: d3168_l3
private theorem d3168_l2_ok : checkDesubChildren certSigmaS1Tbl h3167_st A0 0 F 2 d3168_l2 = true := checkDesubChildren_cons_of d3179_ok d3168_l3_ok
private def d3186_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3186_tl_ok : checkDesubChildren certSigmaS1Tbl h3167_st (A0.setP 0 1) 1 T 4 d3186_tl = true := rfl
private def d3187 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3187_ok : checkDesubTree certSigmaS1Tbl h3167_st ((A0.setP 0 1).setS 1 3) d3187 = true := rfl
private def d3186_l3 : List DesubTree := d3187 :: d3186_tl
private theorem d3186_l3_ok : checkDesubChildren certSigmaS1Tbl h3167_st (A0.setP 0 1) 1 T 3 d3186_l3 = true := checkDesubChildren_cons_of d3187_ok d3186_tl_ok
private def d3188 : DesubTree := (DG 0 0)
private theorem d3188_ok : checkDesubTree certSigmaS1Tbl h3167_st ((A0.setP 0 1).setS 1 2) d3188 = true := rfl
private def d3186_l2 : List DesubTree := d3188 :: d3186_l3
private theorem d3186_l2_ok : checkDesubChildren certSigmaS1Tbl h3167_st (A0.setP 0 1) 1 T 2 d3186_l2 = true := checkDesubChildren_cons_of d3188_ok d3186_l3_ok
private def d3189 : DesubTree := (DG 0 0)
private theorem d3189_ok : checkDesubTree certSigmaS1Tbl h3167_st ((A0.setP 0 1).setS 1 1) d3189 = true := rfl
private def d3186_l1 : List DesubTree := d3189 :: d3186_l2
private theorem d3186_l1_ok : checkDesubChildren certSigmaS1Tbl h3167_st (A0.setP 0 1) 1 T 1 d3186_l1 = true := checkDesubChildren_cons_of d3189_ok d3186_l2_ok
private def d3190 : DesubTree := (DG 0 0)
private theorem d3190_ok : checkDesubTree certSigmaS1Tbl h3167_st ((A0.setP 0 1).setS 1 0) d3190 = true := rfl
private def d3186_l0 : List DesubTree := d3190 :: d3186_l1
private theorem d3186_l0_ok : checkDesubChildren certSigmaS1Tbl h3167_st (A0.setP 0 1) 1 T 0 d3186_l0 = true := checkDesubChildren_cons_of d3190_ok d3186_l1_ok
private def d3186 : DesubTree := BS 1 d3186_l0
private theorem d3186_ok : checkDesubTree certSigmaS1Tbl h3167_st (A0.setP 0 1) d3186 = true := checkDesubTree_branchS_of rfl d3186_l0_ok
private def d3168_l1 : List DesubTree := d3186 :: d3168_l2
private theorem d3168_l1_ok : checkDesubChildren certSigmaS1Tbl h3167_st A0 0 F 1 d3168_l1 = true := checkDesubChildren_cons_of d3186_ok d3168_l2_ok
private def d3191 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3191_ok : checkDesubTree certSigmaS1Tbl h3167_st (A0.setP 0 0) d3191 = true := rfl
private def d3168_l0 : List DesubTree := d3191 :: d3168_l1
private theorem d3168_l0_ok : checkDesubChildren certSigmaS1Tbl h3167_st A0 0 F 0 d3168_l0 = true := checkDesubChildren_cons_of d3191_ok d3168_l1_ok
private def d3168 : DesubTree := BP 0 d3168_l0
private theorem d3168_ok : checkDesubTree certSigmaS1Tbl h3167_st A0 d3168 = true := checkDesubTree_branchP_of rfl d3168_l0_ok
private def h3167 : HereWit := HD d3168
private theorem h3167_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,F,T,T,F,F,T] h3167 = true := checkHereWit_deadDesub_of (st' := h3167_st) rfl d3168_ok
private def h3193_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,T,T,F,F,T,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F,T,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,T,T,F,F,T,F]] [] [])] 7)
private def d3194_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d3194_tl_ok : checkDesubChildren certSigmaS1Tbl h3193_st A0 0 F 8 d3194_tl = true := rfl
private def d3195 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3195_ok : checkDesubTree certSigmaS1Tbl h3193_st (A0.setP 0 7) d3195 = true := rfl
private def d3194_l7 : List DesubTree := d3195 :: d3194_tl
private theorem d3194_l7_ok : checkDesubChildren certSigmaS1Tbl h3193_st A0 0 F 7 d3194_l7 = true := checkDesubChildren_cons_of d3195_ok d3194_tl_ok
private def d3196 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3196_ok : checkDesubTree certSigmaS1Tbl h3193_st (A0.setP 0 6) d3196 = true := rfl
private def d3194_l6 : List DesubTree := d3196 :: d3194_l7
private theorem d3194_l6_ok : checkDesubChildren certSigmaS1Tbl h3193_st A0 0 F 6 d3194_l6 = true := checkDesubChildren_cons_of d3196_ok d3194_l7_ok
private def d3197 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3197_ok : checkDesubTree certSigmaS1Tbl h3193_st (A0.setP 0 5) d3197 = true := rfl
private def d3194_l5 : List DesubTree := d3197 :: d3194_l6
private theorem d3194_l5_ok : checkDesubChildren certSigmaS1Tbl h3193_st A0 0 F 5 d3194_l5 = true := checkDesubChildren_cons_of d3197_ok d3194_l6_ok
private def d3198 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d3198_ok : checkDesubTree certSigmaS1Tbl h3193_st (A0.setP 0 4) d3198 = true := rfl
private def d3194_l4 : List DesubTree := d3198 :: d3194_l5
private theorem d3194_l4_ok : checkDesubChildren certSigmaS1Tbl h3193_st A0 0 F 4 d3194_l4 = true := checkDesubChildren_cons_of d3198_ok d3194_l5_ok
private def d3199_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3199_tl_ok : checkDesubChildren certSigmaS1Tbl h3193_st (A0.setP 0 3) 1 T 5 d3199_tl = true := rfl
private def d3200 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3200_ok : checkDesubTree certSigmaS1Tbl h3193_st ((A0.setP 0 3).setS 1 4) d3200 = true := rfl
private def d3199_l4 : List DesubTree := d3200 :: d3199_tl
private theorem d3199_l4_ok : checkDesubChildren certSigmaS1Tbl h3193_st (A0.setP 0 3) 1 T 4 d3199_l4 = true := checkDesubChildren_cons_of d3200_ok d3199_tl_ok
private def d3201 : DesubTree := (DG 0 0)
private theorem d3201_ok : checkDesubTree certSigmaS1Tbl h3193_st ((A0.setP 0 3).setS 1 3) d3201 = true := rfl
private def d3199_l3 : List DesubTree := d3201 :: d3199_l4
private theorem d3199_l3_ok : checkDesubChildren certSigmaS1Tbl h3193_st (A0.setP 0 3) 1 T 3 d3199_l3 = true := checkDesubChildren_cons_of d3201_ok d3199_l4_ok
private def d3202 : DesubTree := (DG 0 0)
private theorem d3202_ok : checkDesubTree certSigmaS1Tbl h3193_st ((A0.setP 0 3).setS 1 2) d3202 = true := rfl
private def d3199_l2 : List DesubTree := d3202 :: d3199_l3
private theorem d3199_l2_ok : checkDesubChildren certSigmaS1Tbl h3193_st (A0.setP 0 3) 1 T 2 d3199_l2 = true := checkDesubChildren_cons_of d3202_ok d3199_l3_ok
private def d3203 : DesubTree := (DG 0 0)
private theorem d3203_ok : checkDesubTree certSigmaS1Tbl h3193_st ((A0.setP 0 3).setS 1 1) d3203 = true := rfl
private def d3199_l1 : List DesubTree := d3203 :: d3199_l2
private theorem d3199_l1_ok : checkDesubChildren certSigmaS1Tbl h3193_st (A0.setP 0 3) 1 T 1 d3199_l1 = true := checkDesubChildren_cons_of d3203_ok d3199_l2_ok
private def d3204 : DesubTree := (DG 0 0)
private theorem d3204_ok : checkDesubTree certSigmaS1Tbl h3193_st ((A0.setP 0 3).setS 1 0) d3204 = true := rfl
private def d3199_l0 : List DesubTree := d3204 :: d3199_l1
private theorem d3199_l0_ok : checkDesubChildren certSigmaS1Tbl h3193_st (A0.setP 0 3) 1 T 0 d3199_l0 = true := checkDesubChildren_cons_of d3204_ok d3199_l1_ok
private def d3199 : DesubTree := BS 1 d3199_l0
private theorem d3199_ok : checkDesubTree certSigmaS1Tbl h3193_st (A0.setP 0 3) d3199 = true := checkDesubTree_branchS_of rfl d3199_l0_ok
private def d3194_l3 : List DesubTree := d3199 :: d3194_l4
private theorem d3194_l3_ok : checkDesubChildren certSigmaS1Tbl h3193_st A0 0 F 3 d3194_l3 = true := checkDesubChildren_cons_of d3199_ok d3194_l4_ok
private def d3205_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d3205_tl_ok : checkDesubChildren certSigmaS1Tbl h3193_st (A0.setP 0 2) 1 T 6 d3205_tl = true := rfl
private def d3206 : DesubTree := (DG 0 0)
private theorem d3206_ok : checkDesubTree certSigmaS1Tbl h3193_st ((A0.setP 0 2).setS 1 5) d3206 = true := rfl
private def d3205_l5 : List DesubTree := d3206 :: d3205_tl
private theorem d3205_l5_ok : checkDesubChildren certSigmaS1Tbl h3193_st (A0.setP 0 2) 1 T 5 d3205_l5 = true := checkDesubChildren_cons_of d3206_ok d3205_tl_ok
private def d3207 : DesubTree := (DG 0 0)
private theorem d3207_ok : checkDesubTree certSigmaS1Tbl h3193_st ((A0.setP 0 2).setS 1 4) d3207 = true := rfl
private def d3205_l4 : List DesubTree := d3207 :: d3205_l5
private theorem d3205_l4_ok : checkDesubChildren certSigmaS1Tbl h3193_st (A0.setP 0 2) 1 T 4 d3205_l4 = true := checkDesubChildren_cons_of d3207_ok d3205_l5_ok
private def d3208 : DesubTree := (DG 0 0)
private theorem d3208_ok : checkDesubTree certSigmaS1Tbl h3193_st ((A0.setP 0 2).setS 1 3) d3208 = true := rfl
private def d3205_l3 : List DesubTree := d3208 :: d3205_l4
private theorem d3205_l3_ok : checkDesubChildren certSigmaS1Tbl h3193_st (A0.setP 0 2) 1 T 3 d3205_l3 = true := checkDesubChildren_cons_of d3208_ok d3205_l4_ok
private def d3209 : DesubTree := (DG 0 0)
private theorem d3209_ok : checkDesubTree certSigmaS1Tbl h3193_st ((A0.setP 0 2).setS 1 2) d3209 = true := rfl
private def d3205_l2 : List DesubTree := d3209 :: d3205_l3
private theorem d3205_l2_ok : checkDesubChildren certSigmaS1Tbl h3193_st (A0.setP 0 2) 1 T 2 d3205_l2 = true := checkDesubChildren_cons_of d3209_ok d3205_l3_ok
private def d3210 : DesubTree := (DG 0 0)
private theorem d3210_ok : checkDesubTree certSigmaS1Tbl h3193_st ((A0.setP 0 2).setS 1 1) d3210 = true := rfl
private def d3205_l1 : List DesubTree := d3210 :: d3205_l2
private theorem d3205_l1_ok : checkDesubChildren certSigmaS1Tbl h3193_st (A0.setP 0 2) 1 T 1 d3205_l1 = true := checkDesubChildren_cons_of d3210_ok d3205_l2_ok
private def d3211 : DesubTree := (DG 0 0)
private theorem d3211_ok : checkDesubTree certSigmaS1Tbl h3193_st ((A0.setP 0 2).setS 1 0) d3211 = true := rfl
private def d3205_l0 : List DesubTree := d3211 :: d3205_l1
private theorem d3205_l0_ok : checkDesubChildren certSigmaS1Tbl h3193_st (A0.setP 0 2) 1 T 0 d3205_l0 = true := checkDesubChildren_cons_of d3211_ok d3205_l1_ok
private def d3205 : DesubTree := BS 1 d3205_l0
private theorem d3205_ok : checkDesubTree certSigmaS1Tbl h3193_st (A0.setP 0 2) d3205 = true := checkDesubTree_branchS_of rfl d3205_l0_ok
private def d3194_l2 : List DesubTree := d3205 :: d3194_l3
private theorem d3194_l2_ok : checkDesubChildren certSigmaS1Tbl h3193_st A0 0 F 2 d3194_l2 = true := checkDesubChildren_cons_of d3205_ok d3194_l3_ok
private def d3212_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3212_tl_ok : checkDesubChildren certSigmaS1Tbl h3193_st (A0.setP 0 1) 1 T 4 d3212_tl = true := rfl
private def d3213 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3213_ok : checkDesubTree certSigmaS1Tbl h3193_st ((A0.setP 0 1).setS 1 3) d3213 = true := rfl
private def d3212_l3 : List DesubTree := d3213 :: d3212_tl
private theorem d3212_l3_ok : checkDesubChildren certSigmaS1Tbl h3193_st (A0.setP 0 1) 1 T 3 d3212_l3 = true := checkDesubChildren_cons_of d3213_ok d3212_tl_ok
private def d3214 : DesubTree := (DG 0 0)
private theorem d3214_ok : checkDesubTree certSigmaS1Tbl h3193_st ((A0.setP 0 1).setS 1 2) d3214 = true := rfl
private def d3212_l2 : List DesubTree := d3214 :: d3212_l3
private theorem d3212_l2_ok : checkDesubChildren certSigmaS1Tbl h3193_st (A0.setP 0 1) 1 T 2 d3212_l2 = true := checkDesubChildren_cons_of d3214_ok d3212_l3_ok
private def d3215 : DesubTree := (DG 0 0)
private theorem d3215_ok : checkDesubTree certSigmaS1Tbl h3193_st ((A0.setP 0 1).setS 1 1) d3215 = true := rfl
private def d3212_l1 : List DesubTree := d3215 :: d3212_l2
private theorem d3212_l1_ok : checkDesubChildren certSigmaS1Tbl h3193_st (A0.setP 0 1) 1 T 1 d3212_l1 = true := checkDesubChildren_cons_of d3215_ok d3212_l2_ok
private def d3216 : DesubTree := (DG 0 0)
private theorem d3216_ok : checkDesubTree certSigmaS1Tbl h3193_st ((A0.setP 0 1).setS 1 0) d3216 = true := rfl
private def d3212_l0 : List DesubTree := d3216 :: d3212_l1
private theorem d3212_l0_ok : checkDesubChildren certSigmaS1Tbl h3193_st (A0.setP 0 1) 1 T 0 d3212_l0 = true := checkDesubChildren_cons_of d3216_ok d3212_l1_ok
private def d3212 : DesubTree := BS 1 d3212_l0
private theorem d3212_ok : checkDesubTree certSigmaS1Tbl h3193_st (A0.setP 0 1) d3212 = true := checkDesubTree_branchS_of rfl d3212_l0_ok
private def d3194_l1 : List DesubTree := d3212 :: d3194_l2
private theorem d3194_l1_ok : checkDesubChildren certSigmaS1Tbl h3193_st A0 0 F 1 d3194_l1 = true := checkDesubChildren_cons_of d3212_ok d3194_l2_ok
private def d3217 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3217_ok : checkDesubTree certSigmaS1Tbl h3193_st (A0.setP 0 0) d3217 = true := rfl
private def d3194_l0 : List DesubTree := d3217 :: d3194_l1
private theorem d3194_l0_ok : checkDesubChildren certSigmaS1Tbl h3193_st A0 0 F 0 d3194_l0 = true := checkDesubChildren_cons_of d3217_ok d3194_l1_ok
private def d3194 : DesubTree := BP 0 d3194_l0
private theorem d3194_ok : checkDesubTree certSigmaS1Tbl h3193_st A0 d3194 = true := checkDesubTree_branchP_of rfl d3194_l0_ok
private def h3193 : HereWit := HD d3194
private theorem h3193_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,F,T,T,F,F,T,F] h3193 = true := checkHereWit_deadDesub_of (st' := h3193_st) rfl d3194_ok
private def t3218 : ShortTree := PF
private theorem t3218_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,T,T,F,F,T,F,F] t3218 = true := rfl
private def h3220_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,T,T,F,F,T,F,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F,T,F,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,T,T,F,F,T,F,T]] [] [])] 7)
private def d3221_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d3221_tl_ok : checkDesubChildren certSigmaS1Tbl h3220_st A0 0 F 8 d3221_tl = true := rfl
private def d3222 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3222_ok : checkDesubTree certSigmaS1Tbl h3220_st (A0.setP 0 7) d3222 = true := rfl
private def d3221_l7 : List DesubTree := d3222 :: d3221_tl
private theorem d3221_l7_ok : checkDesubChildren certSigmaS1Tbl h3220_st A0 0 F 7 d3221_l7 = true := checkDesubChildren_cons_of d3222_ok d3221_tl_ok
private def d3223 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3223_ok : checkDesubTree certSigmaS1Tbl h3220_st (A0.setP 0 6) d3223 = true := rfl
private def d3221_l6 : List DesubTree := d3223 :: d3221_l7
private theorem d3221_l6_ok : checkDesubChildren certSigmaS1Tbl h3220_st A0 0 F 6 d3221_l6 = true := checkDesubChildren_cons_of d3223_ok d3221_l7_ok
private def d3224 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3224_ok : checkDesubTree certSigmaS1Tbl h3220_st (A0.setP 0 5) d3224 = true := rfl
private def d3221_l5 : List DesubTree := d3224 :: d3221_l6
private theorem d3221_l5_ok : checkDesubChildren certSigmaS1Tbl h3220_st A0 0 F 5 d3221_l5 = true := checkDesubChildren_cons_of d3224_ok d3221_l6_ok
private def d3225 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d3225_ok : checkDesubTree certSigmaS1Tbl h3220_st (A0.setP 0 4) d3225 = true := rfl
private def d3221_l4 : List DesubTree := d3225 :: d3221_l5
private theorem d3221_l4_ok : checkDesubChildren certSigmaS1Tbl h3220_st A0 0 F 4 d3221_l4 = true := checkDesubChildren_cons_of d3225_ok d3221_l5_ok
private def d3226_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3226_tl_ok : checkDesubChildren certSigmaS1Tbl h3220_st (A0.setP 0 3) 1 T 5 d3226_tl = true := rfl
private def d3227 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3227_ok : checkDesubTree certSigmaS1Tbl h3220_st ((A0.setP 0 3).setS 1 4) d3227 = true := rfl
private def d3226_l4 : List DesubTree := d3227 :: d3226_tl
private theorem d3226_l4_ok : checkDesubChildren certSigmaS1Tbl h3220_st (A0.setP 0 3) 1 T 4 d3226_l4 = true := checkDesubChildren_cons_of d3227_ok d3226_tl_ok
private def d3228 : DesubTree := (DG 0 0)
private theorem d3228_ok : checkDesubTree certSigmaS1Tbl h3220_st ((A0.setP 0 3).setS 1 3) d3228 = true := rfl
private def d3226_l3 : List DesubTree := d3228 :: d3226_l4
private theorem d3226_l3_ok : checkDesubChildren certSigmaS1Tbl h3220_st (A0.setP 0 3) 1 T 3 d3226_l3 = true := checkDesubChildren_cons_of d3228_ok d3226_l4_ok
private def d3229 : DesubTree := (DG 0 0)
private theorem d3229_ok : checkDesubTree certSigmaS1Tbl h3220_st ((A0.setP 0 3).setS 1 2) d3229 = true := rfl
private def d3226_l2 : List DesubTree := d3229 :: d3226_l3
private theorem d3226_l2_ok : checkDesubChildren certSigmaS1Tbl h3220_st (A0.setP 0 3) 1 T 2 d3226_l2 = true := checkDesubChildren_cons_of d3229_ok d3226_l3_ok
private def d3230 : DesubTree := (DG 0 0)
private theorem d3230_ok : checkDesubTree certSigmaS1Tbl h3220_st ((A0.setP 0 3).setS 1 1) d3230 = true := rfl
private def d3226_l1 : List DesubTree := d3230 :: d3226_l2
private theorem d3226_l1_ok : checkDesubChildren certSigmaS1Tbl h3220_st (A0.setP 0 3) 1 T 1 d3226_l1 = true := checkDesubChildren_cons_of d3230_ok d3226_l2_ok
private def d3231 : DesubTree := (DG 0 0)
private theorem d3231_ok : checkDesubTree certSigmaS1Tbl h3220_st ((A0.setP 0 3).setS 1 0) d3231 = true := rfl
private def d3226_l0 : List DesubTree := d3231 :: d3226_l1
private theorem d3226_l0_ok : checkDesubChildren certSigmaS1Tbl h3220_st (A0.setP 0 3) 1 T 0 d3226_l0 = true := checkDesubChildren_cons_of d3231_ok d3226_l1_ok
private def d3226 : DesubTree := BS 1 d3226_l0
private theorem d3226_ok : checkDesubTree certSigmaS1Tbl h3220_st (A0.setP 0 3) d3226 = true := checkDesubTree_branchS_of rfl d3226_l0_ok
private def d3221_l3 : List DesubTree := d3226 :: d3221_l4
private theorem d3221_l3_ok : checkDesubChildren certSigmaS1Tbl h3220_st A0 0 F 3 d3221_l3 = true := checkDesubChildren_cons_of d3226_ok d3221_l4_ok
private def d3232_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d3232_tl_ok : checkDesubChildren certSigmaS1Tbl h3220_st (A0.setP 0 2) 1 T 6 d3232_tl = true := rfl
private def d3233 : DesubTree := (DG 0 0)
private theorem d3233_ok : checkDesubTree certSigmaS1Tbl h3220_st ((A0.setP 0 2).setS 1 5) d3233 = true := rfl
private def d3232_l5 : List DesubTree := d3233 :: d3232_tl
private theorem d3232_l5_ok : checkDesubChildren certSigmaS1Tbl h3220_st (A0.setP 0 2) 1 T 5 d3232_l5 = true := checkDesubChildren_cons_of d3233_ok d3232_tl_ok
private def d3234 : DesubTree := (DG 0 0)
private theorem d3234_ok : checkDesubTree certSigmaS1Tbl h3220_st ((A0.setP 0 2).setS 1 4) d3234 = true := rfl
private def d3232_l4 : List DesubTree := d3234 :: d3232_l5
private theorem d3232_l4_ok : checkDesubChildren certSigmaS1Tbl h3220_st (A0.setP 0 2) 1 T 4 d3232_l4 = true := checkDesubChildren_cons_of d3234_ok d3232_l5_ok
private def d3235 : DesubTree := (DG 0 0)
private theorem d3235_ok : checkDesubTree certSigmaS1Tbl h3220_st ((A0.setP 0 2).setS 1 3) d3235 = true := rfl
private def d3232_l3 : List DesubTree := d3235 :: d3232_l4
private theorem d3232_l3_ok : checkDesubChildren certSigmaS1Tbl h3220_st (A0.setP 0 2) 1 T 3 d3232_l3 = true := checkDesubChildren_cons_of d3235_ok d3232_l4_ok
private def d3236 : DesubTree := (DG 0 0)
private theorem d3236_ok : checkDesubTree certSigmaS1Tbl h3220_st ((A0.setP 0 2).setS 1 2) d3236 = true := rfl
private def d3232_l2 : List DesubTree := d3236 :: d3232_l3
private theorem d3232_l2_ok : checkDesubChildren certSigmaS1Tbl h3220_st (A0.setP 0 2) 1 T 2 d3232_l2 = true := checkDesubChildren_cons_of d3236_ok d3232_l3_ok
private def d3237 : DesubTree := (DG 0 0)
private theorem d3237_ok : checkDesubTree certSigmaS1Tbl h3220_st ((A0.setP 0 2).setS 1 1) d3237 = true := rfl
private def d3232_l1 : List DesubTree := d3237 :: d3232_l2
private theorem d3232_l1_ok : checkDesubChildren certSigmaS1Tbl h3220_st (A0.setP 0 2) 1 T 1 d3232_l1 = true := checkDesubChildren_cons_of d3237_ok d3232_l2_ok
private def d3238 : DesubTree := (DG 0 0)
private theorem d3238_ok : checkDesubTree certSigmaS1Tbl h3220_st ((A0.setP 0 2).setS 1 0) d3238 = true := rfl
private def d3232_l0 : List DesubTree := d3238 :: d3232_l1
private theorem d3232_l0_ok : checkDesubChildren certSigmaS1Tbl h3220_st (A0.setP 0 2) 1 T 0 d3232_l0 = true := checkDesubChildren_cons_of d3238_ok d3232_l1_ok
private def d3232 : DesubTree := BS 1 d3232_l0
private theorem d3232_ok : checkDesubTree certSigmaS1Tbl h3220_st (A0.setP 0 2) d3232 = true := checkDesubTree_branchS_of rfl d3232_l0_ok
private def d3221_l2 : List DesubTree := d3232 :: d3221_l3
private theorem d3221_l2_ok : checkDesubChildren certSigmaS1Tbl h3220_st A0 0 F 2 d3221_l2 = true := checkDesubChildren_cons_of d3232_ok d3221_l3_ok
private def d3239_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3239_tl_ok : checkDesubChildren certSigmaS1Tbl h3220_st (A0.setP 0 1) 1 T 4 d3239_tl = true := rfl
private def d3240 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3240_ok : checkDesubTree certSigmaS1Tbl h3220_st ((A0.setP 0 1).setS 1 3) d3240 = true := rfl
private def d3239_l3 : List DesubTree := d3240 :: d3239_tl
private theorem d3239_l3_ok : checkDesubChildren certSigmaS1Tbl h3220_st (A0.setP 0 1) 1 T 3 d3239_l3 = true := checkDesubChildren_cons_of d3240_ok d3239_tl_ok
private def d3241 : DesubTree := (DG 0 0)
private theorem d3241_ok : checkDesubTree certSigmaS1Tbl h3220_st ((A0.setP 0 1).setS 1 2) d3241 = true := rfl
private def d3239_l2 : List DesubTree := d3241 :: d3239_l3
private theorem d3239_l2_ok : checkDesubChildren certSigmaS1Tbl h3220_st (A0.setP 0 1) 1 T 2 d3239_l2 = true := checkDesubChildren_cons_of d3241_ok d3239_l3_ok
private def d3242 : DesubTree := (DG 0 0)
private theorem d3242_ok : checkDesubTree certSigmaS1Tbl h3220_st ((A0.setP 0 1).setS 1 1) d3242 = true := rfl
private def d3239_l1 : List DesubTree := d3242 :: d3239_l2
private theorem d3239_l1_ok : checkDesubChildren certSigmaS1Tbl h3220_st (A0.setP 0 1) 1 T 1 d3239_l1 = true := checkDesubChildren_cons_of d3242_ok d3239_l2_ok
private def d3243 : DesubTree := (DG 0 0)
private theorem d3243_ok : checkDesubTree certSigmaS1Tbl h3220_st ((A0.setP 0 1).setS 1 0) d3243 = true := rfl
private def d3239_l0 : List DesubTree := d3243 :: d3239_l1
private theorem d3239_l0_ok : checkDesubChildren certSigmaS1Tbl h3220_st (A0.setP 0 1) 1 T 0 d3239_l0 = true := checkDesubChildren_cons_of d3243_ok d3239_l1_ok
private def d3239 : DesubTree := BS 1 d3239_l0
private theorem d3239_ok : checkDesubTree certSigmaS1Tbl h3220_st (A0.setP 0 1) d3239 = true := checkDesubTree_branchS_of rfl d3239_l0_ok
private def d3221_l1 : List DesubTree := d3239 :: d3221_l2
private theorem d3221_l1_ok : checkDesubChildren certSigmaS1Tbl h3220_st A0 0 F 1 d3221_l1 = true := checkDesubChildren_cons_of d3239_ok d3221_l2_ok
private def d3244 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3244_ok : checkDesubTree certSigmaS1Tbl h3220_st (A0.setP 0 0) d3244 = true := rfl
private def d3221_l0 : List DesubTree := d3244 :: d3221_l1
private theorem d3221_l0_ok : checkDesubChildren certSigmaS1Tbl h3220_st A0 0 F 0 d3221_l0 = true := checkDesubChildren_cons_of d3244_ok d3221_l1_ok
private def d3221 : DesubTree := BP 0 d3221_l0
private theorem d3221_ok : checkDesubTree certSigmaS1Tbl h3220_st A0 d3221 = true := checkDesubTree_branchP_of rfl d3221_l0_ok
private def h3220 : HereWit := HD d3221
private theorem h3220_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,F,T,T,F,F,T,F,T] h3220 = true := checkHereWit_deadDesub_of (st' := h3220_st) rfl d3221_ok
private def t3245 : ShortTree := PF
private theorem t3245_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,T,T,F,F,T,F,T,F] t3245 = true := rfl
private def h3247_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,T,T,F,F,T,F,T,T]] [] [])] 7)
private def d3248_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d3248_tl_ok : checkDesubChildren certSigmaS1Tbl h3247_st A0 0 F 8 d3248_tl = true := rfl
private def d3249 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3249_ok : checkDesubTree certSigmaS1Tbl h3247_st (A0.setP 0 7) d3249 = true := rfl
private def d3248_l7 : List DesubTree := d3249 :: d3248_tl
private theorem d3248_l7_ok : checkDesubChildren certSigmaS1Tbl h3247_st A0 0 F 7 d3248_l7 = true := checkDesubChildren_cons_of d3249_ok d3248_tl_ok
private def d3250 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3250_ok : checkDesubTree certSigmaS1Tbl h3247_st (A0.setP 0 6) d3250 = true := rfl
private def d3248_l6 : List DesubTree := d3250 :: d3248_l7
private theorem d3248_l6_ok : checkDesubChildren certSigmaS1Tbl h3247_st A0 0 F 6 d3248_l6 = true := checkDesubChildren_cons_of d3250_ok d3248_l7_ok
private def d3251 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3251_ok : checkDesubTree certSigmaS1Tbl h3247_st (A0.setP 0 5) d3251 = true := rfl
private def d3248_l5 : List DesubTree := d3251 :: d3248_l6
private theorem d3248_l5_ok : checkDesubChildren certSigmaS1Tbl h3247_st A0 0 F 5 d3248_l5 = true := checkDesubChildren_cons_of d3251_ok d3248_l6_ok
private def d3252 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d3252_ok : checkDesubTree certSigmaS1Tbl h3247_st (A0.setP 0 4) d3252 = true := rfl
private def d3248_l4 : List DesubTree := d3252 :: d3248_l5
private theorem d3248_l4_ok : checkDesubChildren certSigmaS1Tbl h3247_st A0 0 F 4 d3248_l4 = true := checkDesubChildren_cons_of d3252_ok d3248_l5_ok
private def d3253_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3253_tl_ok : checkDesubChildren certSigmaS1Tbl h3247_st (A0.setP 0 3) 1 T 5 d3253_tl = true := rfl
private def d3254 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3254_ok : checkDesubTree certSigmaS1Tbl h3247_st ((A0.setP 0 3).setS 1 4) d3254 = true := rfl
private def d3253_l4 : List DesubTree := d3254 :: d3253_tl
private theorem d3253_l4_ok : checkDesubChildren certSigmaS1Tbl h3247_st (A0.setP 0 3) 1 T 4 d3253_l4 = true := checkDesubChildren_cons_of d3254_ok d3253_tl_ok
private def d3255 : DesubTree := (DG 0 0)
private theorem d3255_ok : checkDesubTree certSigmaS1Tbl h3247_st ((A0.setP 0 3).setS 1 3) d3255 = true := rfl
private def d3253_l3 : List DesubTree := d3255 :: d3253_l4
private theorem d3253_l3_ok : checkDesubChildren certSigmaS1Tbl h3247_st (A0.setP 0 3) 1 T 3 d3253_l3 = true := checkDesubChildren_cons_of d3255_ok d3253_l4_ok
private def d3256 : DesubTree := (DG 0 0)
private theorem d3256_ok : checkDesubTree certSigmaS1Tbl h3247_st ((A0.setP 0 3).setS 1 2) d3256 = true := rfl
private def d3253_l2 : List DesubTree := d3256 :: d3253_l3
private theorem d3253_l2_ok : checkDesubChildren certSigmaS1Tbl h3247_st (A0.setP 0 3) 1 T 2 d3253_l2 = true := checkDesubChildren_cons_of d3256_ok d3253_l3_ok
private def d3257 : DesubTree := (DG 0 0)
private theorem d3257_ok : checkDesubTree certSigmaS1Tbl h3247_st ((A0.setP 0 3).setS 1 1) d3257 = true := rfl
private def d3253_l1 : List DesubTree := d3257 :: d3253_l2
private theorem d3253_l1_ok : checkDesubChildren certSigmaS1Tbl h3247_st (A0.setP 0 3) 1 T 1 d3253_l1 = true := checkDesubChildren_cons_of d3257_ok d3253_l2_ok
private def d3258 : DesubTree := (DG 0 0)
private theorem d3258_ok : checkDesubTree certSigmaS1Tbl h3247_st ((A0.setP 0 3).setS 1 0) d3258 = true := rfl
private def d3253_l0 : List DesubTree := d3258 :: d3253_l1
private theorem d3253_l0_ok : checkDesubChildren certSigmaS1Tbl h3247_st (A0.setP 0 3) 1 T 0 d3253_l0 = true := checkDesubChildren_cons_of d3258_ok d3253_l1_ok
private def d3253 : DesubTree := BS 1 d3253_l0
private theorem d3253_ok : checkDesubTree certSigmaS1Tbl h3247_st (A0.setP 0 3) d3253 = true := checkDesubTree_branchS_of rfl d3253_l0_ok
private def d3248_l3 : List DesubTree := d3253 :: d3248_l4
private theorem d3248_l3_ok : checkDesubChildren certSigmaS1Tbl h3247_st A0 0 F 3 d3248_l3 = true := checkDesubChildren_cons_of d3253_ok d3248_l4_ok
private def d3259_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d3259_tl_ok : checkDesubChildren certSigmaS1Tbl h3247_st (A0.setP 0 2) 1 T 6 d3259_tl = true := rfl
private def d3260 : DesubTree := (DG 0 0)
private theorem d3260_ok : checkDesubTree certSigmaS1Tbl h3247_st ((A0.setP 0 2).setS 1 5) d3260 = true := rfl
private def d3259_l5 : List DesubTree := d3260 :: d3259_tl
private theorem d3259_l5_ok : checkDesubChildren certSigmaS1Tbl h3247_st (A0.setP 0 2) 1 T 5 d3259_l5 = true := checkDesubChildren_cons_of d3260_ok d3259_tl_ok
private def d3261 : DesubTree := (DG 0 0)
private theorem d3261_ok : checkDesubTree certSigmaS1Tbl h3247_st ((A0.setP 0 2).setS 1 4) d3261 = true := rfl
private def d3259_l4 : List DesubTree := d3261 :: d3259_l5
private theorem d3259_l4_ok : checkDesubChildren certSigmaS1Tbl h3247_st (A0.setP 0 2) 1 T 4 d3259_l4 = true := checkDesubChildren_cons_of d3261_ok d3259_l5_ok
private def d3262 : DesubTree := (DG 0 0)
private theorem d3262_ok : checkDesubTree certSigmaS1Tbl h3247_st ((A0.setP 0 2).setS 1 3) d3262 = true := rfl
private def d3259_l3 : List DesubTree := d3262 :: d3259_l4
private theorem d3259_l3_ok : checkDesubChildren certSigmaS1Tbl h3247_st (A0.setP 0 2) 1 T 3 d3259_l3 = true := checkDesubChildren_cons_of d3262_ok d3259_l4_ok
private def d3263 : DesubTree := (DG 0 0)
private theorem d3263_ok : checkDesubTree certSigmaS1Tbl h3247_st ((A0.setP 0 2).setS 1 2) d3263 = true := rfl
private def d3259_l2 : List DesubTree := d3263 :: d3259_l3
private theorem d3259_l2_ok : checkDesubChildren certSigmaS1Tbl h3247_st (A0.setP 0 2) 1 T 2 d3259_l2 = true := checkDesubChildren_cons_of d3263_ok d3259_l3_ok
private def d3264 : DesubTree := (DG 0 0)
private theorem d3264_ok : checkDesubTree certSigmaS1Tbl h3247_st ((A0.setP 0 2).setS 1 1) d3264 = true := rfl
private def d3259_l1 : List DesubTree := d3264 :: d3259_l2
private theorem d3259_l1_ok : checkDesubChildren certSigmaS1Tbl h3247_st (A0.setP 0 2) 1 T 1 d3259_l1 = true := checkDesubChildren_cons_of d3264_ok d3259_l2_ok
private def d3265 : DesubTree := (DG 0 0)
private theorem d3265_ok : checkDesubTree certSigmaS1Tbl h3247_st ((A0.setP 0 2).setS 1 0) d3265 = true := rfl
private def d3259_l0 : List DesubTree := d3265 :: d3259_l1
private theorem d3259_l0_ok : checkDesubChildren certSigmaS1Tbl h3247_st (A0.setP 0 2) 1 T 0 d3259_l0 = true := checkDesubChildren_cons_of d3265_ok d3259_l1_ok
private def d3259 : DesubTree := BS 1 d3259_l0
private theorem d3259_ok : checkDesubTree certSigmaS1Tbl h3247_st (A0.setP 0 2) d3259 = true := checkDesubTree_branchS_of rfl d3259_l0_ok
private def d3248_l2 : List DesubTree := d3259 :: d3248_l3
private theorem d3248_l2_ok : checkDesubChildren certSigmaS1Tbl h3247_st A0 0 F 2 d3248_l2 = true := checkDesubChildren_cons_of d3259_ok d3248_l3_ok
private def d3266_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3266_tl_ok : checkDesubChildren certSigmaS1Tbl h3247_st (A0.setP 0 1) 1 T 4 d3266_tl = true := rfl
private def d3267 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3267_ok : checkDesubTree certSigmaS1Tbl h3247_st ((A0.setP 0 1).setS 1 3) d3267 = true := rfl
private def d3266_l3 : List DesubTree := d3267 :: d3266_tl
private theorem d3266_l3_ok : checkDesubChildren certSigmaS1Tbl h3247_st (A0.setP 0 1) 1 T 3 d3266_l3 = true := checkDesubChildren_cons_of d3267_ok d3266_tl_ok
private def d3268 : DesubTree := (DG 0 0)
private theorem d3268_ok : checkDesubTree certSigmaS1Tbl h3247_st ((A0.setP 0 1).setS 1 2) d3268 = true := rfl
private def d3266_l2 : List DesubTree := d3268 :: d3266_l3
private theorem d3266_l2_ok : checkDesubChildren certSigmaS1Tbl h3247_st (A0.setP 0 1) 1 T 2 d3266_l2 = true := checkDesubChildren_cons_of d3268_ok d3266_l3_ok
private def d3269 : DesubTree := (DG 0 0)
private theorem d3269_ok : checkDesubTree certSigmaS1Tbl h3247_st ((A0.setP 0 1).setS 1 1) d3269 = true := rfl
private def d3266_l1 : List DesubTree := d3269 :: d3266_l2
private theorem d3266_l1_ok : checkDesubChildren certSigmaS1Tbl h3247_st (A0.setP 0 1) 1 T 1 d3266_l1 = true := checkDesubChildren_cons_of d3269_ok d3266_l2_ok
private def d3270 : DesubTree := (DG 0 0)
private theorem d3270_ok : checkDesubTree certSigmaS1Tbl h3247_st ((A0.setP 0 1).setS 1 0) d3270 = true := rfl
private def d3266_l0 : List DesubTree := d3270 :: d3266_l1
private theorem d3266_l0_ok : checkDesubChildren certSigmaS1Tbl h3247_st (A0.setP 0 1) 1 T 0 d3266_l0 = true := checkDesubChildren_cons_of d3270_ok d3266_l1_ok
private def d3266 : DesubTree := BS 1 d3266_l0
private theorem d3266_ok : checkDesubTree certSigmaS1Tbl h3247_st (A0.setP 0 1) d3266 = true := checkDesubTree_branchS_of rfl d3266_l0_ok
private def d3248_l1 : List DesubTree := d3266 :: d3248_l2
private theorem d3248_l1_ok : checkDesubChildren certSigmaS1Tbl h3247_st A0 0 F 1 d3248_l1 = true := checkDesubChildren_cons_of d3266_ok d3248_l2_ok
private def d3271 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3271_ok : checkDesubTree certSigmaS1Tbl h3247_st (A0.setP 0 0) d3271 = true := rfl
private def d3248_l0 : List DesubTree := d3271 :: d3248_l1
private theorem d3248_l0_ok : checkDesubChildren certSigmaS1Tbl h3247_st A0 0 F 0 d3248_l0 = true := checkDesubChildren_cons_of d3271_ok d3248_l1_ok
private def d3248 : DesubTree := BP 0 d3248_l0
private theorem d3248_ok : checkDesubTree certSigmaS1Tbl h3247_st A0 d3248 = true := checkDesubTree_branchP_of rfl d3248_l0_ok
private def h3247 : HereWit := HD d3248
private theorem h3247_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,F,T,T,F,F,T,F,T,T] h3247 = true := checkHereWit_deadDesub_of (st' := h3247_st) rfl d3248_ok
private def h3273_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,T,T,F,F,T,F,T,T,F]] [] [])] 7)
private def d3274_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d3274_tl_ok : checkDesubChildren certSigmaS1Tbl h3273_st A0 0 F 8 d3274_tl = true := rfl
private def d3275 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3275_ok : checkDesubTree certSigmaS1Tbl h3273_st (A0.setP 0 7) d3275 = true := rfl
private def d3274_l7 : List DesubTree := d3275 :: d3274_tl
private theorem d3274_l7_ok : checkDesubChildren certSigmaS1Tbl h3273_st A0 0 F 7 d3274_l7 = true := checkDesubChildren_cons_of d3275_ok d3274_tl_ok
private def d3276 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3276_ok : checkDesubTree certSigmaS1Tbl h3273_st (A0.setP 0 6) d3276 = true := rfl
private def d3274_l6 : List DesubTree := d3276 :: d3274_l7
private theorem d3274_l6_ok : checkDesubChildren certSigmaS1Tbl h3273_st A0 0 F 6 d3274_l6 = true := checkDesubChildren_cons_of d3276_ok d3274_l7_ok
private def d3277 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3277_ok : checkDesubTree certSigmaS1Tbl h3273_st (A0.setP 0 5) d3277 = true := rfl
private def d3274_l5 : List DesubTree := d3277 :: d3274_l6
private theorem d3274_l5_ok : checkDesubChildren certSigmaS1Tbl h3273_st A0 0 F 5 d3274_l5 = true := checkDesubChildren_cons_of d3277_ok d3274_l6_ok
private def d3278 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d3278_ok : checkDesubTree certSigmaS1Tbl h3273_st (A0.setP 0 4) d3278 = true := rfl
private def d3274_l4 : List DesubTree := d3278 :: d3274_l5
private theorem d3274_l4_ok : checkDesubChildren certSigmaS1Tbl h3273_st A0 0 F 4 d3274_l4 = true := checkDesubChildren_cons_of d3278_ok d3274_l5_ok
private def d3279_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3279_tl_ok : checkDesubChildren certSigmaS1Tbl h3273_st (A0.setP 0 3) 1 T 5 d3279_tl = true := rfl
private def d3280 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3280_ok : checkDesubTree certSigmaS1Tbl h3273_st ((A0.setP 0 3).setS 1 4) d3280 = true := rfl
private def d3279_l4 : List DesubTree := d3280 :: d3279_tl
private theorem d3279_l4_ok : checkDesubChildren certSigmaS1Tbl h3273_st (A0.setP 0 3) 1 T 4 d3279_l4 = true := checkDesubChildren_cons_of d3280_ok d3279_tl_ok
private def d3281 : DesubTree := (DG 0 0)
private theorem d3281_ok : checkDesubTree certSigmaS1Tbl h3273_st ((A0.setP 0 3).setS 1 3) d3281 = true := rfl
private def d3279_l3 : List DesubTree := d3281 :: d3279_l4
private theorem d3279_l3_ok : checkDesubChildren certSigmaS1Tbl h3273_st (A0.setP 0 3) 1 T 3 d3279_l3 = true := checkDesubChildren_cons_of d3281_ok d3279_l4_ok
private def d3282 : DesubTree := (DG 0 0)
private theorem d3282_ok : checkDesubTree certSigmaS1Tbl h3273_st ((A0.setP 0 3).setS 1 2) d3282 = true := rfl
private def d3279_l2 : List DesubTree := d3282 :: d3279_l3
private theorem d3279_l2_ok : checkDesubChildren certSigmaS1Tbl h3273_st (A0.setP 0 3) 1 T 2 d3279_l2 = true := checkDesubChildren_cons_of d3282_ok d3279_l3_ok
private def d3283 : DesubTree := (DG 0 0)
private theorem d3283_ok : checkDesubTree certSigmaS1Tbl h3273_st ((A0.setP 0 3).setS 1 1) d3283 = true := rfl
private def d3279_l1 : List DesubTree := d3283 :: d3279_l2
private theorem d3279_l1_ok : checkDesubChildren certSigmaS1Tbl h3273_st (A0.setP 0 3) 1 T 1 d3279_l1 = true := checkDesubChildren_cons_of d3283_ok d3279_l2_ok
private def d3284 : DesubTree := (DG 0 0)
private theorem d3284_ok : checkDesubTree certSigmaS1Tbl h3273_st ((A0.setP 0 3).setS 1 0) d3284 = true := rfl
private def d3279_l0 : List DesubTree := d3284 :: d3279_l1
private theorem d3279_l0_ok : checkDesubChildren certSigmaS1Tbl h3273_st (A0.setP 0 3) 1 T 0 d3279_l0 = true := checkDesubChildren_cons_of d3284_ok d3279_l1_ok
private def d3279 : DesubTree := BS 1 d3279_l0
private theorem d3279_ok : checkDesubTree certSigmaS1Tbl h3273_st (A0.setP 0 3) d3279 = true := checkDesubTree_branchS_of rfl d3279_l0_ok
private def d3274_l3 : List DesubTree := d3279 :: d3274_l4
private theorem d3274_l3_ok : checkDesubChildren certSigmaS1Tbl h3273_st A0 0 F 3 d3274_l3 = true := checkDesubChildren_cons_of d3279_ok d3274_l4_ok
private def d3285_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d3285_tl_ok : checkDesubChildren certSigmaS1Tbl h3273_st (A0.setP 0 2) 1 T 6 d3285_tl = true := rfl
private def d3286 : DesubTree := (DG 0 0)
private theorem d3286_ok : checkDesubTree certSigmaS1Tbl h3273_st ((A0.setP 0 2).setS 1 5) d3286 = true := rfl
private def d3285_l5 : List DesubTree := d3286 :: d3285_tl
private theorem d3285_l5_ok : checkDesubChildren certSigmaS1Tbl h3273_st (A0.setP 0 2) 1 T 5 d3285_l5 = true := checkDesubChildren_cons_of d3286_ok d3285_tl_ok
private def d3287 : DesubTree := (DG 0 0)
private theorem d3287_ok : checkDesubTree certSigmaS1Tbl h3273_st ((A0.setP 0 2).setS 1 4) d3287 = true := rfl
private def d3285_l4 : List DesubTree := d3287 :: d3285_l5
private theorem d3285_l4_ok : checkDesubChildren certSigmaS1Tbl h3273_st (A0.setP 0 2) 1 T 4 d3285_l4 = true := checkDesubChildren_cons_of d3287_ok d3285_l5_ok
private def d3288 : DesubTree := (DG 0 0)
private theorem d3288_ok : checkDesubTree certSigmaS1Tbl h3273_st ((A0.setP 0 2).setS 1 3) d3288 = true := rfl
private def d3285_l3 : List DesubTree := d3288 :: d3285_l4
private theorem d3285_l3_ok : checkDesubChildren certSigmaS1Tbl h3273_st (A0.setP 0 2) 1 T 3 d3285_l3 = true := checkDesubChildren_cons_of d3288_ok d3285_l4_ok
private def d3289 : DesubTree := (DG 0 0)
private theorem d3289_ok : checkDesubTree certSigmaS1Tbl h3273_st ((A0.setP 0 2).setS 1 2) d3289 = true := rfl
private def d3285_l2 : List DesubTree := d3289 :: d3285_l3
private theorem d3285_l2_ok : checkDesubChildren certSigmaS1Tbl h3273_st (A0.setP 0 2) 1 T 2 d3285_l2 = true := checkDesubChildren_cons_of d3289_ok d3285_l3_ok
private def d3290 : DesubTree := (DG 0 0)
private theorem d3290_ok : checkDesubTree certSigmaS1Tbl h3273_st ((A0.setP 0 2).setS 1 1) d3290 = true := rfl
private def d3285_l1 : List DesubTree := d3290 :: d3285_l2
private theorem d3285_l1_ok : checkDesubChildren certSigmaS1Tbl h3273_st (A0.setP 0 2) 1 T 1 d3285_l1 = true := checkDesubChildren_cons_of d3290_ok d3285_l2_ok
private def d3291 : DesubTree := (DG 0 0)
private theorem d3291_ok : checkDesubTree certSigmaS1Tbl h3273_st ((A0.setP 0 2).setS 1 0) d3291 = true := rfl
private def d3285_l0 : List DesubTree := d3291 :: d3285_l1
private theorem d3285_l0_ok : checkDesubChildren certSigmaS1Tbl h3273_st (A0.setP 0 2) 1 T 0 d3285_l0 = true := checkDesubChildren_cons_of d3291_ok d3285_l1_ok
private def d3285 : DesubTree := BS 1 d3285_l0
private theorem d3285_ok : checkDesubTree certSigmaS1Tbl h3273_st (A0.setP 0 2) d3285 = true := checkDesubTree_branchS_of rfl d3285_l0_ok
private def d3274_l2 : List DesubTree := d3285 :: d3274_l3
private theorem d3274_l2_ok : checkDesubChildren certSigmaS1Tbl h3273_st A0 0 F 2 d3274_l2 = true := checkDesubChildren_cons_of d3285_ok d3274_l3_ok
private def d3292_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3292_tl_ok : checkDesubChildren certSigmaS1Tbl h3273_st (A0.setP 0 1) 1 T 4 d3292_tl = true := rfl
private def d3293 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3293_ok : checkDesubTree certSigmaS1Tbl h3273_st ((A0.setP 0 1).setS 1 3) d3293 = true := rfl
private def d3292_l3 : List DesubTree := d3293 :: d3292_tl
private theorem d3292_l3_ok : checkDesubChildren certSigmaS1Tbl h3273_st (A0.setP 0 1) 1 T 3 d3292_l3 = true := checkDesubChildren_cons_of d3293_ok d3292_tl_ok
private def d3294 : DesubTree := (DG 0 0)
private theorem d3294_ok : checkDesubTree certSigmaS1Tbl h3273_st ((A0.setP 0 1).setS 1 2) d3294 = true := rfl
private def d3292_l2 : List DesubTree := d3294 :: d3292_l3
private theorem d3292_l2_ok : checkDesubChildren certSigmaS1Tbl h3273_st (A0.setP 0 1) 1 T 2 d3292_l2 = true := checkDesubChildren_cons_of d3294_ok d3292_l3_ok
private def d3295 : DesubTree := (DG 0 0)
private theorem d3295_ok : checkDesubTree certSigmaS1Tbl h3273_st ((A0.setP 0 1).setS 1 1) d3295 = true := rfl
private def d3292_l1 : List DesubTree := d3295 :: d3292_l2
private theorem d3292_l1_ok : checkDesubChildren certSigmaS1Tbl h3273_st (A0.setP 0 1) 1 T 1 d3292_l1 = true := checkDesubChildren_cons_of d3295_ok d3292_l2_ok
private def d3296 : DesubTree := (DG 0 0)
private theorem d3296_ok : checkDesubTree certSigmaS1Tbl h3273_st ((A0.setP 0 1).setS 1 0) d3296 = true := rfl
private def d3292_l0 : List DesubTree := d3296 :: d3292_l1
private theorem d3292_l0_ok : checkDesubChildren certSigmaS1Tbl h3273_st (A0.setP 0 1) 1 T 0 d3292_l0 = true := checkDesubChildren_cons_of d3296_ok d3292_l1_ok
private def d3292 : DesubTree := BS 1 d3292_l0
private theorem d3292_ok : checkDesubTree certSigmaS1Tbl h3273_st (A0.setP 0 1) d3292 = true := checkDesubTree_branchS_of rfl d3292_l0_ok
private def d3274_l1 : List DesubTree := d3292 :: d3274_l2
private theorem d3274_l1_ok : checkDesubChildren certSigmaS1Tbl h3273_st A0 0 F 1 d3274_l1 = true := checkDesubChildren_cons_of d3292_ok d3274_l2_ok
private def d3297 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3297_ok : checkDesubTree certSigmaS1Tbl h3273_st (A0.setP 0 0) d3297 = true := rfl
private def d3274_l0 : List DesubTree := d3297 :: d3274_l1
private theorem d3274_l0_ok : checkDesubChildren certSigmaS1Tbl h3273_st A0 0 F 0 d3274_l0 = true := checkDesubChildren_cons_of d3297_ok d3274_l1_ok
private def d3274 : DesubTree := BP 0 d3274_l0
private theorem d3274_ok : checkDesubTree certSigmaS1Tbl h3273_st A0 d3274 = true := checkDesubTree_branchP_of rfl d3274_l0_ok
private def h3273 : HereWit := HD d3274
private theorem h3273_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,F,T,T,F,F,T,F,T,T,F] h3273 = true := checkHereWit_deadDesub_of (st' := h3273_st) rfl d3274_ok
private def t3298 : ShortTree := (SL (HS (SW 549 0 1 2 0 [2,0,1,3,5,4,6,7,8])))
private theorem t3298_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,T,T,F,F,T,F,T,T,F,F] t3298 = true := rfl
private def t3299 : ShortTree := PF
private theorem t3299_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,T,T,F,F,T,F,T,T,F,T] t3299 = true := rfl
private def t3272 : ShortTree := SN (some h3273) t3298 t3299
private theorem t3272_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,T,T,F,F,T,F,T,T,F] t3272 = true := checkShortTree_node_of h3273_ok t3298_ok t3299_ok
private def t3300 : ShortTree := PF
private theorem t3300_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,T,T,F,F,T,F,T,T,T] t3300 = true := rfl
private def t3246 : ShortTree := SN (some h3247) t3272 t3300
private theorem t3246_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,T,T,F,F,T,F,T,T] t3246 = true := checkShortTree_node_of h3247_ok t3272_ok t3300_ok
private def t3219 : ShortTree := SN (some h3220) t3245 t3246
private theorem t3219_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,T,T,F,F,T,F,T] t3219 = true := checkShortTree_node_of h3220_ok t3245_ok t3246_ok
private def t3192 : ShortTree := SN (some h3193) t3218 t3219
private theorem t3192_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,T,T,F,F,T,F] t3192 = true := checkShortTree_node_of h3193_ok t3218_ok t3219_ok
private def h3302_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,T,T,F,F,T,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F,T,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,T,T,F,F,T,T]] [] [])] 7)
private def d3303_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d3303_tl_ok : checkDesubChildren certSigmaS1Tbl h3302_st A0 0 F 8 d3303_tl = true := rfl
private def d3304 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3304_ok : checkDesubTree certSigmaS1Tbl h3302_st (A0.setP 0 7) d3304 = true := rfl
private def d3303_l7 : List DesubTree := d3304 :: d3303_tl
private theorem d3303_l7_ok : checkDesubChildren certSigmaS1Tbl h3302_st A0 0 F 7 d3303_l7 = true := checkDesubChildren_cons_of d3304_ok d3303_tl_ok
private def d3305 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3305_ok : checkDesubTree certSigmaS1Tbl h3302_st (A0.setP 0 6) d3305 = true := rfl
private def d3303_l6 : List DesubTree := d3305 :: d3303_l7
private theorem d3303_l6_ok : checkDesubChildren certSigmaS1Tbl h3302_st A0 0 F 6 d3303_l6 = true := checkDesubChildren_cons_of d3305_ok d3303_l7_ok
private def d3306 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3306_ok : checkDesubTree certSigmaS1Tbl h3302_st (A0.setP 0 5) d3306 = true := rfl
private def d3303_l5 : List DesubTree := d3306 :: d3303_l6
private theorem d3303_l5_ok : checkDesubChildren certSigmaS1Tbl h3302_st A0 0 F 5 d3303_l5 = true := checkDesubChildren_cons_of d3306_ok d3303_l6_ok
private def d3307 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d3307_ok : checkDesubTree certSigmaS1Tbl h3302_st (A0.setP 0 4) d3307 = true := rfl
private def d3303_l4 : List DesubTree := d3307 :: d3303_l5
private theorem d3303_l4_ok : checkDesubChildren certSigmaS1Tbl h3302_st A0 0 F 4 d3303_l4 = true := checkDesubChildren_cons_of d3307_ok d3303_l5_ok
private def d3308_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3308_tl_ok : checkDesubChildren certSigmaS1Tbl h3302_st (A0.setP 0 3) 1 T 5 d3308_tl = true := rfl
private def d3309 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3309_ok : checkDesubTree certSigmaS1Tbl h3302_st ((A0.setP 0 3).setS 1 4) d3309 = true := rfl
private def d3308_l4 : List DesubTree := d3309 :: d3308_tl
private theorem d3308_l4_ok : checkDesubChildren certSigmaS1Tbl h3302_st (A0.setP 0 3) 1 T 4 d3308_l4 = true := checkDesubChildren_cons_of d3309_ok d3308_tl_ok
private def d3310 : DesubTree := (DG 0 0)
private theorem d3310_ok : checkDesubTree certSigmaS1Tbl h3302_st ((A0.setP 0 3).setS 1 3) d3310 = true := rfl
private def d3308_l3 : List DesubTree := d3310 :: d3308_l4
private theorem d3308_l3_ok : checkDesubChildren certSigmaS1Tbl h3302_st (A0.setP 0 3) 1 T 3 d3308_l3 = true := checkDesubChildren_cons_of d3310_ok d3308_l4_ok
private def d3311 : DesubTree := (DG 0 0)
private theorem d3311_ok : checkDesubTree certSigmaS1Tbl h3302_st ((A0.setP 0 3).setS 1 2) d3311 = true := rfl
private def d3308_l2 : List DesubTree := d3311 :: d3308_l3
private theorem d3308_l2_ok : checkDesubChildren certSigmaS1Tbl h3302_st (A0.setP 0 3) 1 T 2 d3308_l2 = true := checkDesubChildren_cons_of d3311_ok d3308_l3_ok
private def d3312 : DesubTree := (DG 0 0)
private theorem d3312_ok : checkDesubTree certSigmaS1Tbl h3302_st ((A0.setP 0 3).setS 1 1) d3312 = true := rfl
private def d3308_l1 : List DesubTree := d3312 :: d3308_l2
private theorem d3308_l1_ok : checkDesubChildren certSigmaS1Tbl h3302_st (A0.setP 0 3) 1 T 1 d3308_l1 = true := checkDesubChildren_cons_of d3312_ok d3308_l2_ok
private def d3313 : DesubTree := (DG 0 0)
private theorem d3313_ok : checkDesubTree certSigmaS1Tbl h3302_st ((A0.setP 0 3).setS 1 0) d3313 = true := rfl
private def d3308_l0 : List DesubTree := d3313 :: d3308_l1
private theorem d3308_l0_ok : checkDesubChildren certSigmaS1Tbl h3302_st (A0.setP 0 3) 1 T 0 d3308_l0 = true := checkDesubChildren_cons_of d3313_ok d3308_l1_ok
private def d3308 : DesubTree := BS 1 d3308_l0
private theorem d3308_ok : checkDesubTree certSigmaS1Tbl h3302_st (A0.setP 0 3) d3308 = true := checkDesubTree_branchS_of rfl d3308_l0_ok
private def d3303_l3 : List DesubTree := d3308 :: d3303_l4
private theorem d3303_l3_ok : checkDesubChildren certSigmaS1Tbl h3302_st A0 0 F 3 d3303_l3 = true := checkDesubChildren_cons_of d3308_ok d3303_l4_ok
private def d3314_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d3314_tl_ok : checkDesubChildren certSigmaS1Tbl h3302_st (A0.setP 0 2) 1 T 6 d3314_tl = true := rfl
private def d3315 : DesubTree := (DG 0 0)
private theorem d3315_ok : checkDesubTree certSigmaS1Tbl h3302_st ((A0.setP 0 2).setS 1 5) d3315 = true := rfl
private def d3314_l5 : List DesubTree := d3315 :: d3314_tl
private theorem d3314_l5_ok : checkDesubChildren certSigmaS1Tbl h3302_st (A0.setP 0 2) 1 T 5 d3314_l5 = true := checkDesubChildren_cons_of d3315_ok d3314_tl_ok
private def d3316 : DesubTree := (DG 0 0)
private theorem d3316_ok : checkDesubTree certSigmaS1Tbl h3302_st ((A0.setP 0 2).setS 1 4) d3316 = true := rfl
private def d3314_l4 : List DesubTree := d3316 :: d3314_l5
private theorem d3314_l4_ok : checkDesubChildren certSigmaS1Tbl h3302_st (A0.setP 0 2) 1 T 4 d3314_l4 = true := checkDesubChildren_cons_of d3316_ok d3314_l5_ok
private def d3317 : DesubTree := (DG 0 0)
private theorem d3317_ok : checkDesubTree certSigmaS1Tbl h3302_st ((A0.setP 0 2).setS 1 3) d3317 = true := rfl
private def d3314_l3 : List DesubTree := d3317 :: d3314_l4
private theorem d3314_l3_ok : checkDesubChildren certSigmaS1Tbl h3302_st (A0.setP 0 2) 1 T 3 d3314_l3 = true := checkDesubChildren_cons_of d3317_ok d3314_l4_ok
private def d3318 : DesubTree := (DG 0 0)
private theorem d3318_ok : checkDesubTree certSigmaS1Tbl h3302_st ((A0.setP 0 2).setS 1 2) d3318 = true := rfl
private def d3314_l2 : List DesubTree := d3318 :: d3314_l3
private theorem d3314_l2_ok : checkDesubChildren certSigmaS1Tbl h3302_st (A0.setP 0 2) 1 T 2 d3314_l2 = true := checkDesubChildren_cons_of d3318_ok d3314_l3_ok
private def d3319 : DesubTree := (DG 0 0)
private theorem d3319_ok : checkDesubTree certSigmaS1Tbl h3302_st ((A0.setP 0 2).setS 1 1) d3319 = true := rfl
private def d3314_l1 : List DesubTree := d3319 :: d3314_l2
private theorem d3314_l1_ok : checkDesubChildren certSigmaS1Tbl h3302_st (A0.setP 0 2) 1 T 1 d3314_l1 = true := checkDesubChildren_cons_of d3319_ok d3314_l2_ok
private def d3320 : DesubTree := (DG 0 0)
private theorem d3320_ok : checkDesubTree certSigmaS1Tbl h3302_st ((A0.setP 0 2).setS 1 0) d3320 = true := rfl
private def d3314_l0 : List DesubTree := d3320 :: d3314_l1
private theorem d3314_l0_ok : checkDesubChildren certSigmaS1Tbl h3302_st (A0.setP 0 2) 1 T 0 d3314_l0 = true := checkDesubChildren_cons_of d3320_ok d3314_l1_ok
private def d3314 : DesubTree := BS 1 d3314_l0
private theorem d3314_ok : checkDesubTree certSigmaS1Tbl h3302_st (A0.setP 0 2) d3314 = true := checkDesubTree_branchS_of rfl d3314_l0_ok
private def d3303_l2 : List DesubTree := d3314 :: d3303_l3
private theorem d3303_l2_ok : checkDesubChildren certSigmaS1Tbl h3302_st A0 0 F 2 d3303_l2 = true := checkDesubChildren_cons_of d3314_ok d3303_l3_ok
private def d3321_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3321_tl_ok : checkDesubChildren certSigmaS1Tbl h3302_st (A0.setP 0 1) 1 T 4 d3321_tl = true := rfl
private def d3322 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3322_ok : checkDesubTree certSigmaS1Tbl h3302_st ((A0.setP 0 1).setS 1 3) d3322 = true := rfl
private def d3321_l3 : List DesubTree := d3322 :: d3321_tl
private theorem d3321_l3_ok : checkDesubChildren certSigmaS1Tbl h3302_st (A0.setP 0 1) 1 T 3 d3321_l3 = true := checkDesubChildren_cons_of d3322_ok d3321_tl_ok
private def d3323 : DesubTree := (DG 0 0)
private theorem d3323_ok : checkDesubTree certSigmaS1Tbl h3302_st ((A0.setP 0 1).setS 1 2) d3323 = true := rfl
private def d3321_l2 : List DesubTree := d3323 :: d3321_l3
private theorem d3321_l2_ok : checkDesubChildren certSigmaS1Tbl h3302_st (A0.setP 0 1) 1 T 2 d3321_l2 = true := checkDesubChildren_cons_of d3323_ok d3321_l3_ok
private def d3324 : DesubTree := (DG 0 0)
private theorem d3324_ok : checkDesubTree certSigmaS1Tbl h3302_st ((A0.setP 0 1).setS 1 1) d3324 = true := rfl
private def d3321_l1 : List DesubTree := d3324 :: d3321_l2
private theorem d3321_l1_ok : checkDesubChildren certSigmaS1Tbl h3302_st (A0.setP 0 1) 1 T 1 d3321_l1 = true := checkDesubChildren_cons_of d3324_ok d3321_l2_ok
private def d3325 : DesubTree := (DG 0 0)
private theorem d3325_ok : checkDesubTree certSigmaS1Tbl h3302_st ((A0.setP 0 1).setS 1 0) d3325 = true := rfl
private def d3321_l0 : List DesubTree := d3325 :: d3321_l1
private theorem d3321_l0_ok : checkDesubChildren certSigmaS1Tbl h3302_st (A0.setP 0 1) 1 T 0 d3321_l0 = true := checkDesubChildren_cons_of d3325_ok d3321_l1_ok
private def d3321 : DesubTree := BS 1 d3321_l0
private theorem d3321_ok : checkDesubTree certSigmaS1Tbl h3302_st (A0.setP 0 1) d3321 = true := checkDesubTree_branchS_of rfl d3321_l0_ok
private def d3303_l1 : List DesubTree := d3321 :: d3303_l2
private theorem d3303_l1_ok : checkDesubChildren certSigmaS1Tbl h3302_st A0 0 F 1 d3303_l1 = true := checkDesubChildren_cons_of d3321_ok d3303_l2_ok
private def d3326 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3326_ok : checkDesubTree certSigmaS1Tbl h3302_st (A0.setP 0 0) d3326 = true := rfl
private def d3303_l0 : List DesubTree := d3326 :: d3303_l1
private theorem d3303_l0_ok : checkDesubChildren certSigmaS1Tbl h3302_st A0 0 F 0 d3303_l0 = true := checkDesubChildren_cons_of d3326_ok d3303_l1_ok
private def d3303 : DesubTree := BP 0 d3303_l0
private theorem d3303_ok : checkDesubTree certSigmaS1Tbl h3302_st A0 d3303 = true := checkDesubTree_branchP_of rfl d3303_l0_ok
private def h3302 : HereWit := HD d3303
private theorem h3302_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,F,T,T,F,F,T,T] h3302 = true := checkHereWit_deadDesub_of (st' := h3302_st) rfl d3303_ok
private def h3328_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,T,T,F,F,T,T,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F,T,T,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,T,T,F,F,T,T,F]] [] [])] 7)
private def d3329_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d3329_tl_ok : checkDesubChildren certSigmaS1Tbl h3328_st A0 0 F 8 d3329_tl = true := rfl
private def d3330 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3330_ok : checkDesubTree certSigmaS1Tbl h3328_st (A0.setP 0 7) d3330 = true := rfl
private def d3329_l7 : List DesubTree := d3330 :: d3329_tl
private theorem d3329_l7_ok : checkDesubChildren certSigmaS1Tbl h3328_st A0 0 F 7 d3329_l7 = true := checkDesubChildren_cons_of d3330_ok d3329_tl_ok
private def d3331 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3331_ok : checkDesubTree certSigmaS1Tbl h3328_st (A0.setP 0 6) d3331 = true := rfl
private def d3329_l6 : List DesubTree := d3331 :: d3329_l7
private theorem d3329_l6_ok : checkDesubChildren certSigmaS1Tbl h3328_st A0 0 F 6 d3329_l6 = true := checkDesubChildren_cons_of d3331_ok d3329_l7_ok
private def d3332 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3332_ok : checkDesubTree certSigmaS1Tbl h3328_st (A0.setP 0 5) d3332 = true := rfl
private def d3329_l5 : List DesubTree := d3332 :: d3329_l6
private theorem d3329_l5_ok : checkDesubChildren certSigmaS1Tbl h3328_st A0 0 F 5 d3329_l5 = true := checkDesubChildren_cons_of d3332_ok d3329_l6_ok
private def d3333 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d3333_ok : checkDesubTree certSigmaS1Tbl h3328_st (A0.setP 0 4) d3333 = true := rfl
private def d3329_l4 : List DesubTree := d3333 :: d3329_l5
private theorem d3329_l4_ok : checkDesubChildren certSigmaS1Tbl h3328_st A0 0 F 4 d3329_l4 = true := checkDesubChildren_cons_of d3333_ok d3329_l5_ok
private def d3334_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3334_tl_ok : checkDesubChildren certSigmaS1Tbl h3328_st (A0.setP 0 3) 1 T 5 d3334_tl = true := rfl
private def d3335 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3335_ok : checkDesubTree certSigmaS1Tbl h3328_st ((A0.setP 0 3).setS 1 4) d3335 = true := rfl
private def d3334_l4 : List DesubTree := d3335 :: d3334_tl
private theorem d3334_l4_ok : checkDesubChildren certSigmaS1Tbl h3328_st (A0.setP 0 3) 1 T 4 d3334_l4 = true := checkDesubChildren_cons_of d3335_ok d3334_tl_ok
private def d3336 : DesubTree := (DG 0 0)
private theorem d3336_ok : checkDesubTree certSigmaS1Tbl h3328_st ((A0.setP 0 3).setS 1 3) d3336 = true := rfl
private def d3334_l3 : List DesubTree := d3336 :: d3334_l4
private theorem d3334_l3_ok : checkDesubChildren certSigmaS1Tbl h3328_st (A0.setP 0 3) 1 T 3 d3334_l3 = true := checkDesubChildren_cons_of d3336_ok d3334_l4_ok
private def d3337 : DesubTree := (DG 0 0)
private theorem d3337_ok : checkDesubTree certSigmaS1Tbl h3328_st ((A0.setP 0 3).setS 1 2) d3337 = true := rfl
private def d3334_l2 : List DesubTree := d3337 :: d3334_l3
private theorem d3334_l2_ok : checkDesubChildren certSigmaS1Tbl h3328_st (A0.setP 0 3) 1 T 2 d3334_l2 = true := checkDesubChildren_cons_of d3337_ok d3334_l3_ok
private def d3338 : DesubTree := (DG 0 0)
private theorem d3338_ok : checkDesubTree certSigmaS1Tbl h3328_st ((A0.setP 0 3).setS 1 1) d3338 = true := rfl
private def d3334_l1 : List DesubTree := d3338 :: d3334_l2
private theorem d3334_l1_ok : checkDesubChildren certSigmaS1Tbl h3328_st (A0.setP 0 3) 1 T 1 d3334_l1 = true := checkDesubChildren_cons_of d3338_ok d3334_l2_ok
private def d3339 : DesubTree := (DG 0 0)
private theorem d3339_ok : checkDesubTree certSigmaS1Tbl h3328_st ((A0.setP 0 3).setS 1 0) d3339 = true := rfl
private def d3334_l0 : List DesubTree := d3339 :: d3334_l1
private theorem d3334_l0_ok : checkDesubChildren certSigmaS1Tbl h3328_st (A0.setP 0 3) 1 T 0 d3334_l0 = true := checkDesubChildren_cons_of d3339_ok d3334_l1_ok
private def d3334 : DesubTree := BS 1 d3334_l0
private theorem d3334_ok : checkDesubTree certSigmaS1Tbl h3328_st (A0.setP 0 3) d3334 = true := checkDesubTree_branchS_of rfl d3334_l0_ok
private def d3329_l3 : List DesubTree := d3334 :: d3329_l4
private theorem d3329_l3_ok : checkDesubChildren certSigmaS1Tbl h3328_st A0 0 F 3 d3329_l3 = true := checkDesubChildren_cons_of d3334_ok d3329_l4_ok
private def d3340_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d3340_tl_ok : checkDesubChildren certSigmaS1Tbl h3328_st (A0.setP 0 2) 1 T 6 d3340_tl = true := rfl
private def d3341 : DesubTree := (DG 0 0)
private theorem d3341_ok : checkDesubTree certSigmaS1Tbl h3328_st ((A0.setP 0 2).setS 1 5) d3341 = true := rfl
private def d3340_l5 : List DesubTree := d3341 :: d3340_tl
private theorem d3340_l5_ok : checkDesubChildren certSigmaS1Tbl h3328_st (A0.setP 0 2) 1 T 5 d3340_l5 = true := checkDesubChildren_cons_of d3341_ok d3340_tl_ok
private def d3342 : DesubTree := (DG 0 0)
private theorem d3342_ok : checkDesubTree certSigmaS1Tbl h3328_st ((A0.setP 0 2).setS 1 4) d3342 = true := rfl
private def d3340_l4 : List DesubTree := d3342 :: d3340_l5
private theorem d3340_l4_ok : checkDesubChildren certSigmaS1Tbl h3328_st (A0.setP 0 2) 1 T 4 d3340_l4 = true := checkDesubChildren_cons_of d3342_ok d3340_l5_ok
private def d3343 : DesubTree := (DG 0 0)
private theorem d3343_ok : checkDesubTree certSigmaS1Tbl h3328_st ((A0.setP 0 2).setS 1 3) d3343 = true := rfl
private def d3340_l3 : List DesubTree := d3343 :: d3340_l4
private theorem d3340_l3_ok : checkDesubChildren certSigmaS1Tbl h3328_st (A0.setP 0 2) 1 T 3 d3340_l3 = true := checkDesubChildren_cons_of d3343_ok d3340_l4_ok
private def d3344 : DesubTree := (DG 0 0)
private theorem d3344_ok : checkDesubTree certSigmaS1Tbl h3328_st ((A0.setP 0 2).setS 1 2) d3344 = true := rfl
private def d3340_l2 : List DesubTree := d3344 :: d3340_l3
private theorem d3340_l2_ok : checkDesubChildren certSigmaS1Tbl h3328_st (A0.setP 0 2) 1 T 2 d3340_l2 = true := checkDesubChildren_cons_of d3344_ok d3340_l3_ok
private def d3345 : DesubTree := (DG 0 0)
private theorem d3345_ok : checkDesubTree certSigmaS1Tbl h3328_st ((A0.setP 0 2).setS 1 1) d3345 = true := rfl
private def d3340_l1 : List DesubTree := d3345 :: d3340_l2
private theorem d3340_l1_ok : checkDesubChildren certSigmaS1Tbl h3328_st (A0.setP 0 2) 1 T 1 d3340_l1 = true := checkDesubChildren_cons_of d3345_ok d3340_l2_ok
private def d3346 : DesubTree := (DG 0 0)
private theorem d3346_ok : checkDesubTree certSigmaS1Tbl h3328_st ((A0.setP 0 2).setS 1 0) d3346 = true := rfl
private def d3340_l0 : List DesubTree := d3346 :: d3340_l1
private theorem d3340_l0_ok : checkDesubChildren certSigmaS1Tbl h3328_st (A0.setP 0 2) 1 T 0 d3340_l0 = true := checkDesubChildren_cons_of d3346_ok d3340_l1_ok
private def d3340 : DesubTree := BS 1 d3340_l0
private theorem d3340_ok : checkDesubTree certSigmaS1Tbl h3328_st (A0.setP 0 2) d3340 = true := checkDesubTree_branchS_of rfl d3340_l0_ok
private def d3329_l2 : List DesubTree := d3340 :: d3329_l3
private theorem d3329_l2_ok : checkDesubChildren certSigmaS1Tbl h3328_st A0 0 F 2 d3329_l2 = true := checkDesubChildren_cons_of d3340_ok d3329_l3_ok
private def d3347_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3347_tl_ok : checkDesubChildren certSigmaS1Tbl h3328_st (A0.setP 0 1) 1 T 4 d3347_tl = true := rfl
private def d3348 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3348_ok : checkDesubTree certSigmaS1Tbl h3328_st ((A0.setP 0 1).setS 1 3) d3348 = true := rfl
private def d3347_l3 : List DesubTree := d3348 :: d3347_tl
private theorem d3347_l3_ok : checkDesubChildren certSigmaS1Tbl h3328_st (A0.setP 0 1) 1 T 3 d3347_l3 = true := checkDesubChildren_cons_of d3348_ok d3347_tl_ok
private def d3349 : DesubTree := (DG 0 0)
private theorem d3349_ok : checkDesubTree certSigmaS1Tbl h3328_st ((A0.setP 0 1).setS 1 2) d3349 = true := rfl
private def d3347_l2 : List DesubTree := d3349 :: d3347_l3
private theorem d3347_l2_ok : checkDesubChildren certSigmaS1Tbl h3328_st (A0.setP 0 1) 1 T 2 d3347_l2 = true := checkDesubChildren_cons_of d3349_ok d3347_l3_ok
private def d3350 : DesubTree := (DG 0 0)
private theorem d3350_ok : checkDesubTree certSigmaS1Tbl h3328_st ((A0.setP 0 1).setS 1 1) d3350 = true := rfl
private def d3347_l1 : List DesubTree := d3350 :: d3347_l2
private theorem d3347_l1_ok : checkDesubChildren certSigmaS1Tbl h3328_st (A0.setP 0 1) 1 T 1 d3347_l1 = true := checkDesubChildren_cons_of d3350_ok d3347_l2_ok
private def d3351 : DesubTree := (DG 0 0)
private theorem d3351_ok : checkDesubTree certSigmaS1Tbl h3328_st ((A0.setP 0 1).setS 1 0) d3351 = true := rfl
private def d3347_l0 : List DesubTree := d3351 :: d3347_l1
private theorem d3347_l0_ok : checkDesubChildren certSigmaS1Tbl h3328_st (A0.setP 0 1) 1 T 0 d3347_l0 = true := checkDesubChildren_cons_of d3351_ok d3347_l1_ok
private def d3347 : DesubTree := BS 1 d3347_l0
private theorem d3347_ok : checkDesubTree certSigmaS1Tbl h3328_st (A0.setP 0 1) d3347 = true := checkDesubTree_branchS_of rfl d3347_l0_ok
private def d3329_l1 : List DesubTree := d3347 :: d3329_l2
private theorem d3329_l1_ok : checkDesubChildren certSigmaS1Tbl h3328_st A0 0 F 1 d3329_l1 = true := checkDesubChildren_cons_of d3347_ok d3329_l2_ok
private def d3352 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3352_ok : checkDesubTree certSigmaS1Tbl h3328_st (A0.setP 0 0) d3352 = true := rfl
private def d3329_l0 : List DesubTree := d3352 :: d3329_l1
private theorem d3329_l0_ok : checkDesubChildren certSigmaS1Tbl h3328_st A0 0 F 0 d3329_l0 = true := checkDesubChildren_cons_of d3352_ok d3329_l1_ok
private def d3329 : DesubTree := BP 0 d3329_l0
private theorem d3329_ok : checkDesubTree certSigmaS1Tbl h3328_st A0 d3329 = true := checkDesubTree_branchP_of rfl d3329_l0_ok
private def h3328 : HereWit := HD d3329
private theorem h3328_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,F,T,T,F,F,T,T,F] h3328 = true := checkHereWit_deadDesub_of (st' := h3328_st) rfl d3329_ok
private def h3354_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,T,T,F,F,T,T,F,F]] [] [])] 7)
private def d3355_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d3355_tl_ok : checkDesubChildren certSigmaS1Tbl h3354_st A0 0 F 8 d3355_tl = true := rfl
private def d3356 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3356_ok : checkDesubTree certSigmaS1Tbl h3354_st (A0.setP 0 7) d3356 = true := rfl
private def d3355_l7 : List DesubTree := d3356 :: d3355_tl
private theorem d3355_l7_ok : checkDesubChildren certSigmaS1Tbl h3354_st A0 0 F 7 d3355_l7 = true := checkDesubChildren_cons_of d3356_ok d3355_tl_ok
private def d3357 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3357_ok : checkDesubTree certSigmaS1Tbl h3354_st (A0.setP 0 6) d3357 = true := rfl
private def d3355_l6 : List DesubTree := d3357 :: d3355_l7
private theorem d3355_l6_ok : checkDesubChildren certSigmaS1Tbl h3354_st A0 0 F 6 d3355_l6 = true := checkDesubChildren_cons_of d3357_ok d3355_l7_ok
private def d3358 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3358_ok : checkDesubTree certSigmaS1Tbl h3354_st (A0.setP 0 5) d3358 = true := rfl
private def d3355_l5 : List DesubTree := d3358 :: d3355_l6
private theorem d3355_l5_ok : checkDesubChildren certSigmaS1Tbl h3354_st A0 0 F 5 d3355_l5 = true := checkDesubChildren_cons_of d3358_ok d3355_l6_ok
private def d3359 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d3359_ok : checkDesubTree certSigmaS1Tbl h3354_st (A0.setP 0 4) d3359 = true := rfl
private def d3355_l4 : List DesubTree := d3359 :: d3355_l5
private theorem d3355_l4_ok : checkDesubChildren certSigmaS1Tbl h3354_st A0 0 F 4 d3355_l4 = true := checkDesubChildren_cons_of d3359_ok d3355_l5_ok
private def d3360_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3360_tl_ok : checkDesubChildren certSigmaS1Tbl h3354_st (A0.setP 0 3) 1 T 5 d3360_tl = true := rfl
private def d3361 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3361_ok : checkDesubTree certSigmaS1Tbl h3354_st ((A0.setP 0 3).setS 1 4) d3361 = true := rfl
private def d3360_l4 : List DesubTree := d3361 :: d3360_tl
private theorem d3360_l4_ok : checkDesubChildren certSigmaS1Tbl h3354_st (A0.setP 0 3) 1 T 4 d3360_l4 = true := checkDesubChildren_cons_of d3361_ok d3360_tl_ok
private def d3362 : DesubTree := (DG 0 0)
private theorem d3362_ok : checkDesubTree certSigmaS1Tbl h3354_st ((A0.setP 0 3).setS 1 3) d3362 = true := rfl
private def d3360_l3 : List DesubTree := d3362 :: d3360_l4
private theorem d3360_l3_ok : checkDesubChildren certSigmaS1Tbl h3354_st (A0.setP 0 3) 1 T 3 d3360_l3 = true := checkDesubChildren_cons_of d3362_ok d3360_l4_ok
private def d3363 : DesubTree := (DG 0 0)
private theorem d3363_ok : checkDesubTree certSigmaS1Tbl h3354_st ((A0.setP 0 3).setS 1 2) d3363 = true := rfl
private def d3360_l2 : List DesubTree := d3363 :: d3360_l3
private theorem d3360_l2_ok : checkDesubChildren certSigmaS1Tbl h3354_st (A0.setP 0 3) 1 T 2 d3360_l2 = true := checkDesubChildren_cons_of d3363_ok d3360_l3_ok
private def d3364 : DesubTree := (DG 0 0)
private theorem d3364_ok : checkDesubTree certSigmaS1Tbl h3354_st ((A0.setP 0 3).setS 1 1) d3364 = true := rfl
private def d3360_l1 : List DesubTree := d3364 :: d3360_l2
private theorem d3360_l1_ok : checkDesubChildren certSigmaS1Tbl h3354_st (A0.setP 0 3) 1 T 1 d3360_l1 = true := checkDesubChildren_cons_of d3364_ok d3360_l2_ok
private def d3365 : DesubTree := (DG 0 0)
private theorem d3365_ok : checkDesubTree certSigmaS1Tbl h3354_st ((A0.setP 0 3).setS 1 0) d3365 = true := rfl
private def d3360_l0 : List DesubTree := d3365 :: d3360_l1
private theorem d3360_l0_ok : checkDesubChildren certSigmaS1Tbl h3354_st (A0.setP 0 3) 1 T 0 d3360_l0 = true := checkDesubChildren_cons_of d3365_ok d3360_l1_ok
private def d3360 : DesubTree := BS 1 d3360_l0
private theorem d3360_ok : checkDesubTree certSigmaS1Tbl h3354_st (A0.setP 0 3) d3360 = true := checkDesubTree_branchS_of rfl d3360_l0_ok
private def d3355_l3 : List DesubTree := d3360 :: d3355_l4
private theorem d3355_l3_ok : checkDesubChildren certSigmaS1Tbl h3354_st A0 0 F 3 d3355_l3 = true := checkDesubChildren_cons_of d3360_ok d3355_l4_ok
private def d3366_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d3366_tl_ok : checkDesubChildren certSigmaS1Tbl h3354_st (A0.setP 0 2) 1 T 6 d3366_tl = true := rfl
private def d3367 : DesubTree := (DG 0 0)
private theorem d3367_ok : checkDesubTree certSigmaS1Tbl h3354_st ((A0.setP 0 2).setS 1 5) d3367 = true := rfl
private def d3366_l5 : List DesubTree := d3367 :: d3366_tl
private theorem d3366_l5_ok : checkDesubChildren certSigmaS1Tbl h3354_st (A0.setP 0 2) 1 T 5 d3366_l5 = true := checkDesubChildren_cons_of d3367_ok d3366_tl_ok
private def d3368 : DesubTree := (DG 0 0)
private theorem d3368_ok : checkDesubTree certSigmaS1Tbl h3354_st ((A0.setP 0 2).setS 1 4) d3368 = true := rfl
private def d3366_l4 : List DesubTree := d3368 :: d3366_l5
private theorem d3366_l4_ok : checkDesubChildren certSigmaS1Tbl h3354_st (A0.setP 0 2) 1 T 4 d3366_l4 = true := checkDesubChildren_cons_of d3368_ok d3366_l5_ok
private def d3369 : DesubTree := (DG 0 0)
private theorem d3369_ok : checkDesubTree certSigmaS1Tbl h3354_st ((A0.setP 0 2).setS 1 3) d3369 = true := rfl
private def d3366_l3 : List DesubTree := d3369 :: d3366_l4
private theorem d3366_l3_ok : checkDesubChildren certSigmaS1Tbl h3354_st (A0.setP 0 2) 1 T 3 d3366_l3 = true := checkDesubChildren_cons_of d3369_ok d3366_l4_ok
private def d3370 : DesubTree := (DG 0 0)
private theorem d3370_ok : checkDesubTree certSigmaS1Tbl h3354_st ((A0.setP 0 2).setS 1 2) d3370 = true := rfl
private def d3366_l2 : List DesubTree := d3370 :: d3366_l3
private theorem d3366_l2_ok : checkDesubChildren certSigmaS1Tbl h3354_st (A0.setP 0 2) 1 T 2 d3366_l2 = true := checkDesubChildren_cons_of d3370_ok d3366_l3_ok
private def d3371 : DesubTree := (DG 0 0)
private theorem d3371_ok : checkDesubTree certSigmaS1Tbl h3354_st ((A0.setP 0 2).setS 1 1) d3371 = true := rfl
private def d3366_l1 : List DesubTree := d3371 :: d3366_l2
private theorem d3366_l1_ok : checkDesubChildren certSigmaS1Tbl h3354_st (A0.setP 0 2) 1 T 1 d3366_l1 = true := checkDesubChildren_cons_of d3371_ok d3366_l2_ok
private def d3372 : DesubTree := (DG 0 0)
private theorem d3372_ok : checkDesubTree certSigmaS1Tbl h3354_st ((A0.setP 0 2).setS 1 0) d3372 = true := rfl
private def d3366_l0 : List DesubTree := d3372 :: d3366_l1
private theorem d3366_l0_ok : checkDesubChildren certSigmaS1Tbl h3354_st (A0.setP 0 2) 1 T 0 d3366_l0 = true := checkDesubChildren_cons_of d3372_ok d3366_l1_ok
private def d3366 : DesubTree := BS 1 d3366_l0
private theorem d3366_ok : checkDesubTree certSigmaS1Tbl h3354_st (A0.setP 0 2) d3366 = true := checkDesubTree_branchS_of rfl d3366_l0_ok
private def d3355_l2 : List DesubTree := d3366 :: d3355_l3
private theorem d3355_l2_ok : checkDesubChildren certSigmaS1Tbl h3354_st A0 0 F 2 d3355_l2 = true := checkDesubChildren_cons_of d3366_ok d3355_l3_ok
private def d3373_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3373_tl_ok : checkDesubChildren certSigmaS1Tbl h3354_st (A0.setP 0 1) 1 T 4 d3373_tl = true := rfl
private def d3374 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3374_ok : checkDesubTree certSigmaS1Tbl h3354_st ((A0.setP 0 1).setS 1 3) d3374 = true := rfl
private def d3373_l3 : List DesubTree := d3374 :: d3373_tl
private theorem d3373_l3_ok : checkDesubChildren certSigmaS1Tbl h3354_st (A0.setP 0 1) 1 T 3 d3373_l3 = true := checkDesubChildren_cons_of d3374_ok d3373_tl_ok
private def d3375 : DesubTree := (DG 0 0)
private theorem d3375_ok : checkDesubTree certSigmaS1Tbl h3354_st ((A0.setP 0 1).setS 1 2) d3375 = true := rfl
private def d3373_l2 : List DesubTree := d3375 :: d3373_l3
private theorem d3373_l2_ok : checkDesubChildren certSigmaS1Tbl h3354_st (A0.setP 0 1) 1 T 2 d3373_l2 = true := checkDesubChildren_cons_of d3375_ok d3373_l3_ok
private def d3376 : DesubTree := (DG 0 0)
private theorem d3376_ok : checkDesubTree certSigmaS1Tbl h3354_st ((A0.setP 0 1).setS 1 1) d3376 = true := rfl
private def d3373_l1 : List DesubTree := d3376 :: d3373_l2
private theorem d3373_l1_ok : checkDesubChildren certSigmaS1Tbl h3354_st (A0.setP 0 1) 1 T 1 d3373_l1 = true := checkDesubChildren_cons_of d3376_ok d3373_l2_ok
private def d3377 : DesubTree := (DG 0 0)
private theorem d3377_ok : checkDesubTree certSigmaS1Tbl h3354_st ((A0.setP 0 1).setS 1 0) d3377 = true := rfl
private def d3373_l0 : List DesubTree := d3377 :: d3373_l1
private theorem d3373_l0_ok : checkDesubChildren certSigmaS1Tbl h3354_st (A0.setP 0 1) 1 T 0 d3373_l0 = true := checkDesubChildren_cons_of d3377_ok d3373_l1_ok
private def d3373 : DesubTree := BS 1 d3373_l0
private theorem d3373_ok : checkDesubTree certSigmaS1Tbl h3354_st (A0.setP 0 1) d3373 = true := checkDesubTree_branchS_of rfl d3373_l0_ok
private def d3355_l1 : List DesubTree := d3373 :: d3355_l2
private theorem d3355_l1_ok : checkDesubChildren certSigmaS1Tbl h3354_st A0 0 F 1 d3355_l1 = true := checkDesubChildren_cons_of d3373_ok d3355_l2_ok
private def d3378 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3378_ok : checkDesubTree certSigmaS1Tbl h3354_st (A0.setP 0 0) d3378 = true := rfl
private def d3355_l0 : List DesubTree := d3378 :: d3355_l1
private theorem d3355_l0_ok : checkDesubChildren certSigmaS1Tbl h3354_st A0 0 F 0 d3355_l0 = true := checkDesubChildren_cons_of d3378_ok d3355_l1_ok
private def d3355 : DesubTree := BP 0 d3355_l0
private theorem d3355_ok : checkDesubTree certSigmaS1Tbl h3354_st A0 d3355 = true := checkDesubTree_branchP_of rfl d3355_l0_ok
private def h3354 : HereWit := HD d3355
private theorem h3354_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,F,T,T,F,F,T,T,F,F] h3354 = true := checkHereWit_deadDesub_of (st' := h3354_st) rfl d3355_ok
private def t3379 : ShortTree := PF
private theorem t3379_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,T,T,F,F,T,T,F,F,F] t3379 = true := rfl
private def h3381_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,T,T,F,F,T,T,F,F,T]] [] [])] 7)
private def d3382_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d3382_tl_ok : checkDesubChildren certSigmaS1Tbl h3381_st A0 0 F 8 d3382_tl = true := rfl
private def d3383 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3383_ok : checkDesubTree certSigmaS1Tbl h3381_st (A0.setP 0 7) d3383 = true := rfl
private def d3382_l7 : List DesubTree := d3383 :: d3382_tl
private theorem d3382_l7_ok : checkDesubChildren certSigmaS1Tbl h3381_st A0 0 F 7 d3382_l7 = true := checkDesubChildren_cons_of d3383_ok d3382_tl_ok
private def d3384 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3384_ok : checkDesubTree certSigmaS1Tbl h3381_st (A0.setP 0 6) d3384 = true := rfl
private def d3382_l6 : List DesubTree := d3384 :: d3382_l7
private theorem d3382_l6_ok : checkDesubChildren certSigmaS1Tbl h3381_st A0 0 F 6 d3382_l6 = true := checkDesubChildren_cons_of d3384_ok d3382_l7_ok
private def d3385 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3385_ok : checkDesubTree certSigmaS1Tbl h3381_st (A0.setP 0 5) d3385 = true := rfl
private def d3382_l5 : List DesubTree := d3385 :: d3382_l6
private theorem d3382_l5_ok : checkDesubChildren certSigmaS1Tbl h3381_st A0 0 F 5 d3382_l5 = true := checkDesubChildren_cons_of d3385_ok d3382_l6_ok
private def d3386 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d3386_ok : checkDesubTree certSigmaS1Tbl h3381_st (A0.setP 0 4) d3386 = true := rfl
private def d3382_l4 : List DesubTree := d3386 :: d3382_l5
private theorem d3382_l4_ok : checkDesubChildren certSigmaS1Tbl h3381_st A0 0 F 4 d3382_l4 = true := checkDesubChildren_cons_of d3386_ok d3382_l5_ok
private def d3387_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3387_tl_ok : checkDesubChildren certSigmaS1Tbl h3381_st (A0.setP 0 3) 1 T 5 d3387_tl = true := rfl
private def d3388 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3388_ok : checkDesubTree certSigmaS1Tbl h3381_st ((A0.setP 0 3).setS 1 4) d3388 = true := rfl
private def d3387_l4 : List DesubTree := d3388 :: d3387_tl
private theorem d3387_l4_ok : checkDesubChildren certSigmaS1Tbl h3381_st (A0.setP 0 3) 1 T 4 d3387_l4 = true := checkDesubChildren_cons_of d3388_ok d3387_tl_ok
private def d3389 : DesubTree := (DG 0 0)
private theorem d3389_ok : checkDesubTree certSigmaS1Tbl h3381_st ((A0.setP 0 3).setS 1 3) d3389 = true := rfl
private def d3387_l3 : List DesubTree := d3389 :: d3387_l4
private theorem d3387_l3_ok : checkDesubChildren certSigmaS1Tbl h3381_st (A0.setP 0 3) 1 T 3 d3387_l3 = true := checkDesubChildren_cons_of d3389_ok d3387_l4_ok
private def d3390 : DesubTree := (DG 0 0)
private theorem d3390_ok : checkDesubTree certSigmaS1Tbl h3381_st ((A0.setP 0 3).setS 1 2) d3390 = true := rfl
private def d3387_l2 : List DesubTree := d3390 :: d3387_l3
private theorem d3387_l2_ok : checkDesubChildren certSigmaS1Tbl h3381_st (A0.setP 0 3) 1 T 2 d3387_l2 = true := checkDesubChildren_cons_of d3390_ok d3387_l3_ok
private def d3391 : DesubTree := (DG 0 0)
private theorem d3391_ok : checkDesubTree certSigmaS1Tbl h3381_st ((A0.setP 0 3).setS 1 1) d3391 = true := rfl
private def d3387_l1 : List DesubTree := d3391 :: d3387_l2
private theorem d3387_l1_ok : checkDesubChildren certSigmaS1Tbl h3381_st (A0.setP 0 3) 1 T 1 d3387_l1 = true := checkDesubChildren_cons_of d3391_ok d3387_l2_ok
private def d3392 : DesubTree := (DG 0 0)
private theorem d3392_ok : checkDesubTree certSigmaS1Tbl h3381_st ((A0.setP 0 3).setS 1 0) d3392 = true := rfl
private def d3387_l0 : List DesubTree := d3392 :: d3387_l1
private theorem d3387_l0_ok : checkDesubChildren certSigmaS1Tbl h3381_st (A0.setP 0 3) 1 T 0 d3387_l0 = true := checkDesubChildren_cons_of d3392_ok d3387_l1_ok
private def d3387 : DesubTree := BS 1 d3387_l0
private theorem d3387_ok : checkDesubTree certSigmaS1Tbl h3381_st (A0.setP 0 3) d3387 = true := checkDesubTree_branchS_of rfl d3387_l0_ok
private def d3382_l3 : List DesubTree := d3387 :: d3382_l4
private theorem d3382_l3_ok : checkDesubChildren certSigmaS1Tbl h3381_st A0 0 F 3 d3382_l3 = true := checkDesubChildren_cons_of d3387_ok d3382_l4_ok
private def d3393_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d3393_tl_ok : checkDesubChildren certSigmaS1Tbl h3381_st (A0.setP 0 2) 1 T 6 d3393_tl = true := rfl
private def d3394 : DesubTree := (DG 0 0)
private theorem d3394_ok : checkDesubTree certSigmaS1Tbl h3381_st ((A0.setP 0 2).setS 1 5) d3394 = true := rfl
private def d3393_l5 : List DesubTree := d3394 :: d3393_tl
private theorem d3393_l5_ok : checkDesubChildren certSigmaS1Tbl h3381_st (A0.setP 0 2) 1 T 5 d3393_l5 = true := checkDesubChildren_cons_of d3394_ok d3393_tl_ok
private def d3395 : DesubTree := (DG 0 0)
private theorem d3395_ok : checkDesubTree certSigmaS1Tbl h3381_st ((A0.setP 0 2).setS 1 4) d3395 = true := rfl
private def d3393_l4 : List DesubTree := d3395 :: d3393_l5
private theorem d3393_l4_ok : checkDesubChildren certSigmaS1Tbl h3381_st (A0.setP 0 2) 1 T 4 d3393_l4 = true := checkDesubChildren_cons_of d3395_ok d3393_l5_ok
private def d3396 : DesubTree := (DG 0 0)
private theorem d3396_ok : checkDesubTree certSigmaS1Tbl h3381_st ((A0.setP 0 2).setS 1 3) d3396 = true := rfl
private def d3393_l3 : List DesubTree := d3396 :: d3393_l4
private theorem d3393_l3_ok : checkDesubChildren certSigmaS1Tbl h3381_st (A0.setP 0 2) 1 T 3 d3393_l3 = true := checkDesubChildren_cons_of d3396_ok d3393_l4_ok
private def d3397 : DesubTree := (DG 0 0)
private theorem d3397_ok : checkDesubTree certSigmaS1Tbl h3381_st ((A0.setP 0 2).setS 1 2) d3397 = true := rfl
private def d3393_l2 : List DesubTree := d3397 :: d3393_l3
private theorem d3393_l2_ok : checkDesubChildren certSigmaS1Tbl h3381_st (A0.setP 0 2) 1 T 2 d3393_l2 = true := checkDesubChildren_cons_of d3397_ok d3393_l3_ok
private def d3398 : DesubTree := (DG 0 0)
private theorem d3398_ok : checkDesubTree certSigmaS1Tbl h3381_st ((A0.setP 0 2).setS 1 1) d3398 = true := rfl
private def d3393_l1 : List DesubTree := d3398 :: d3393_l2
private theorem d3393_l1_ok : checkDesubChildren certSigmaS1Tbl h3381_st (A0.setP 0 2) 1 T 1 d3393_l1 = true := checkDesubChildren_cons_of d3398_ok d3393_l2_ok
private def d3399 : DesubTree := (DG 0 0)
private theorem d3399_ok : checkDesubTree certSigmaS1Tbl h3381_st ((A0.setP 0 2).setS 1 0) d3399 = true := rfl
private def d3393_l0 : List DesubTree := d3399 :: d3393_l1
private theorem d3393_l0_ok : checkDesubChildren certSigmaS1Tbl h3381_st (A0.setP 0 2) 1 T 0 d3393_l0 = true := checkDesubChildren_cons_of d3399_ok d3393_l1_ok
private def d3393 : DesubTree := BS 1 d3393_l0
private theorem d3393_ok : checkDesubTree certSigmaS1Tbl h3381_st (A0.setP 0 2) d3393 = true := checkDesubTree_branchS_of rfl d3393_l0_ok
private def d3382_l2 : List DesubTree := d3393 :: d3382_l3
private theorem d3382_l2_ok : checkDesubChildren certSigmaS1Tbl h3381_st A0 0 F 2 d3382_l2 = true := checkDesubChildren_cons_of d3393_ok d3382_l3_ok
private def d3400_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3400_tl_ok : checkDesubChildren certSigmaS1Tbl h3381_st (A0.setP 0 1) 1 T 4 d3400_tl = true := rfl
private def d3401 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3401_ok : checkDesubTree certSigmaS1Tbl h3381_st ((A0.setP 0 1).setS 1 3) d3401 = true := rfl
private def d3400_l3 : List DesubTree := d3401 :: d3400_tl
private theorem d3400_l3_ok : checkDesubChildren certSigmaS1Tbl h3381_st (A0.setP 0 1) 1 T 3 d3400_l3 = true := checkDesubChildren_cons_of d3401_ok d3400_tl_ok
private def d3402 : DesubTree := (DG 0 0)
private theorem d3402_ok : checkDesubTree certSigmaS1Tbl h3381_st ((A0.setP 0 1).setS 1 2) d3402 = true := rfl
private def d3400_l2 : List DesubTree := d3402 :: d3400_l3
private theorem d3400_l2_ok : checkDesubChildren certSigmaS1Tbl h3381_st (A0.setP 0 1) 1 T 2 d3400_l2 = true := checkDesubChildren_cons_of d3402_ok d3400_l3_ok
private def d3403 : DesubTree := (DG 0 0)
private theorem d3403_ok : checkDesubTree certSigmaS1Tbl h3381_st ((A0.setP 0 1).setS 1 1) d3403 = true := rfl
private def d3400_l1 : List DesubTree := d3403 :: d3400_l2
private theorem d3400_l1_ok : checkDesubChildren certSigmaS1Tbl h3381_st (A0.setP 0 1) 1 T 1 d3400_l1 = true := checkDesubChildren_cons_of d3403_ok d3400_l2_ok
private def d3404 : DesubTree := (DG 0 0)
private theorem d3404_ok : checkDesubTree certSigmaS1Tbl h3381_st ((A0.setP 0 1).setS 1 0) d3404 = true := rfl
private def d3400_l0 : List DesubTree := d3404 :: d3400_l1
private theorem d3400_l0_ok : checkDesubChildren certSigmaS1Tbl h3381_st (A0.setP 0 1) 1 T 0 d3400_l0 = true := checkDesubChildren_cons_of d3404_ok d3400_l1_ok
private def d3400 : DesubTree := BS 1 d3400_l0
private theorem d3400_ok : checkDesubTree certSigmaS1Tbl h3381_st (A0.setP 0 1) d3400 = true := checkDesubTree_branchS_of rfl d3400_l0_ok
private def d3382_l1 : List DesubTree := d3400 :: d3382_l2
private theorem d3382_l1_ok : checkDesubChildren certSigmaS1Tbl h3381_st A0 0 F 1 d3382_l1 = true := checkDesubChildren_cons_of d3400_ok d3382_l2_ok
private def d3405 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3405_ok : checkDesubTree certSigmaS1Tbl h3381_st (A0.setP 0 0) d3405 = true := rfl
private def d3382_l0 : List DesubTree := d3405 :: d3382_l1
private theorem d3382_l0_ok : checkDesubChildren certSigmaS1Tbl h3381_st A0 0 F 0 d3382_l0 = true := checkDesubChildren_cons_of d3405_ok d3382_l1_ok
private def d3382 : DesubTree := BP 0 d3382_l0
private theorem d3382_ok : checkDesubTree certSigmaS1Tbl h3381_st A0 d3382 = true := checkDesubTree_branchP_of rfl d3382_l0_ok
private def h3381 : HereWit := HD d3382
private theorem h3381_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,F,T,T,F,F,T,T,F,F,T] h3381 = true := checkHereWit_deadDesub_of (st' := h3381_st) rfl d3382_ok
private def h3407_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,F,T,T,F,F,T,T,F,F,T,F]] [] [])] 7)
private def d3408_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d3408_tl_ok : checkDesubChildren certSigmaS1Tbl h3407_st A0 0 F 8 d3408_tl = true := rfl
private def d3409 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3409_ok : checkDesubTree certSigmaS1Tbl h3407_st (A0.setP 0 7) d3409 = true := rfl
private def d3408_l7 : List DesubTree := d3409 :: d3408_tl
private theorem d3408_l7_ok : checkDesubChildren certSigmaS1Tbl h3407_st A0 0 F 7 d3408_l7 = true := checkDesubChildren_cons_of d3409_ok d3408_tl_ok
private def d3410 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3410_ok : checkDesubTree certSigmaS1Tbl h3407_st (A0.setP 0 6) d3410 = true := rfl
private def d3408_l6 : List DesubTree := d3410 :: d3408_l7
private theorem d3408_l6_ok : checkDesubChildren certSigmaS1Tbl h3407_st A0 0 F 6 d3408_l6 = true := checkDesubChildren_cons_of d3410_ok d3408_l7_ok
private def d3411 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3411_ok : checkDesubTree certSigmaS1Tbl h3407_st (A0.setP 0 5) d3411 = true := rfl
private def d3408_l5 : List DesubTree := d3411 :: d3408_l6
private theorem d3408_l5_ok : checkDesubChildren certSigmaS1Tbl h3407_st A0 0 F 5 d3408_l5 = true := checkDesubChildren_cons_of d3411_ok d3408_l6_ok
private def d3412 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d3412_ok : checkDesubTree certSigmaS1Tbl h3407_st (A0.setP 0 4) d3412 = true := rfl
private def d3408_l4 : List DesubTree := d3412 :: d3408_l5
private theorem d3408_l4_ok : checkDesubChildren certSigmaS1Tbl h3407_st A0 0 F 4 d3408_l4 = true := checkDesubChildren_cons_of d3412_ok d3408_l5_ok
private def d3413_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3413_tl_ok : checkDesubChildren certSigmaS1Tbl h3407_st (A0.setP 0 3) 1 T 5 d3413_tl = true := rfl
private def d3414 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3414_ok : checkDesubTree certSigmaS1Tbl h3407_st ((A0.setP 0 3).setS 1 4) d3414 = true := rfl
private def d3413_l4 : List DesubTree := d3414 :: d3413_tl
private theorem d3413_l4_ok : checkDesubChildren certSigmaS1Tbl h3407_st (A0.setP 0 3) 1 T 4 d3413_l4 = true := checkDesubChildren_cons_of d3414_ok d3413_tl_ok
private def d3415 : DesubTree := (DG 0 0)
private theorem d3415_ok : checkDesubTree certSigmaS1Tbl h3407_st ((A0.setP 0 3).setS 1 3) d3415 = true := rfl
private def d3413_l3 : List DesubTree := d3415 :: d3413_l4
private theorem d3413_l3_ok : checkDesubChildren certSigmaS1Tbl h3407_st (A0.setP 0 3) 1 T 3 d3413_l3 = true := checkDesubChildren_cons_of d3415_ok d3413_l4_ok
private def d3416 : DesubTree := (DG 0 0)
private theorem d3416_ok : checkDesubTree certSigmaS1Tbl h3407_st ((A0.setP 0 3).setS 1 2) d3416 = true := rfl
private def d3413_l2 : List DesubTree := d3416 :: d3413_l3
private theorem d3413_l2_ok : checkDesubChildren certSigmaS1Tbl h3407_st (A0.setP 0 3) 1 T 2 d3413_l2 = true := checkDesubChildren_cons_of d3416_ok d3413_l3_ok
private def d3417 : DesubTree := (DG 0 0)
private theorem d3417_ok : checkDesubTree certSigmaS1Tbl h3407_st ((A0.setP 0 3).setS 1 1) d3417 = true := rfl
private def d3413_l1 : List DesubTree := d3417 :: d3413_l2
private theorem d3413_l1_ok : checkDesubChildren certSigmaS1Tbl h3407_st (A0.setP 0 3) 1 T 1 d3413_l1 = true := checkDesubChildren_cons_of d3417_ok d3413_l2_ok
private def d3418 : DesubTree := (DG 0 0)
private theorem d3418_ok : checkDesubTree certSigmaS1Tbl h3407_st ((A0.setP 0 3).setS 1 0) d3418 = true := rfl
private def d3413_l0 : List DesubTree := d3418 :: d3413_l1
private theorem d3413_l0_ok : checkDesubChildren certSigmaS1Tbl h3407_st (A0.setP 0 3) 1 T 0 d3413_l0 = true := checkDesubChildren_cons_of d3418_ok d3413_l1_ok
private def d3413 : DesubTree := BS 1 d3413_l0
private theorem d3413_ok : checkDesubTree certSigmaS1Tbl h3407_st (A0.setP 0 3) d3413 = true := checkDesubTree_branchS_of rfl d3413_l0_ok
private def d3408_l3 : List DesubTree := d3413 :: d3408_l4
private theorem d3408_l3_ok : checkDesubChildren certSigmaS1Tbl h3407_st A0 0 F 3 d3408_l3 = true := checkDesubChildren_cons_of d3413_ok d3408_l4_ok
private def d3419_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d3419_tl_ok : checkDesubChildren certSigmaS1Tbl h3407_st (A0.setP 0 2) 1 T 6 d3419_tl = true := rfl
private def d3420 : DesubTree := (DG 0 0)
private theorem d3420_ok : checkDesubTree certSigmaS1Tbl h3407_st ((A0.setP 0 2).setS 1 5) d3420 = true := rfl
private def d3419_l5 : List DesubTree := d3420 :: d3419_tl
private theorem d3419_l5_ok : checkDesubChildren certSigmaS1Tbl h3407_st (A0.setP 0 2) 1 T 5 d3419_l5 = true := checkDesubChildren_cons_of d3420_ok d3419_tl_ok
private def d3421 : DesubTree := (DG 0 0)
private theorem d3421_ok : checkDesubTree certSigmaS1Tbl h3407_st ((A0.setP 0 2).setS 1 4) d3421 = true := rfl
private def d3419_l4 : List DesubTree := d3421 :: d3419_l5
private theorem d3419_l4_ok : checkDesubChildren certSigmaS1Tbl h3407_st (A0.setP 0 2) 1 T 4 d3419_l4 = true := checkDesubChildren_cons_of d3421_ok d3419_l5_ok
private def d3422 : DesubTree := (DG 0 0)
private theorem d3422_ok : checkDesubTree certSigmaS1Tbl h3407_st ((A0.setP 0 2).setS 1 3) d3422 = true := rfl
private def d3419_l3 : List DesubTree := d3422 :: d3419_l4
private theorem d3419_l3_ok : checkDesubChildren certSigmaS1Tbl h3407_st (A0.setP 0 2) 1 T 3 d3419_l3 = true := checkDesubChildren_cons_of d3422_ok d3419_l4_ok
private def d3423 : DesubTree := (DG 0 0)
private theorem d3423_ok : checkDesubTree certSigmaS1Tbl h3407_st ((A0.setP 0 2).setS 1 2) d3423 = true := rfl
private def d3419_l2 : List DesubTree := d3423 :: d3419_l3
private theorem d3419_l2_ok : checkDesubChildren certSigmaS1Tbl h3407_st (A0.setP 0 2) 1 T 2 d3419_l2 = true := checkDesubChildren_cons_of d3423_ok d3419_l3_ok
private def d3424 : DesubTree := (DG 0 0)
private theorem d3424_ok : checkDesubTree certSigmaS1Tbl h3407_st ((A0.setP 0 2).setS 1 1) d3424 = true := rfl
private def d3419_l1 : List DesubTree := d3424 :: d3419_l2
private theorem d3419_l1_ok : checkDesubChildren certSigmaS1Tbl h3407_st (A0.setP 0 2) 1 T 1 d3419_l1 = true := checkDesubChildren_cons_of d3424_ok d3419_l2_ok
private def d3425 : DesubTree := (DG 0 0)
private theorem d3425_ok : checkDesubTree certSigmaS1Tbl h3407_st ((A0.setP 0 2).setS 1 0) d3425 = true := rfl
private def d3419_l0 : List DesubTree := d3425 :: d3419_l1
private theorem d3419_l0_ok : checkDesubChildren certSigmaS1Tbl h3407_st (A0.setP 0 2) 1 T 0 d3419_l0 = true := checkDesubChildren_cons_of d3425_ok d3419_l1_ok
private def d3419 : DesubTree := BS 1 d3419_l0
private theorem d3419_ok : checkDesubTree certSigmaS1Tbl h3407_st (A0.setP 0 2) d3419 = true := checkDesubTree_branchS_of rfl d3419_l0_ok
private def d3408_l2 : List DesubTree := d3419 :: d3408_l3
private theorem d3408_l2_ok : checkDesubChildren certSigmaS1Tbl h3407_st A0 0 F 2 d3408_l2 = true := checkDesubChildren_cons_of d3419_ok d3408_l3_ok
private def d3426_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3426_tl_ok : checkDesubChildren certSigmaS1Tbl h3407_st (A0.setP 0 1) 1 T 4 d3426_tl = true := rfl
private def d3427 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3427_ok : checkDesubTree certSigmaS1Tbl h3407_st ((A0.setP 0 1).setS 1 3) d3427 = true := rfl
private def d3426_l3 : List DesubTree := d3427 :: d3426_tl
private theorem d3426_l3_ok : checkDesubChildren certSigmaS1Tbl h3407_st (A0.setP 0 1) 1 T 3 d3426_l3 = true := checkDesubChildren_cons_of d3427_ok d3426_tl_ok
private def d3428 : DesubTree := (DG 0 0)
private theorem d3428_ok : checkDesubTree certSigmaS1Tbl h3407_st ((A0.setP 0 1).setS 1 2) d3428 = true := rfl
private def d3426_l2 : List DesubTree := d3428 :: d3426_l3
private theorem d3426_l2_ok : checkDesubChildren certSigmaS1Tbl h3407_st (A0.setP 0 1) 1 T 2 d3426_l2 = true := checkDesubChildren_cons_of d3428_ok d3426_l3_ok
private def d3429 : DesubTree := (DG 0 0)
private theorem d3429_ok : checkDesubTree certSigmaS1Tbl h3407_st ((A0.setP 0 1).setS 1 1) d3429 = true := rfl
private def d3426_l1 : List DesubTree := d3429 :: d3426_l2
private theorem d3426_l1_ok : checkDesubChildren certSigmaS1Tbl h3407_st (A0.setP 0 1) 1 T 1 d3426_l1 = true := checkDesubChildren_cons_of d3429_ok d3426_l2_ok
private def d3430 : DesubTree := (DG 0 0)
private theorem d3430_ok : checkDesubTree certSigmaS1Tbl h3407_st ((A0.setP 0 1).setS 1 0) d3430 = true := rfl
private def d3426_l0 : List DesubTree := d3430 :: d3426_l1
private theorem d3426_l0_ok : checkDesubChildren certSigmaS1Tbl h3407_st (A0.setP 0 1) 1 T 0 d3426_l0 = true := checkDesubChildren_cons_of d3430_ok d3426_l1_ok
private def d3426 : DesubTree := BS 1 d3426_l0
private theorem d3426_ok : checkDesubTree certSigmaS1Tbl h3407_st (A0.setP 0 1) d3426 = true := checkDesubTree_branchS_of rfl d3426_l0_ok
private def d3408_l1 : List DesubTree := d3426 :: d3408_l2
private theorem d3408_l1_ok : checkDesubChildren certSigmaS1Tbl h3407_st A0 0 F 1 d3408_l1 = true := checkDesubChildren_cons_of d3426_ok d3408_l2_ok
private def d3431 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3431_ok : checkDesubTree certSigmaS1Tbl h3407_st (A0.setP 0 0) d3431 = true := rfl
private def d3408_l0 : List DesubTree := d3431 :: d3408_l1
private theorem d3408_l0_ok : checkDesubChildren certSigmaS1Tbl h3407_st A0 0 F 0 d3408_l0 = true := checkDesubChildren_cons_of d3431_ok d3408_l1_ok
private def d3408 : DesubTree := BP 0 d3408_l0
private theorem d3408_ok : checkDesubTree certSigmaS1Tbl h3407_st A0 d3408 = true := checkDesubTree_branchP_of rfl d3408_l0_ok
private def h3407 : HereWit := HD d3408
private theorem h3407_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,F,T,T,F,F,T,T,F,F,T,F] h3407 = true := checkHereWit_deadDesub_of (st' := h3407_st) rfl d3408_ok
private def t3406 : ShortTree := SL h3407
private theorem t3406_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,T,T,F,F,T,T,F,F,T,F] t3406 = true := checkShortTree_leaf_of rfl h3407_ok
private def t3432 : ShortTree := PF
private theorem t3432_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,T,T,F,F,T,T,F,F,T,T] t3432 = true := rfl
private def t3380 : ShortTree := SN (some h3381) t3406 t3432
private theorem t3380_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,T,T,F,F,T,T,F,F,T] t3380 = true := checkShortTree_node_of h3381_ok t3406_ok t3432_ok
private def t3353 : ShortTree := SN (some h3354) t3379 t3380
private theorem t3353_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,T,T,F,F,T,T,F,F] t3353 = true := checkShortTree_node_of h3354_ok t3379_ok t3380_ok
private def t3433 : ShortTree := PF
private theorem t3433_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,T,T,F,F,T,T,F,T] t3433 = true := rfl
private def t3327 : ShortTree := SN (some h3328) t3353 t3433
private theorem t3327_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,T,T,F,F,T,T,F] t3327 = true := checkShortTree_node_of h3328_ok t3353_ok t3433_ok
private def t3434 : ShortTree := PF
private theorem t3434_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,T,T,F,F,T,T,T] t3434 = true := rfl
private def t3301 : ShortTree := SN (some h3302) t3327 t3434
private theorem t3301_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,T,T,F,F,T,T] t3301 = true := checkShortTree_node_of h3302_ok t3327_ok t3434_ok
private def t3166 : ShortTree := SN (some h3167) t3192 t3301
private theorem t3166_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,T,T,F,F,T] t3166 = true := checkShortTree_node_of h3167_ok t3192_ok t3301_ok
private def t3163 : ShortTree := SN (some h3164) t3165 t3166
private theorem t3163_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,T,T,F,F] t3163 = true := checkShortTree_node_of h3164_ok t3165_ok t3166_ok
private def t3435 : ShortTree := PF
private theorem t3435_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,T,T,F,T] t3435 = true := rfl
private def t3137 : ShortTree := SN (some h3138) t3163 t3435
private theorem t3137_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,T,T,F] t3137 = true := checkShortTree_node_of h3138_ok t3163_ok t3435_ok
private def t3436 : ShortTree := PF
private theorem t3436_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,T,T,T] t3436 = true := rfl
private def t3111 : ShortTree := SN (some h3112) t3137 t3436
private theorem t3111_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,T,T] t3111 = true := checkShortTree_node_of h3112_ok t3137_ok t3436_ok
private def t3084 : ShortTree := SN (some h3085) t3110 t3111
private theorem t3084_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F,T] t3084 = true := checkShortTree_node_of h3085_ok t3110_ok t3111_ok
private def t2275 : ShortTree := SN (some h2276) t2301 t3084
private theorem t2275_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,F] t2275 = true := checkShortTree_node_of h2276_ok t2301_ok t3084_ok
private def h3438_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T]] [] [])] 7)
private def d3439_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d3439_tl_ok : checkDesubChildren certSigmaS1Tbl h3438_st A0 0 F 8 d3439_tl = true := rfl
private def d3440 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3440_ok : checkDesubTree certSigmaS1Tbl h3438_st (A0.setP 0 7) d3440 = true := rfl
private def d3439_l7 : List DesubTree := d3440 :: d3439_tl
private theorem d3439_l7_ok : checkDesubChildren certSigmaS1Tbl h3438_st A0 0 F 7 d3439_l7 = true := checkDesubChildren_cons_of d3440_ok d3439_tl_ok
private def d3441 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3441_ok : checkDesubTree certSigmaS1Tbl h3438_st (A0.setP 0 6) d3441 = true := rfl
private def d3439_l6 : List DesubTree := d3441 :: d3439_l7
private theorem d3439_l6_ok : checkDesubChildren certSigmaS1Tbl h3438_st A0 0 F 6 d3439_l6 = true := checkDesubChildren_cons_of d3441_ok d3439_l7_ok
private def d3442 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3442_ok : checkDesubTree certSigmaS1Tbl h3438_st (A0.setP 0 5) d3442 = true := rfl
private def d3439_l5 : List DesubTree := d3442 :: d3439_l6
private theorem d3439_l5_ok : checkDesubChildren certSigmaS1Tbl h3438_st A0 0 F 5 d3439_l5 = true := checkDesubChildren_cons_of d3442_ok d3439_l6_ok
private def d3443 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d3443_ok : checkDesubTree certSigmaS1Tbl h3438_st (A0.setP 0 4) d3443 = true := rfl
private def d3439_l4 : List DesubTree := d3443 :: d3439_l5
private theorem d3439_l4_ok : checkDesubChildren certSigmaS1Tbl h3438_st A0 0 F 4 d3439_l4 = true := checkDesubChildren_cons_of d3443_ok d3439_l5_ok
private def d3444_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3444_tl_ok : checkDesubChildren certSigmaS1Tbl h3438_st (A0.setP 0 3) 1 T 5 d3444_tl = true := rfl
private def d3445 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3445_ok : checkDesubTree certSigmaS1Tbl h3438_st ((A0.setP 0 3).setS 1 4) d3445 = true := rfl
private def d3444_l4 : List DesubTree := d3445 :: d3444_tl
private theorem d3444_l4_ok : checkDesubChildren certSigmaS1Tbl h3438_st (A0.setP 0 3) 1 T 4 d3444_l4 = true := checkDesubChildren_cons_of d3445_ok d3444_tl_ok
private def d3446 : DesubTree := (DG 0 0)
private theorem d3446_ok : checkDesubTree certSigmaS1Tbl h3438_st ((A0.setP 0 3).setS 1 3) d3446 = true := rfl
private def d3444_l3 : List DesubTree := d3446 :: d3444_l4
private theorem d3444_l3_ok : checkDesubChildren certSigmaS1Tbl h3438_st (A0.setP 0 3) 1 T 3 d3444_l3 = true := checkDesubChildren_cons_of d3446_ok d3444_l4_ok
private def d3447 : DesubTree := (DG 0 0)
private theorem d3447_ok : checkDesubTree certSigmaS1Tbl h3438_st ((A0.setP 0 3).setS 1 2) d3447 = true := rfl
private def d3444_l2 : List DesubTree := d3447 :: d3444_l3
private theorem d3444_l2_ok : checkDesubChildren certSigmaS1Tbl h3438_st (A0.setP 0 3) 1 T 2 d3444_l2 = true := checkDesubChildren_cons_of d3447_ok d3444_l3_ok
private def d3448 : DesubTree := (DG 0 0)
private theorem d3448_ok : checkDesubTree certSigmaS1Tbl h3438_st ((A0.setP 0 3).setS 1 1) d3448 = true := rfl
private def d3444_l1 : List DesubTree := d3448 :: d3444_l2
private theorem d3444_l1_ok : checkDesubChildren certSigmaS1Tbl h3438_st (A0.setP 0 3) 1 T 1 d3444_l1 = true := checkDesubChildren_cons_of d3448_ok d3444_l2_ok
private def d3449 : DesubTree := (DG 0 0)
private theorem d3449_ok : checkDesubTree certSigmaS1Tbl h3438_st ((A0.setP 0 3).setS 1 0) d3449 = true := rfl
private def d3444_l0 : List DesubTree := d3449 :: d3444_l1
private theorem d3444_l0_ok : checkDesubChildren certSigmaS1Tbl h3438_st (A0.setP 0 3) 1 T 0 d3444_l0 = true := checkDesubChildren_cons_of d3449_ok d3444_l1_ok
private def d3444 : DesubTree := BS 1 d3444_l0
private theorem d3444_ok : checkDesubTree certSigmaS1Tbl h3438_st (A0.setP 0 3) d3444 = true := checkDesubTree_branchS_of rfl d3444_l0_ok
private def d3439_l3 : List DesubTree := d3444 :: d3439_l4
private theorem d3439_l3_ok : checkDesubChildren certSigmaS1Tbl h3438_st A0 0 F 3 d3439_l3 = true := checkDesubChildren_cons_of d3444_ok d3439_l4_ok
private def d3450_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d3450_tl_ok : checkDesubChildren certSigmaS1Tbl h3438_st (A0.setP 0 2) 1 T 6 d3450_tl = true := rfl
private def d3451 : DesubTree := (DG 0 0)
private theorem d3451_ok : checkDesubTree certSigmaS1Tbl h3438_st ((A0.setP 0 2).setS 1 5) d3451 = true := rfl
private def d3450_l5 : List DesubTree := d3451 :: d3450_tl
private theorem d3450_l5_ok : checkDesubChildren certSigmaS1Tbl h3438_st (A0.setP 0 2) 1 T 5 d3450_l5 = true := checkDesubChildren_cons_of d3451_ok d3450_tl_ok
private def d3452 : DesubTree := (DG 0 0)
private theorem d3452_ok : checkDesubTree certSigmaS1Tbl h3438_st ((A0.setP 0 2).setS 1 4) d3452 = true := rfl
private def d3450_l4 : List DesubTree := d3452 :: d3450_l5
private theorem d3450_l4_ok : checkDesubChildren certSigmaS1Tbl h3438_st (A0.setP 0 2) 1 T 4 d3450_l4 = true := checkDesubChildren_cons_of d3452_ok d3450_l5_ok
private def d3453 : DesubTree := (DG 0 0)
private theorem d3453_ok : checkDesubTree certSigmaS1Tbl h3438_st ((A0.setP 0 2).setS 1 3) d3453 = true := rfl
private def d3450_l3 : List DesubTree := d3453 :: d3450_l4
private theorem d3450_l3_ok : checkDesubChildren certSigmaS1Tbl h3438_st (A0.setP 0 2) 1 T 3 d3450_l3 = true := checkDesubChildren_cons_of d3453_ok d3450_l4_ok
private def d3454 : DesubTree := (DG 0 0)
private theorem d3454_ok : checkDesubTree certSigmaS1Tbl h3438_st ((A0.setP 0 2).setS 1 2) d3454 = true := rfl
private def d3450_l2 : List DesubTree := d3454 :: d3450_l3
private theorem d3450_l2_ok : checkDesubChildren certSigmaS1Tbl h3438_st (A0.setP 0 2) 1 T 2 d3450_l2 = true := checkDesubChildren_cons_of d3454_ok d3450_l3_ok
private def d3455 : DesubTree := (DG 0 0)
private theorem d3455_ok : checkDesubTree certSigmaS1Tbl h3438_st ((A0.setP 0 2).setS 1 1) d3455 = true := rfl
private def d3450_l1 : List DesubTree := d3455 :: d3450_l2
private theorem d3450_l1_ok : checkDesubChildren certSigmaS1Tbl h3438_st (A0.setP 0 2) 1 T 1 d3450_l1 = true := checkDesubChildren_cons_of d3455_ok d3450_l2_ok
private def d3456 : DesubTree := (DG 0 0)
private theorem d3456_ok : checkDesubTree certSigmaS1Tbl h3438_st ((A0.setP 0 2).setS 1 0) d3456 = true := rfl
private def d3450_l0 : List DesubTree := d3456 :: d3450_l1
private theorem d3450_l0_ok : checkDesubChildren certSigmaS1Tbl h3438_st (A0.setP 0 2) 1 T 0 d3450_l0 = true := checkDesubChildren_cons_of d3456_ok d3450_l1_ok
private def d3450 : DesubTree := BS 1 d3450_l0
private theorem d3450_ok : checkDesubTree certSigmaS1Tbl h3438_st (A0.setP 0 2) d3450 = true := checkDesubTree_branchS_of rfl d3450_l0_ok
private def d3439_l2 : List DesubTree := d3450 :: d3439_l3
private theorem d3439_l2_ok : checkDesubChildren certSigmaS1Tbl h3438_st A0 0 F 2 d3439_l2 = true := checkDesubChildren_cons_of d3450_ok d3439_l3_ok
private def d3457_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3457_tl_ok : checkDesubChildren certSigmaS1Tbl h3438_st (A0.setP 0 1) 1 T 4 d3457_tl = true := rfl
private def d3458 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3458_ok : checkDesubTree certSigmaS1Tbl h3438_st ((A0.setP 0 1).setS 1 3) d3458 = true := rfl
private def d3457_l3 : List DesubTree := d3458 :: d3457_tl
private theorem d3457_l3_ok : checkDesubChildren certSigmaS1Tbl h3438_st (A0.setP 0 1) 1 T 3 d3457_l3 = true := checkDesubChildren_cons_of d3458_ok d3457_tl_ok
private def d3459 : DesubTree := (DG 0 0)
private theorem d3459_ok : checkDesubTree certSigmaS1Tbl h3438_st ((A0.setP 0 1).setS 1 2) d3459 = true := rfl
private def d3457_l2 : List DesubTree := d3459 :: d3457_l3
private theorem d3457_l2_ok : checkDesubChildren certSigmaS1Tbl h3438_st (A0.setP 0 1) 1 T 2 d3457_l2 = true := checkDesubChildren_cons_of d3459_ok d3457_l3_ok
private def d3460 : DesubTree := (DG 0 0)
private theorem d3460_ok : checkDesubTree certSigmaS1Tbl h3438_st ((A0.setP 0 1).setS 1 1) d3460 = true := rfl
private def d3457_l1 : List DesubTree := d3460 :: d3457_l2
private theorem d3457_l1_ok : checkDesubChildren certSigmaS1Tbl h3438_st (A0.setP 0 1) 1 T 1 d3457_l1 = true := checkDesubChildren_cons_of d3460_ok d3457_l2_ok
private def d3461 : DesubTree := (DG 0 0)
private theorem d3461_ok : checkDesubTree certSigmaS1Tbl h3438_st ((A0.setP 0 1).setS 1 0) d3461 = true := rfl
private def d3457_l0 : List DesubTree := d3461 :: d3457_l1
private theorem d3457_l0_ok : checkDesubChildren certSigmaS1Tbl h3438_st (A0.setP 0 1) 1 T 0 d3457_l0 = true := checkDesubChildren_cons_of d3461_ok d3457_l1_ok
private def d3457 : DesubTree := BS 1 d3457_l0
private theorem d3457_ok : checkDesubTree certSigmaS1Tbl h3438_st (A0.setP 0 1) d3457 = true := checkDesubTree_branchS_of rfl d3457_l0_ok
private def d3439_l1 : List DesubTree := d3457 :: d3439_l2
private theorem d3439_l1_ok : checkDesubChildren certSigmaS1Tbl h3438_st A0 0 F 1 d3439_l1 = true := checkDesubChildren_cons_of d3457_ok d3439_l2_ok
private def d3462 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3462_ok : checkDesubTree certSigmaS1Tbl h3438_st (A0.setP 0 0) d3462 = true := rfl
private def d3439_l0 : List DesubTree := d3462 :: d3439_l1
private theorem d3439_l0_ok : checkDesubChildren certSigmaS1Tbl h3438_st A0 0 F 0 d3439_l0 = true := checkDesubChildren_cons_of d3462_ok d3439_l1_ok
private def d3439 : DesubTree := BP 0 d3439_l0
private theorem d3439_ok : checkDesubTree certSigmaS1Tbl h3438_st A0 d3439 = true := checkDesubTree_branchP_of rfl d3439_l0_ok
private def h3438 : HereWit := HD d3439
private theorem h3438_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,T] h3438 = true := checkHereWit_deadDesub_of (st' := h3438_st) rfl d3439_ok
private def h3464_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,T,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,T,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F]] [] [])] 7)
private def d3465_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d3465_tl_ok : checkDesubChildren certSigmaS1Tbl h3464_st A0 0 F 8 d3465_tl = true := rfl
private def d3466 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3466_ok : checkDesubTree certSigmaS1Tbl h3464_st (A0.setP 0 7) d3466 = true := rfl
private def d3465_l7 : List DesubTree := d3466 :: d3465_tl
private theorem d3465_l7_ok : checkDesubChildren certSigmaS1Tbl h3464_st A0 0 F 7 d3465_l7 = true := checkDesubChildren_cons_of d3466_ok d3465_tl_ok
private def d3467 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3467_ok : checkDesubTree certSigmaS1Tbl h3464_st (A0.setP 0 6) d3467 = true := rfl
private def d3465_l6 : List DesubTree := d3467 :: d3465_l7
private theorem d3465_l6_ok : checkDesubChildren certSigmaS1Tbl h3464_st A0 0 F 6 d3465_l6 = true := checkDesubChildren_cons_of d3467_ok d3465_l7_ok
private def d3468 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3468_ok : checkDesubTree certSigmaS1Tbl h3464_st (A0.setP 0 5) d3468 = true := rfl
private def d3465_l5 : List DesubTree := d3468 :: d3465_l6
private theorem d3465_l5_ok : checkDesubChildren certSigmaS1Tbl h3464_st A0 0 F 5 d3465_l5 = true := checkDesubChildren_cons_of d3468_ok d3465_l6_ok
private def d3469 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d3469_ok : checkDesubTree certSigmaS1Tbl h3464_st (A0.setP 0 4) d3469 = true := rfl
private def d3465_l4 : List DesubTree := d3469 :: d3465_l5
private theorem d3465_l4_ok : checkDesubChildren certSigmaS1Tbl h3464_st A0 0 F 4 d3465_l4 = true := checkDesubChildren_cons_of d3469_ok d3465_l5_ok
private def d3470_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3470_tl_ok : checkDesubChildren certSigmaS1Tbl h3464_st (A0.setP 0 3) 1 T 5 d3470_tl = true := rfl
private def d3471 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3471_ok : checkDesubTree certSigmaS1Tbl h3464_st ((A0.setP 0 3).setS 1 4) d3471 = true := rfl
private def d3470_l4 : List DesubTree := d3471 :: d3470_tl
private theorem d3470_l4_ok : checkDesubChildren certSigmaS1Tbl h3464_st (A0.setP 0 3) 1 T 4 d3470_l4 = true := checkDesubChildren_cons_of d3471_ok d3470_tl_ok
private def d3472 : DesubTree := (DG 0 0)
private theorem d3472_ok : checkDesubTree certSigmaS1Tbl h3464_st ((A0.setP 0 3).setS 1 3) d3472 = true := rfl
private def d3470_l3 : List DesubTree := d3472 :: d3470_l4
private theorem d3470_l3_ok : checkDesubChildren certSigmaS1Tbl h3464_st (A0.setP 0 3) 1 T 3 d3470_l3 = true := checkDesubChildren_cons_of d3472_ok d3470_l4_ok
private def d3473 : DesubTree := (DG 0 0)
private theorem d3473_ok : checkDesubTree certSigmaS1Tbl h3464_st ((A0.setP 0 3).setS 1 2) d3473 = true := rfl
private def d3470_l2 : List DesubTree := d3473 :: d3470_l3
private theorem d3470_l2_ok : checkDesubChildren certSigmaS1Tbl h3464_st (A0.setP 0 3) 1 T 2 d3470_l2 = true := checkDesubChildren_cons_of d3473_ok d3470_l3_ok
private def d3474 : DesubTree := (DG 0 0)
private theorem d3474_ok : checkDesubTree certSigmaS1Tbl h3464_st ((A0.setP 0 3).setS 1 1) d3474 = true := rfl
private def d3470_l1 : List DesubTree := d3474 :: d3470_l2
private theorem d3470_l1_ok : checkDesubChildren certSigmaS1Tbl h3464_st (A0.setP 0 3) 1 T 1 d3470_l1 = true := checkDesubChildren_cons_of d3474_ok d3470_l2_ok
private def d3475 : DesubTree := (DG 0 0)
private theorem d3475_ok : checkDesubTree certSigmaS1Tbl h3464_st ((A0.setP 0 3).setS 1 0) d3475 = true := rfl
private def d3470_l0 : List DesubTree := d3475 :: d3470_l1
private theorem d3470_l0_ok : checkDesubChildren certSigmaS1Tbl h3464_st (A0.setP 0 3) 1 T 0 d3470_l0 = true := checkDesubChildren_cons_of d3475_ok d3470_l1_ok
private def d3470 : DesubTree := BS 1 d3470_l0
private theorem d3470_ok : checkDesubTree certSigmaS1Tbl h3464_st (A0.setP 0 3) d3470 = true := checkDesubTree_branchS_of rfl d3470_l0_ok
private def d3465_l3 : List DesubTree := d3470 :: d3465_l4
private theorem d3465_l3_ok : checkDesubChildren certSigmaS1Tbl h3464_st A0 0 F 3 d3465_l3 = true := checkDesubChildren_cons_of d3470_ok d3465_l4_ok
private def d3476_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d3476_tl_ok : checkDesubChildren certSigmaS1Tbl h3464_st (A0.setP 0 2) 1 T 6 d3476_tl = true := rfl
private def d3477 : DesubTree := (DG 0 0)
private theorem d3477_ok : checkDesubTree certSigmaS1Tbl h3464_st ((A0.setP 0 2).setS 1 5) d3477 = true := rfl
private def d3476_l5 : List DesubTree := d3477 :: d3476_tl
private theorem d3476_l5_ok : checkDesubChildren certSigmaS1Tbl h3464_st (A0.setP 0 2) 1 T 5 d3476_l5 = true := checkDesubChildren_cons_of d3477_ok d3476_tl_ok
private def d3478 : DesubTree := (DG 0 0)
private theorem d3478_ok : checkDesubTree certSigmaS1Tbl h3464_st ((A0.setP 0 2).setS 1 4) d3478 = true := rfl
private def d3476_l4 : List DesubTree := d3478 :: d3476_l5
private theorem d3476_l4_ok : checkDesubChildren certSigmaS1Tbl h3464_st (A0.setP 0 2) 1 T 4 d3476_l4 = true := checkDesubChildren_cons_of d3478_ok d3476_l5_ok
private def d3479 : DesubTree := (DG 0 0)
private theorem d3479_ok : checkDesubTree certSigmaS1Tbl h3464_st ((A0.setP 0 2).setS 1 3) d3479 = true := rfl
private def d3476_l3 : List DesubTree := d3479 :: d3476_l4
private theorem d3476_l3_ok : checkDesubChildren certSigmaS1Tbl h3464_st (A0.setP 0 2) 1 T 3 d3476_l3 = true := checkDesubChildren_cons_of d3479_ok d3476_l4_ok
private def d3480 : DesubTree := (DG 0 0)
private theorem d3480_ok : checkDesubTree certSigmaS1Tbl h3464_st ((A0.setP 0 2).setS 1 2) d3480 = true := rfl
private def d3476_l2 : List DesubTree := d3480 :: d3476_l3
private theorem d3476_l2_ok : checkDesubChildren certSigmaS1Tbl h3464_st (A0.setP 0 2) 1 T 2 d3476_l2 = true := checkDesubChildren_cons_of d3480_ok d3476_l3_ok
private def d3481 : DesubTree := (DG 0 0)
private theorem d3481_ok : checkDesubTree certSigmaS1Tbl h3464_st ((A0.setP 0 2).setS 1 1) d3481 = true := rfl
private def d3476_l1 : List DesubTree := d3481 :: d3476_l2
private theorem d3476_l1_ok : checkDesubChildren certSigmaS1Tbl h3464_st (A0.setP 0 2) 1 T 1 d3476_l1 = true := checkDesubChildren_cons_of d3481_ok d3476_l2_ok
private def d3482 : DesubTree := (DG 0 0)
private theorem d3482_ok : checkDesubTree certSigmaS1Tbl h3464_st ((A0.setP 0 2).setS 1 0) d3482 = true := rfl
private def d3476_l0 : List DesubTree := d3482 :: d3476_l1
private theorem d3476_l0_ok : checkDesubChildren certSigmaS1Tbl h3464_st (A0.setP 0 2) 1 T 0 d3476_l0 = true := checkDesubChildren_cons_of d3482_ok d3476_l1_ok
private def d3476 : DesubTree := BS 1 d3476_l0
private theorem d3476_ok : checkDesubTree certSigmaS1Tbl h3464_st (A0.setP 0 2) d3476 = true := checkDesubTree_branchS_of rfl d3476_l0_ok
private def d3465_l2 : List DesubTree := d3476 :: d3465_l3
private theorem d3465_l2_ok : checkDesubChildren certSigmaS1Tbl h3464_st A0 0 F 2 d3465_l2 = true := checkDesubChildren_cons_of d3476_ok d3465_l3_ok
private def d3483_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3483_tl_ok : checkDesubChildren certSigmaS1Tbl h3464_st (A0.setP 0 1) 1 T 4 d3483_tl = true := rfl
private def d3484 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3484_ok : checkDesubTree certSigmaS1Tbl h3464_st ((A0.setP 0 1).setS 1 3) d3484 = true := rfl
private def d3483_l3 : List DesubTree := d3484 :: d3483_tl
private theorem d3483_l3_ok : checkDesubChildren certSigmaS1Tbl h3464_st (A0.setP 0 1) 1 T 3 d3483_l3 = true := checkDesubChildren_cons_of d3484_ok d3483_tl_ok
private def d3485 : DesubTree := (DG 0 0)
private theorem d3485_ok : checkDesubTree certSigmaS1Tbl h3464_st ((A0.setP 0 1).setS 1 2) d3485 = true := rfl
private def d3483_l2 : List DesubTree := d3485 :: d3483_l3
private theorem d3483_l2_ok : checkDesubChildren certSigmaS1Tbl h3464_st (A0.setP 0 1) 1 T 2 d3483_l2 = true := checkDesubChildren_cons_of d3485_ok d3483_l3_ok
private def d3486 : DesubTree := (DG 0 0)
private theorem d3486_ok : checkDesubTree certSigmaS1Tbl h3464_st ((A0.setP 0 1).setS 1 1) d3486 = true := rfl
private def d3483_l1 : List DesubTree := d3486 :: d3483_l2
private theorem d3483_l1_ok : checkDesubChildren certSigmaS1Tbl h3464_st (A0.setP 0 1) 1 T 1 d3483_l1 = true := checkDesubChildren_cons_of d3486_ok d3483_l2_ok
private def d3487 : DesubTree := (DG 0 0)
private theorem d3487_ok : checkDesubTree certSigmaS1Tbl h3464_st ((A0.setP 0 1).setS 1 0) d3487 = true := rfl
private def d3483_l0 : List DesubTree := d3487 :: d3483_l1
private theorem d3483_l0_ok : checkDesubChildren certSigmaS1Tbl h3464_st (A0.setP 0 1) 1 T 0 d3483_l0 = true := checkDesubChildren_cons_of d3487_ok d3483_l1_ok
private def d3483 : DesubTree := BS 1 d3483_l0
private theorem d3483_ok : checkDesubTree certSigmaS1Tbl h3464_st (A0.setP 0 1) d3483 = true := checkDesubTree_branchS_of rfl d3483_l0_ok
private def d3465_l1 : List DesubTree := d3483 :: d3465_l2
private theorem d3465_l1_ok : checkDesubChildren certSigmaS1Tbl h3464_st A0 0 F 1 d3465_l1 = true := checkDesubChildren_cons_of d3483_ok d3465_l2_ok
private def d3488 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3488_ok : checkDesubTree certSigmaS1Tbl h3464_st (A0.setP 0 0) d3488 = true := rfl
private def d3465_l0 : List DesubTree := d3488 :: d3465_l1
private theorem d3465_l0_ok : checkDesubChildren certSigmaS1Tbl h3464_st A0 0 F 0 d3465_l0 = true := checkDesubChildren_cons_of d3488_ok d3465_l1_ok
private def d3465 : DesubTree := BP 0 d3465_l0
private theorem d3465_ok : checkDesubTree certSigmaS1Tbl h3464_st A0 d3465 = true := checkDesubTree_branchP_of rfl d3465_l0_ok
private def h3464 : HereWit := HD d3465
private theorem h3464_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,T,F] h3464 = true := checkHereWit_deadDesub_of (st' := h3464_st) rfl d3465_ok
private def h3490_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,T,F,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F]] [] [])] 7)
private def d3491_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d3491_tl_ok : checkDesubChildren certSigmaS1Tbl h3490_st A0 0 F 8 d3491_tl = true := rfl
private def d3492 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3492_ok : checkDesubTree certSigmaS1Tbl h3490_st (A0.setP 0 7) d3492 = true := rfl
private def d3491_l7 : List DesubTree := d3492 :: d3491_tl
private theorem d3491_l7_ok : checkDesubChildren certSigmaS1Tbl h3490_st A0 0 F 7 d3491_l7 = true := checkDesubChildren_cons_of d3492_ok d3491_tl_ok
private def d3493 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3493_ok : checkDesubTree certSigmaS1Tbl h3490_st (A0.setP 0 6) d3493 = true := rfl
private def d3491_l6 : List DesubTree := d3493 :: d3491_l7
private theorem d3491_l6_ok : checkDesubChildren certSigmaS1Tbl h3490_st A0 0 F 6 d3491_l6 = true := checkDesubChildren_cons_of d3493_ok d3491_l7_ok
private def d3494 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3494_ok : checkDesubTree certSigmaS1Tbl h3490_st (A0.setP 0 5) d3494 = true := rfl
private def d3491_l5 : List DesubTree := d3494 :: d3491_l6
private theorem d3491_l5_ok : checkDesubChildren certSigmaS1Tbl h3490_st A0 0 F 5 d3491_l5 = true := checkDesubChildren_cons_of d3494_ok d3491_l6_ok
private def d3495 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d3495_ok : checkDesubTree certSigmaS1Tbl h3490_st (A0.setP 0 4) d3495 = true := rfl
private def d3491_l4 : List DesubTree := d3495 :: d3491_l5
private theorem d3491_l4_ok : checkDesubChildren certSigmaS1Tbl h3490_st A0 0 F 4 d3491_l4 = true := checkDesubChildren_cons_of d3495_ok d3491_l5_ok
private def d3496_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3496_tl_ok : checkDesubChildren certSigmaS1Tbl h3490_st (A0.setP 0 3) 1 T 5 d3496_tl = true := rfl
private def d3497 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3497_ok : checkDesubTree certSigmaS1Tbl h3490_st ((A0.setP 0 3).setS 1 4) d3497 = true := rfl
private def d3496_l4 : List DesubTree := d3497 :: d3496_tl
private theorem d3496_l4_ok : checkDesubChildren certSigmaS1Tbl h3490_st (A0.setP 0 3) 1 T 4 d3496_l4 = true := checkDesubChildren_cons_of d3497_ok d3496_tl_ok
private def d3498 : DesubTree := (DG 0 0)
private theorem d3498_ok : checkDesubTree certSigmaS1Tbl h3490_st ((A0.setP 0 3).setS 1 3) d3498 = true := rfl
private def d3496_l3 : List DesubTree := d3498 :: d3496_l4
private theorem d3496_l3_ok : checkDesubChildren certSigmaS1Tbl h3490_st (A0.setP 0 3) 1 T 3 d3496_l3 = true := checkDesubChildren_cons_of d3498_ok d3496_l4_ok
private def d3499 : DesubTree := (DG 0 0)
private theorem d3499_ok : checkDesubTree certSigmaS1Tbl h3490_st ((A0.setP 0 3).setS 1 2) d3499 = true := rfl
private def d3496_l2 : List DesubTree := d3499 :: d3496_l3
private theorem d3496_l2_ok : checkDesubChildren certSigmaS1Tbl h3490_st (A0.setP 0 3) 1 T 2 d3496_l2 = true := checkDesubChildren_cons_of d3499_ok d3496_l3_ok
private def d3500 : DesubTree := (DG 0 0)
private theorem d3500_ok : checkDesubTree certSigmaS1Tbl h3490_st ((A0.setP 0 3).setS 1 1) d3500 = true := rfl
private def d3496_l1 : List DesubTree := d3500 :: d3496_l2
private theorem d3496_l1_ok : checkDesubChildren certSigmaS1Tbl h3490_st (A0.setP 0 3) 1 T 1 d3496_l1 = true := checkDesubChildren_cons_of d3500_ok d3496_l2_ok
private def d3501 : DesubTree := (DG 0 0)
private theorem d3501_ok : checkDesubTree certSigmaS1Tbl h3490_st ((A0.setP 0 3).setS 1 0) d3501 = true := rfl
private def d3496_l0 : List DesubTree := d3501 :: d3496_l1
private theorem d3496_l0_ok : checkDesubChildren certSigmaS1Tbl h3490_st (A0.setP 0 3) 1 T 0 d3496_l0 = true := checkDesubChildren_cons_of d3501_ok d3496_l1_ok
private def d3496 : DesubTree := BS 1 d3496_l0
private theorem d3496_ok : checkDesubTree certSigmaS1Tbl h3490_st (A0.setP 0 3) d3496 = true := checkDesubTree_branchS_of rfl d3496_l0_ok
private def d3491_l3 : List DesubTree := d3496 :: d3491_l4
private theorem d3491_l3_ok : checkDesubChildren certSigmaS1Tbl h3490_st A0 0 F 3 d3491_l3 = true := checkDesubChildren_cons_of d3496_ok d3491_l4_ok
private def d3502_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d3502_tl_ok : checkDesubChildren certSigmaS1Tbl h3490_st (A0.setP 0 2) 1 T 6 d3502_tl = true := rfl
private def d3503 : DesubTree := (DG 0 0)
private theorem d3503_ok : checkDesubTree certSigmaS1Tbl h3490_st ((A0.setP 0 2).setS 1 5) d3503 = true := rfl
private def d3502_l5 : List DesubTree := d3503 :: d3502_tl
private theorem d3502_l5_ok : checkDesubChildren certSigmaS1Tbl h3490_st (A0.setP 0 2) 1 T 5 d3502_l5 = true := checkDesubChildren_cons_of d3503_ok d3502_tl_ok
private def d3504 : DesubTree := (DG 0 0)
private theorem d3504_ok : checkDesubTree certSigmaS1Tbl h3490_st ((A0.setP 0 2).setS 1 4) d3504 = true := rfl
private def d3502_l4 : List DesubTree := d3504 :: d3502_l5
private theorem d3502_l4_ok : checkDesubChildren certSigmaS1Tbl h3490_st (A0.setP 0 2) 1 T 4 d3502_l4 = true := checkDesubChildren_cons_of d3504_ok d3502_l5_ok
private def d3505 : DesubTree := (DG 0 0)
private theorem d3505_ok : checkDesubTree certSigmaS1Tbl h3490_st ((A0.setP 0 2).setS 1 3) d3505 = true := rfl
private def d3502_l3 : List DesubTree := d3505 :: d3502_l4
private theorem d3502_l3_ok : checkDesubChildren certSigmaS1Tbl h3490_st (A0.setP 0 2) 1 T 3 d3502_l3 = true := checkDesubChildren_cons_of d3505_ok d3502_l4_ok
private def d3506 : DesubTree := (DG 0 0)
private theorem d3506_ok : checkDesubTree certSigmaS1Tbl h3490_st ((A0.setP 0 2).setS 1 2) d3506 = true := rfl
private def d3502_l2 : List DesubTree := d3506 :: d3502_l3
private theorem d3502_l2_ok : checkDesubChildren certSigmaS1Tbl h3490_st (A0.setP 0 2) 1 T 2 d3502_l2 = true := checkDesubChildren_cons_of d3506_ok d3502_l3_ok
private def d3507 : DesubTree := (DG 0 0)
private theorem d3507_ok : checkDesubTree certSigmaS1Tbl h3490_st ((A0.setP 0 2).setS 1 1) d3507 = true := rfl
private def d3502_l1 : List DesubTree := d3507 :: d3502_l2
private theorem d3502_l1_ok : checkDesubChildren certSigmaS1Tbl h3490_st (A0.setP 0 2) 1 T 1 d3502_l1 = true := checkDesubChildren_cons_of d3507_ok d3502_l2_ok
private def d3508 : DesubTree := (DG 0 0)
private theorem d3508_ok : checkDesubTree certSigmaS1Tbl h3490_st ((A0.setP 0 2).setS 1 0) d3508 = true := rfl
private def d3502_l0 : List DesubTree := d3508 :: d3502_l1
private theorem d3502_l0_ok : checkDesubChildren certSigmaS1Tbl h3490_st (A0.setP 0 2) 1 T 0 d3502_l0 = true := checkDesubChildren_cons_of d3508_ok d3502_l1_ok
private def d3502 : DesubTree := BS 1 d3502_l0
private theorem d3502_ok : checkDesubTree certSigmaS1Tbl h3490_st (A0.setP 0 2) d3502 = true := checkDesubTree_branchS_of rfl d3502_l0_ok
private def d3491_l2 : List DesubTree := d3502 :: d3491_l3
private theorem d3491_l2_ok : checkDesubChildren certSigmaS1Tbl h3490_st A0 0 F 2 d3491_l2 = true := checkDesubChildren_cons_of d3502_ok d3491_l3_ok
private def d3509_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3509_tl_ok : checkDesubChildren certSigmaS1Tbl h3490_st (A0.setP 0 1) 1 T 4 d3509_tl = true := rfl
private def d3510 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3510_ok : checkDesubTree certSigmaS1Tbl h3490_st ((A0.setP 0 1).setS 1 3) d3510 = true := rfl
private def d3509_l3 : List DesubTree := d3510 :: d3509_tl
private theorem d3509_l3_ok : checkDesubChildren certSigmaS1Tbl h3490_st (A0.setP 0 1) 1 T 3 d3509_l3 = true := checkDesubChildren_cons_of d3510_ok d3509_tl_ok
private def d3511 : DesubTree := (DG 0 0)
private theorem d3511_ok : checkDesubTree certSigmaS1Tbl h3490_st ((A0.setP 0 1).setS 1 2) d3511 = true := rfl
private def d3509_l2 : List DesubTree := d3511 :: d3509_l3
private theorem d3509_l2_ok : checkDesubChildren certSigmaS1Tbl h3490_st (A0.setP 0 1) 1 T 2 d3509_l2 = true := checkDesubChildren_cons_of d3511_ok d3509_l3_ok
private def d3512 : DesubTree := (DG 0 0)
private theorem d3512_ok : checkDesubTree certSigmaS1Tbl h3490_st ((A0.setP 0 1).setS 1 1) d3512 = true := rfl
private def d3509_l1 : List DesubTree := d3512 :: d3509_l2
private theorem d3509_l1_ok : checkDesubChildren certSigmaS1Tbl h3490_st (A0.setP 0 1) 1 T 1 d3509_l1 = true := checkDesubChildren_cons_of d3512_ok d3509_l2_ok
private def d3513 : DesubTree := (DG 0 0)
private theorem d3513_ok : checkDesubTree certSigmaS1Tbl h3490_st ((A0.setP 0 1).setS 1 0) d3513 = true := rfl
private def d3509_l0 : List DesubTree := d3513 :: d3509_l1
private theorem d3509_l0_ok : checkDesubChildren certSigmaS1Tbl h3490_st (A0.setP 0 1) 1 T 0 d3509_l0 = true := checkDesubChildren_cons_of d3513_ok d3509_l1_ok
private def d3509 : DesubTree := BS 1 d3509_l0
private theorem d3509_ok : checkDesubTree certSigmaS1Tbl h3490_st (A0.setP 0 1) d3509 = true := checkDesubTree_branchS_of rfl d3509_l0_ok
private def d3491_l1 : List DesubTree := d3509 :: d3491_l2
private theorem d3491_l1_ok : checkDesubChildren certSigmaS1Tbl h3490_st A0 0 F 1 d3491_l1 = true := checkDesubChildren_cons_of d3509_ok d3491_l2_ok
private def d3514 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3514_ok : checkDesubTree certSigmaS1Tbl h3490_st (A0.setP 0 0) d3514 = true := rfl
private def d3491_l0 : List DesubTree := d3514 :: d3491_l1
private theorem d3491_l0_ok : checkDesubChildren certSigmaS1Tbl h3490_st A0 0 F 0 d3491_l0 = true := checkDesubChildren_cons_of d3514_ok d3491_l1_ok
private def d3491 : DesubTree := BP 0 d3491_l0
private theorem d3491_ok : checkDesubTree certSigmaS1Tbl h3490_st A0 d3491 = true := checkDesubTree_branchP_of rfl d3491_l0_ok
private def h3490 : HereWit := HD d3491
private theorem h3490_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,T,F,F] h3490 = true := checkHereWit_deadDesub_of (st' := h3490_st) rfl d3491_ok
private def t3515 : ShortTree := PF
private theorem t3515_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,T,F,F,F] t3515 = true := rfl
private def h3517_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,T,F,F,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T]] [] [])] 7)
private def d3518_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d3518_tl_ok : checkDesubChildren certSigmaS1Tbl h3517_st A0 0 F 8 d3518_tl = true := rfl
private def d3519 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3519_ok : checkDesubTree certSigmaS1Tbl h3517_st (A0.setP 0 7) d3519 = true := rfl
private def d3518_l7 : List DesubTree := d3519 :: d3518_tl
private theorem d3518_l7_ok : checkDesubChildren certSigmaS1Tbl h3517_st A0 0 F 7 d3518_l7 = true := checkDesubChildren_cons_of d3519_ok d3518_tl_ok
private def d3520 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3520_ok : checkDesubTree certSigmaS1Tbl h3517_st (A0.setP 0 6) d3520 = true := rfl
private def d3518_l6 : List DesubTree := d3520 :: d3518_l7
private theorem d3518_l6_ok : checkDesubChildren certSigmaS1Tbl h3517_st A0 0 F 6 d3518_l6 = true := checkDesubChildren_cons_of d3520_ok d3518_l7_ok
private def d3521 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3521_ok : checkDesubTree certSigmaS1Tbl h3517_st (A0.setP 0 5) d3521 = true := rfl
private def d3518_l5 : List DesubTree := d3521 :: d3518_l6
private theorem d3518_l5_ok : checkDesubChildren certSigmaS1Tbl h3517_st A0 0 F 5 d3518_l5 = true := checkDesubChildren_cons_of d3521_ok d3518_l6_ok
private def d3522 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d3522_ok : checkDesubTree certSigmaS1Tbl h3517_st (A0.setP 0 4) d3522 = true := rfl
private def d3518_l4 : List DesubTree := d3522 :: d3518_l5
private theorem d3518_l4_ok : checkDesubChildren certSigmaS1Tbl h3517_st A0 0 F 4 d3518_l4 = true := checkDesubChildren_cons_of d3522_ok d3518_l5_ok
private def d3523_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3523_tl_ok : checkDesubChildren certSigmaS1Tbl h3517_st (A0.setP 0 3) 1 T 5 d3523_tl = true := rfl
private def d3524 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3524_ok : checkDesubTree certSigmaS1Tbl h3517_st ((A0.setP 0 3).setS 1 4) d3524 = true := rfl
private def d3523_l4 : List DesubTree := d3524 :: d3523_tl
private theorem d3523_l4_ok : checkDesubChildren certSigmaS1Tbl h3517_st (A0.setP 0 3) 1 T 4 d3523_l4 = true := checkDesubChildren_cons_of d3524_ok d3523_tl_ok
private def d3525 : DesubTree := (DG 0 0)
private theorem d3525_ok : checkDesubTree certSigmaS1Tbl h3517_st ((A0.setP 0 3).setS 1 3) d3525 = true := rfl
private def d3523_l3 : List DesubTree := d3525 :: d3523_l4
private theorem d3523_l3_ok : checkDesubChildren certSigmaS1Tbl h3517_st (A0.setP 0 3) 1 T 3 d3523_l3 = true := checkDesubChildren_cons_of d3525_ok d3523_l4_ok
private def d3526 : DesubTree := (DG 0 0)
private theorem d3526_ok : checkDesubTree certSigmaS1Tbl h3517_st ((A0.setP 0 3).setS 1 2) d3526 = true := rfl
private def d3523_l2 : List DesubTree := d3526 :: d3523_l3
private theorem d3523_l2_ok : checkDesubChildren certSigmaS1Tbl h3517_st (A0.setP 0 3) 1 T 2 d3523_l2 = true := checkDesubChildren_cons_of d3526_ok d3523_l3_ok
private def d3527 : DesubTree := (DG 0 0)
private theorem d3527_ok : checkDesubTree certSigmaS1Tbl h3517_st ((A0.setP 0 3).setS 1 1) d3527 = true := rfl
private def d3523_l1 : List DesubTree := d3527 :: d3523_l2
private theorem d3523_l1_ok : checkDesubChildren certSigmaS1Tbl h3517_st (A0.setP 0 3) 1 T 1 d3523_l1 = true := checkDesubChildren_cons_of d3527_ok d3523_l2_ok
private def d3528 : DesubTree := (DG 0 0)
private theorem d3528_ok : checkDesubTree certSigmaS1Tbl h3517_st ((A0.setP 0 3).setS 1 0) d3528 = true := rfl
private def d3523_l0 : List DesubTree := d3528 :: d3523_l1
private theorem d3523_l0_ok : checkDesubChildren certSigmaS1Tbl h3517_st (A0.setP 0 3) 1 T 0 d3523_l0 = true := checkDesubChildren_cons_of d3528_ok d3523_l1_ok
private def d3523 : DesubTree := BS 1 d3523_l0
private theorem d3523_ok : checkDesubTree certSigmaS1Tbl h3517_st (A0.setP 0 3) d3523 = true := checkDesubTree_branchS_of rfl d3523_l0_ok
private def d3518_l3 : List DesubTree := d3523 :: d3518_l4
private theorem d3518_l3_ok : checkDesubChildren certSigmaS1Tbl h3517_st A0 0 F 3 d3518_l3 = true := checkDesubChildren_cons_of d3523_ok d3518_l4_ok
private def d3529_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d3529_tl_ok : checkDesubChildren certSigmaS1Tbl h3517_st (A0.setP 0 2) 1 T 6 d3529_tl = true := rfl
private def d3530 : DesubTree := (DG 0 0)
private theorem d3530_ok : checkDesubTree certSigmaS1Tbl h3517_st ((A0.setP 0 2).setS 1 5) d3530 = true := rfl
private def d3529_l5 : List DesubTree := d3530 :: d3529_tl
private theorem d3529_l5_ok : checkDesubChildren certSigmaS1Tbl h3517_st (A0.setP 0 2) 1 T 5 d3529_l5 = true := checkDesubChildren_cons_of d3530_ok d3529_tl_ok
private def d3531 : DesubTree := (DG 0 0)
private theorem d3531_ok : checkDesubTree certSigmaS1Tbl h3517_st ((A0.setP 0 2).setS 1 4) d3531 = true := rfl
private def d3529_l4 : List DesubTree := d3531 :: d3529_l5
private theorem d3529_l4_ok : checkDesubChildren certSigmaS1Tbl h3517_st (A0.setP 0 2) 1 T 4 d3529_l4 = true := checkDesubChildren_cons_of d3531_ok d3529_l5_ok
private def d3532 : DesubTree := (DG 0 0)
private theorem d3532_ok : checkDesubTree certSigmaS1Tbl h3517_st ((A0.setP 0 2).setS 1 3) d3532 = true := rfl
private def d3529_l3 : List DesubTree := d3532 :: d3529_l4
private theorem d3529_l3_ok : checkDesubChildren certSigmaS1Tbl h3517_st (A0.setP 0 2) 1 T 3 d3529_l3 = true := checkDesubChildren_cons_of d3532_ok d3529_l4_ok
private def d3533 : DesubTree := (DG 0 0)
private theorem d3533_ok : checkDesubTree certSigmaS1Tbl h3517_st ((A0.setP 0 2).setS 1 2) d3533 = true := rfl
private def d3529_l2 : List DesubTree := d3533 :: d3529_l3
private theorem d3529_l2_ok : checkDesubChildren certSigmaS1Tbl h3517_st (A0.setP 0 2) 1 T 2 d3529_l2 = true := checkDesubChildren_cons_of d3533_ok d3529_l3_ok
private def d3534 : DesubTree := (DG 0 0)
private theorem d3534_ok : checkDesubTree certSigmaS1Tbl h3517_st ((A0.setP 0 2).setS 1 1) d3534 = true := rfl
private def d3529_l1 : List DesubTree := d3534 :: d3529_l2
private theorem d3529_l1_ok : checkDesubChildren certSigmaS1Tbl h3517_st (A0.setP 0 2) 1 T 1 d3529_l1 = true := checkDesubChildren_cons_of d3534_ok d3529_l2_ok
private def d3535 : DesubTree := (DG 0 0)
private theorem d3535_ok : checkDesubTree certSigmaS1Tbl h3517_st ((A0.setP 0 2).setS 1 0) d3535 = true := rfl
private def d3529_l0 : List DesubTree := d3535 :: d3529_l1
private theorem d3529_l0_ok : checkDesubChildren certSigmaS1Tbl h3517_st (A0.setP 0 2) 1 T 0 d3529_l0 = true := checkDesubChildren_cons_of d3535_ok d3529_l1_ok
private def d3529 : DesubTree := BS 1 d3529_l0
private theorem d3529_ok : checkDesubTree certSigmaS1Tbl h3517_st (A0.setP 0 2) d3529 = true := checkDesubTree_branchS_of rfl d3529_l0_ok
private def d3518_l2 : List DesubTree := d3529 :: d3518_l3
private theorem d3518_l2_ok : checkDesubChildren certSigmaS1Tbl h3517_st A0 0 F 2 d3518_l2 = true := checkDesubChildren_cons_of d3529_ok d3518_l3_ok
private def d3536_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3536_tl_ok : checkDesubChildren certSigmaS1Tbl h3517_st (A0.setP 0 1) 1 T 4 d3536_tl = true := rfl
private def d3537 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3537_ok : checkDesubTree certSigmaS1Tbl h3517_st ((A0.setP 0 1).setS 1 3) d3537 = true := rfl
private def d3536_l3 : List DesubTree := d3537 :: d3536_tl
private theorem d3536_l3_ok : checkDesubChildren certSigmaS1Tbl h3517_st (A0.setP 0 1) 1 T 3 d3536_l3 = true := checkDesubChildren_cons_of d3537_ok d3536_tl_ok
private def d3538 : DesubTree := (DG 0 0)
private theorem d3538_ok : checkDesubTree certSigmaS1Tbl h3517_st ((A0.setP 0 1).setS 1 2) d3538 = true := rfl
private def d3536_l2 : List DesubTree := d3538 :: d3536_l3
private theorem d3536_l2_ok : checkDesubChildren certSigmaS1Tbl h3517_st (A0.setP 0 1) 1 T 2 d3536_l2 = true := checkDesubChildren_cons_of d3538_ok d3536_l3_ok
private def d3539 : DesubTree := (DG 0 0)
private theorem d3539_ok : checkDesubTree certSigmaS1Tbl h3517_st ((A0.setP 0 1).setS 1 1) d3539 = true := rfl
private def d3536_l1 : List DesubTree := d3539 :: d3536_l2
private theorem d3536_l1_ok : checkDesubChildren certSigmaS1Tbl h3517_st (A0.setP 0 1) 1 T 1 d3536_l1 = true := checkDesubChildren_cons_of d3539_ok d3536_l2_ok
private def d3540 : DesubTree := (DG 0 0)
private theorem d3540_ok : checkDesubTree certSigmaS1Tbl h3517_st ((A0.setP 0 1).setS 1 0) d3540 = true := rfl
private def d3536_l0 : List DesubTree := d3540 :: d3536_l1
private theorem d3536_l0_ok : checkDesubChildren certSigmaS1Tbl h3517_st (A0.setP 0 1) 1 T 0 d3536_l0 = true := checkDesubChildren_cons_of d3540_ok d3536_l1_ok
private def d3536 : DesubTree := BS 1 d3536_l0
private theorem d3536_ok : checkDesubTree certSigmaS1Tbl h3517_st (A0.setP 0 1) d3536 = true := checkDesubTree_branchS_of rfl d3536_l0_ok
private def d3518_l1 : List DesubTree := d3536 :: d3518_l2
private theorem d3518_l1_ok : checkDesubChildren certSigmaS1Tbl h3517_st A0 0 F 1 d3518_l1 = true := checkDesubChildren_cons_of d3536_ok d3518_l2_ok
private def d3541 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3541_ok : checkDesubTree certSigmaS1Tbl h3517_st (A0.setP 0 0) d3541 = true := rfl
private def d3518_l0 : List DesubTree := d3541 :: d3518_l1
private theorem d3518_l0_ok : checkDesubChildren certSigmaS1Tbl h3517_st A0 0 F 0 d3518_l0 = true := checkDesubChildren_cons_of d3541_ok d3518_l1_ok
private def d3518 : DesubTree := BP 0 d3518_l0
private theorem d3518_ok : checkDesubTree certSigmaS1Tbl h3517_st A0 d3518 = true := checkDesubTree_branchP_of rfl d3518_l0_ok
private def h3517 : HereWit := HD d3518
private theorem h3517_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,T,F,F,T] h3517 = true := checkHereWit_deadDesub_of (st' := h3517_st) rfl d3518_ok
private def h3543 : HereWit := (HS (SW 550 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h3543_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,T,F,F,T,F] h3543 = true := rfl
private def h3545 : HereWit := (HS (SW 551 0 1 2 0 [2,0,1,3,5,4,6,7,8]))
private theorem h3545_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,T,F,F,T,F,F] h3545 = true := rfl
private def t3546 : ShortTree := PF
private theorem t3546_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,T,F,F,T,F,F,F] t3546 = true := rfl
private def h3548_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,T,F,F,T,F,F,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,F,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,F,F,T]] [] [])] 7)
private def d3549_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d3549_tl_ok : checkDesubChildren certSigmaS1Tbl h3548_st A0 0 F 8 d3549_tl = true := rfl
private def d3550 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3550_ok : checkDesubTree certSigmaS1Tbl h3548_st (A0.setP 0 7) d3550 = true := rfl
private def d3549_l7 : List DesubTree := d3550 :: d3549_tl
private theorem d3549_l7_ok : checkDesubChildren certSigmaS1Tbl h3548_st A0 0 F 7 d3549_l7 = true := checkDesubChildren_cons_of d3550_ok d3549_tl_ok
private def d3551 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3551_ok : checkDesubTree certSigmaS1Tbl h3548_st (A0.setP 0 6) d3551 = true := rfl
private def d3549_l6 : List DesubTree := d3551 :: d3549_l7
private theorem d3549_l6_ok : checkDesubChildren certSigmaS1Tbl h3548_st A0 0 F 6 d3549_l6 = true := checkDesubChildren_cons_of d3551_ok d3549_l7_ok
private def d3552 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3552_ok : checkDesubTree certSigmaS1Tbl h3548_st (A0.setP 0 5) d3552 = true := rfl
private def d3549_l5 : List DesubTree := d3552 :: d3549_l6
private theorem d3549_l5_ok : checkDesubChildren certSigmaS1Tbl h3548_st A0 0 F 5 d3549_l5 = true := checkDesubChildren_cons_of d3552_ok d3549_l6_ok
private def d3553 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d3553_ok : checkDesubTree certSigmaS1Tbl h3548_st (A0.setP 0 4) d3553 = true := rfl
private def d3549_l4 : List DesubTree := d3553 :: d3549_l5
private theorem d3549_l4_ok : checkDesubChildren certSigmaS1Tbl h3548_st A0 0 F 4 d3549_l4 = true := checkDesubChildren_cons_of d3553_ok d3549_l5_ok
private def d3554_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3554_tl_ok : checkDesubChildren certSigmaS1Tbl h3548_st (A0.setP 0 3) 1 T 5 d3554_tl = true := rfl
private def d3555 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3555_ok : checkDesubTree certSigmaS1Tbl h3548_st ((A0.setP 0 3).setS 1 4) d3555 = true := rfl
private def d3554_l4 : List DesubTree := d3555 :: d3554_tl
private theorem d3554_l4_ok : checkDesubChildren certSigmaS1Tbl h3548_st (A0.setP 0 3) 1 T 4 d3554_l4 = true := checkDesubChildren_cons_of d3555_ok d3554_tl_ok
private def d3556 : DesubTree := (DG 0 0)
private theorem d3556_ok : checkDesubTree certSigmaS1Tbl h3548_st ((A0.setP 0 3).setS 1 3) d3556 = true := rfl
private def d3554_l3 : List DesubTree := d3556 :: d3554_l4
private theorem d3554_l3_ok : checkDesubChildren certSigmaS1Tbl h3548_st (A0.setP 0 3) 1 T 3 d3554_l3 = true := checkDesubChildren_cons_of d3556_ok d3554_l4_ok
private def d3557 : DesubTree := (DG 0 0)
private theorem d3557_ok : checkDesubTree certSigmaS1Tbl h3548_st ((A0.setP 0 3).setS 1 2) d3557 = true := rfl
private def d3554_l2 : List DesubTree := d3557 :: d3554_l3
private theorem d3554_l2_ok : checkDesubChildren certSigmaS1Tbl h3548_st (A0.setP 0 3) 1 T 2 d3554_l2 = true := checkDesubChildren_cons_of d3557_ok d3554_l3_ok
private def d3558 : DesubTree := (DG 0 0)
private theorem d3558_ok : checkDesubTree certSigmaS1Tbl h3548_st ((A0.setP 0 3).setS 1 1) d3558 = true := rfl
private def d3554_l1 : List DesubTree := d3558 :: d3554_l2
private theorem d3554_l1_ok : checkDesubChildren certSigmaS1Tbl h3548_st (A0.setP 0 3) 1 T 1 d3554_l1 = true := checkDesubChildren_cons_of d3558_ok d3554_l2_ok
private def d3559 : DesubTree := (DG 0 0)
private theorem d3559_ok : checkDesubTree certSigmaS1Tbl h3548_st ((A0.setP 0 3).setS 1 0) d3559 = true := rfl
private def d3554_l0 : List DesubTree := d3559 :: d3554_l1
private theorem d3554_l0_ok : checkDesubChildren certSigmaS1Tbl h3548_st (A0.setP 0 3) 1 T 0 d3554_l0 = true := checkDesubChildren_cons_of d3559_ok d3554_l1_ok
private def d3554 : DesubTree := BS 1 d3554_l0
private theorem d3554_ok : checkDesubTree certSigmaS1Tbl h3548_st (A0.setP 0 3) d3554 = true := checkDesubTree_branchS_of rfl d3554_l0_ok
private def d3549_l3 : List DesubTree := d3554 :: d3549_l4
private theorem d3549_l3_ok : checkDesubChildren certSigmaS1Tbl h3548_st A0 0 F 3 d3549_l3 = true := checkDesubChildren_cons_of d3554_ok d3549_l4_ok
private def d3560_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d3560_tl_ok : checkDesubChildren certSigmaS1Tbl h3548_st (A0.setP 0 2) 1 T 6 d3560_tl = true := rfl
private def d3561 : DesubTree := (DG 0 0)
private theorem d3561_ok : checkDesubTree certSigmaS1Tbl h3548_st ((A0.setP 0 2).setS 1 5) d3561 = true := rfl
private def d3560_l5 : List DesubTree := d3561 :: d3560_tl
private theorem d3560_l5_ok : checkDesubChildren certSigmaS1Tbl h3548_st (A0.setP 0 2) 1 T 5 d3560_l5 = true := checkDesubChildren_cons_of d3561_ok d3560_tl_ok
private def d3562 : DesubTree := (DG 0 0)
private theorem d3562_ok : checkDesubTree certSigmaS1Tbl h3548_st ((A0.setP 0 2).setS 1 4) d3562 = true := rfl
private def d3560_l4 : List DesubTree := d3562 :: d3560_l5
private theorem d3560_l4_ok : checkDesubChildren certSigmaS1Tbl h3548_st (A0.setP 0 2) 1 T 4 d3560_l4 = true := checkDesubChildren_cons_of d3562_ok d3560_l5_ok
private def d3563 : DesubTree := (DG 0 0)
private theorem d3563_ok : checkDesubTree certSigmaS1Tbl h3548_st ((A0.setP 0 2).setS 1 3) d3563 = true := rfl
private def d3560_l3 : List DesubTree := d3563 :: d3560_l4
private theorem d3560_l3_ok : checkDesubChildren certSigmaS1Tbl h3548_st (A0.setP 0 2) 1 T 3 d3560_l3 = true := checkDesubChildren_cons_of d3563_ok d3560_l4_ok
private def d3564 : DesubTree := (DG 0 0)
private theorem d3564_ok : checkDesubTree certSigmaS1Tbl h3548_st ((A0.setP 0 2).setS 1 2) d3564 = true := rfl
private def d3560_l2 : List DesubTree := d3564 :: d3560_l3
private theorem d3560_l2_ok : checkDesubChildren certSigmaS1Tbl h3548_st (A0.setP 0 2) 1 T 2 d3560_l2 = true := checkDesubChildren_cons_of d3564_ok d3560_l3_ok
private def d3565 : DesubTree := (DG 0 0)
private theorem d3565_ok : checkDesubTree certSigmaS1Tbl h3548_st ((A0.setP 0 2).setS 1 1) d3565 = true := rfl
private def d3560_l1 : List DesubTree := d3565 :: d3560_l2
private theorem d3560_l1_ok : checkDesubChildren certSigmaS1Tbl h3548_st (A0.setP 0 2) 1 T 1 d3560_l1 = true := checkDesubChildren_cons_of d3565_ok d3560_l2_ok
private def d3566 : DesubTree := (DG 0 0)
private theorem d3566_ok : checkDesubTree certSigmaS1Tbl h3548_st ((A0.setP 0 2).setS 1 0) d3566 = true := rfl
private def d3560_l0 : List DesubTree := d3566 :: d3560_l1
private theorem d3560_l0_ok : checkDesubChildren certSigmaS1Tbl h3548_st (A0.setP 0 2) 1 T 0 d3560_l0 = true := checkDesubChildren_cons_of d3566_ok d3560_l1_ok
private def d3560 : DesubTree := BS 1 d3560_l0
private theorem d3560_ok : checkDesubTree certSigmaS1Tbl h3548_st (A0.setP 0 2) d3560 = true := checkDesubTree_branchS_of rfl d3560_l0_ok
private def d3549_l2 : List DesubTree := d3560 :: d3549_l3
private theorem d3549_l2_ok : checkDesubChildren certSigmaS1Tbl h3548_st A0 0 F 2 d3549_l2 = true := checkDesubChildren_cons_of d3560_ok d3549_l3_ok
private def d3567_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3567_tl_ok : checkDesubChildren certSigmaS1Tbl h3548_st (A0.setP 0 1) 1 T 4 d3567_tl = true := rfl
private def d3568 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3568_ok : checkDesubTree certSigmaS1Tbl h3548_st ((A0.setP 0 1).setS 1 3) d3568 = true := rfl
private def d3567_l3 : List DesubTree := d3568 :: d3567_tl
private theorem d3567_l3_ok : checkDesubChildren certSigmaS1Tbl h3548_st (A0.setP 0 1) 1 T 3 d3567_l3 = true := checkDesubChildren_cons_of d3568_ok d3567_tl_ok
private def d3569 : DesubTree := (DG 0 0)
private theorem d3569_ok : checkDesubTree certSigmaS1Tbl h3548_st ((A0.setP 0 1).setS 1 2) d3569 = true := rfl
private def d3567_l2 : List DesubTree := d3569 :: d3567_l3
private theorem d3567_l2_ok : checkDesubChildren certSigmaS1Tbl h3548_st (A0.setP 0 1) 1 T 2 d3567_l2 = true := checkDesubChildren_cons_of d3569_ok d3567_l3_ok
private def d3570 : DesubTree := (DG 0 0)
private theorem d3570_ok : checkDesubTree certSigmaS1Tbl h3548_st ((A0.setP 0 1).setS 1 1) d3570 = true := rfl
private def d3567_l1 : List DesubTree := d3570 :: d3567_l2
private theorem d3567_l1_ok : checkDesubChildren certSigmaS1Tbl h3548_st (A0.setP 0 1) 1 T 1 d3567_l1 = true := checkDesubChildren_cons_of d3570_ok d3567_l2_ok
private def d3571 : DesubTree := (DG 0 0)
private theorem d3571_ok : checkDesubTree certSigmaS1Tbl h3548_st ((A0.setP 0 1).setS 1 0) d3571 = true := rfl
private def d3567_l0 : List DesubTree := d3571 :: d3567_l1
private theorem d3567_l0_ok : checkDesubChildren certSigmaS1Tbl h3548_st (A0.setP 0 1) 1 T 0 d3567_l0 = true := checkDesubChildren_cons_of d3571_ok d3567_l1_ok
private def d3567 : DesubTree := BS 1 d3567_l0
private theorem d3567_ok : checkDesubTree certSigmaS1Tbl h3548_st (A0.setP 0 1) d3567 = true := checkDesubTree_branchS_of rfl d3567_l0_ok
private def d3549_l1 : List DesubTree := d3567 :: d3549_l2
private theorem d3549_l1_ok : checkDesubChildren certSigmaS1Tbl h3548_st A0 0 F 1 d3549_l1 = true := checkDesubChildren_cons_of d3567_ok d3549_l2_ok
private def d3572 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3572_ok : checkDesubTree certSigmaS1Tbl h3548_st (A0.setP 0 0) d3572 = true := rfl
private def d3549_l0 : List DesubTree := d3572 :: d3549_l1
private theorem d3549_l0_ok : checkDesubChildren certSigmaS1Tbl h3548_st A0 0 F 0 d3549_l0 = true := checkDesubChildren_cons_of d3572_ok d3549_l1_ok
private def d3549 : DesubTree := BP 0 d3549_l0
private theorem d3549_ok : checkDesubTree certSigmaS1Tbl h3548_st A0 d3549 = true := checkDesubTree_branchP_of rfl d3549_l0_ok
private def h3548 : HereWit := HD d3549
private theorem h3548_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,T,F,F,T,F,F,T] h3548 = true := checkHereWit_deadDesub_of (st' := h3548_st) rfl d3549_ok
private def h3574_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,T,F,F,T,F,F,T,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,F,F,T,F]] [] [])] 7)
private def d3575_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d3575_tl_ok : checkDesubChildren certSigmaS1Tbl h3574_st A0 0 F 8 d3575_tl = true := rfl
private def d3576 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3576_ok : checkDesubTree certSigmaS1Tbl h3574_st (A0.setP 0 7) d3576 = true := rfl
private def d3575_l7 : List DesubTree := d3576 :: d3575_tl
private theorem d3575_l7_ok : checkDesubChildren certSigmaS1Tbl h3574_st A0 0 F 7 d3575_l7 = true := checkDesubChildren_cons_of d3576_ok d3575_tl_ok
private def d3577 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3577_ok : checkDesubTree certSigmaS1Tbl h3574_st (A0.setP 0 6) d3577 = true := rfl
private def d3575_l6 : List DesubTree := d3577 :: d3575_l7
private theorem d3575_l6_ok : checkDesubChildren certSigmaS1Tbl h3574_st A0 0 F 6 d3575_l6 = true := checkDesubChildren_cons_of d3577_ok d3575_l7_ok
private def d3578 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3578_ok : checkDesubTree certSigmaS1Tbl h3574_st (A0.setP 0 5) d3578 = true := rfl
private def d3575_l5 : List DesubTree := d3578 :: d3575_l6
private theorem d3575_l5_ok : checkDesubChildren certSigmaS1Tbl h3574_st A0 0 F 5 d3575_l5 = true := checkDesubChildren_cons_of d3578_ok d3575_l6_ok
private def d3579 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d3579_ok : checkDesubTree certSigmaS1Tbl h3574_st (A0.setP 0 4) d3579 = true := rfl
private def d3575_l4 : List DesubTree := d3579 :: d3575_l5
private theorem d3575_l4_ok : checkDesubChildren certSigmaS1Tbl h3574_st A0 0 F 4 d3575_l4 = true := checkDesubChildren_cons_of d3579_ok d3575_l5_ok
private def d3580_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3580_tl_ok : checkDesubChildren certSigmaS1Tbl h3574_st (A0.setP 0 3) 1 T 5 d3580_tl = true := rfl
private def d3581 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3581_ok : checkDesubTree certSigmaS1Tbl h3574_st ((A0.setP 0 3).setS 1 4) d3581 = true := rfl
private def d3580_l4 : List DesubTree := d3581 :: d3580_tl
private theorem d3580_l4_ok : checkDesubChildren certSigmaS1Tbl h3574_st (A0.setP 0 3) 1 T 4 d3580_l4 = true := checkDesubChildren_cons_of d3581_ok d3580_tl_ok
private def d3582 : DesubTree := (DG 0 0)
private theorem d3582_ok : checkDesubTree certSigmaS1Tbl h3574_st ((A0.setP 0 3).setS 1 3) d3582 = true := rfl
private def d3580_l3 : List DesubTree := d3582 :: d3580_l4
private theorem d3580_l3_ok : checkDesubChildren certSigmaS1Tbl h3574_st (A0.setP 0 3) 1 T 3 d3580_l3 = true := checkDesubChildren_cons_of d3582_ok d3580_l4_ok
private def d3583 : DesubTree := (DG 0 0)
private theorem d3583_ok : checkDesubTree certSigmaS1Tbl h3574_st ((A0.setP 0 3).setS 1 2) d3583 = true := rfl
private def d3580_l2 : List DesubTree := d3583 :: d3580_l3
private theorem d3580_l2_ok : checkDesubChildren certSigmaS1Tbl h3574_st (A0.setP 0 3) 1 T 2 d3580_l2 = true := checkDesubChildren_cons_of d3583_ok d3580_l3_ok
private def d3584 : DesubTree := (DG 0 0)
private theorem d3584_ok : checkDesubTree certSigmaS1Tbl h3574_st ((A0.setP 0 3).setS 1 1) d3584 = true := rfl
private def d3580_l1 : List DesubTree := d3584 :: d3580_l2
private theorem d3580_l1_ok : checkDesubChildren certSigmaS1Tbl h3574_st (A0.setP 0 3) 1 T 1 d3580_l1 = true := checkDesubChildren_cons_of d3584_ok d3580_l2_ok
private def d3585 : DesubTree := (DG 0 0)
private theorem d3585_ok : checkDesubTree certSigmaS1Tbl h3574_st ((A0.setP 0 3).setS 1 0) d3585 = true := rfl
private def d3580_l0 : List DesubTree := d3585 :: d3580_l1
private theorem d3580_l0_ok : checkDesubChildren certSigmaS1Tbl h3574_st (A0.setP 0 3) 1 T 0 d3580_l0 = true := checkDesubChildren_cons_of d3585_ok d3580_l1_ok
private def d3580 : DesubTree := BS 1 d3580_l0
private theorem d3580_ok : checkDesubTree certSigmaS1Tbl h3574_st (A0.setP 0 3) d3580 = true := checkDesubTree_branchS_of rfl d3580_l0_ok
private def d3575_l3 : List DesubTree := d3580 :: d3575_l4
private theorem d3575_l3_ok : checkDesubChildren certSigmaS1Tbl h3574_st A0 0 F 3 d3575_l3 = true := checkDesubChildren_cons_of d3580_ok d3575_l4_ok
private def d3586_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d3586_tl_ok : checkDesubChildren certSigmaS1Tbl h3574_st (A0.setP 0 2) 1 T 6 d3586_tl = true := rfl
private def d3587 : DesubTree := (DG 0 0)
private theorem d3587_ok : checkDesubTree certSigmaS1Tbl h3574_st ((A0.setP 0 2).setS 1 5) d3587 = true := rfl
private def d3586_l5 : List DesubTree := d3587 :: d3586_tl
private theorem d3586_l5_ok : checkDesubChildren certSigmaS1Tbl h3574_st (A0.setP 0 2) 1 T 5 d3586_l5 = true := checkDesubChildren_cons_of d3587_ok d3586_tl_ok
private def d3588 : DesubTree := (DG 0 0)
private theorem d3588_ok : checkDesubTree certSigmaS1Tbl h3574_st ((A0.setP 0 2).setS 1 4) d3588 = true := rfl
private def d3586_l4 : List DesubTree := d3588 :: d3586_l5
private theorem d3586_l4_ok : checkDesubChildren certSigmaS1Tbl h3574_st (A0.setP 0 2) 1 T 4 d3586_l4 = true := checkDesubChildren_cons_of d3588_ok d3586_l5_ok
private def d3589 : DesubTree := (DG 0 0)
private theorem d3589_ok : checkDesubTree certSigmaS1Tbl h3574_st ((A0.setP 0 2).setS 1 3) d3589 = true := rfl
private def d3586_l3 : List DesubTree := d3589 :: d3586_l4
private theorem d3586_l3_ok : checkDesubChildren certSigmaS1Tbl h3574_st (A0.setP 0 2) 1 T 3 d3586_l3 = true := checkDesubChildren_cons_of d3589_ok d3586_l4_ok
private def d3590 : DesubTree := (DG 0 0)
private theorem d3590_ok : checkDesubTree certSigmaS1Tbl h3574_st ((A0.setP 0 2).setS 1 2) d3590 = true := rfl
private def d3586_l2 : List DesubTree := d3590 :: d3586_l3
private theorem d3586_l2_ok : checkDesubChildren certSigmaS1Tbl h3574_st (A0.setP 0 2) 1 T 2 d3586_l2 = true := checkDesubChildren_cons_of d3590_ok d3586_l3_ok
private def d3591 : DesubTree := (DG 0 0)
private theorem d3591_ok : checkDesubTree certSigmaS1Tbl h3574_st ((A0.setP 0 2).setS 1 1) d3591 = true := rfl
private def d3586_l1 : List DesubTree := d3591 :: d3586_l2
private theorem d3586_l1_ok : checkDesubChildren certSigmaS1Tbl h3574_st (A0.setP 0 2) 1 T 1 d3586_l1 = true := checkDesubChildren_cons_of d3591_ok d3586_l2_ok
private def d3592 : DesubTree := (DG 0 0)
private theorem d3592_ok : checkDesubTree certSigmaS1Tbl h3574_st ((A0.setP 0 2).setS 1 0) d3592 = true := rfl
private def d3586_l0 : List DesubTree := d3592 :: d3586_l1
private theorem d3586_l0_ok : checkDesubChildren certSigmaS1Tbl h3574_st (A0.setP 0 2) 1 T 0 d3586_l0 = true := checkDesubChildren_cons_of d3592_ok d3586_l1_ok
private def d3586 : DesubTree := BS 1 d3586_l0
private theorem d3586_ok : checkDesubTree certSigmaS1Tbl h3574_st (A0.setP 0 2) d3586 = true := checkDesubTree_branchS_of rfl d3586_l0_ok
private def d3575_l2 : List DesubTree := d3586 :: d3575_l3
private theorem d3575_l2_ok : checkDesubChildren certSigmaS1Tbl h3574_st A0 0 F 2 d3575_l2 = true := checkDesubChildren_cons_of d3586_ok d3575_l3_ok
private def d3593_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3593_tl_ok : checkDesubChildren certSigmaS1Tbl h3574_st (A0.setP 0 1) 1 T 4 d3593_tl = true := rfl
private def d3594 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3594_ok : checkDesubTree certSigmaS1Tbl h3574_st ((A0.setP 0 1).setS 1 3) d3594 = true := rfl
private def d3593_l3 : List DesubTree := d3594 :: d3593_tl
private theorem d3593_l3_ok : checkDesubChildren certSigmaS1Tbl h3574_st (A0.setP 0 1) 1 T 3 d3593_l3 = true := checkDesubChildren_cons_of d3594_ok d3593_tl_ok
private def d3595 : DesubTree := (DG 0 0)
private theorem d3595_ok : checkDesubTree certSigmaS1Tbl h3574_st ((A0.setP 0 1).setS 1 2) d3595 = true := rfl
private def d3593_l2 : List DesubTree := d3595 :: d3593_l3
private theorem d3593_l2_ok : checkDesubChildren certSigmaS1Tbl h3574_st (A0.setP 0 1) 1 T 2 d3593_l2 = true := checkDesubChildren_cons_of d3595_ok d3593_l3_ok
private def d3596 : DesubTree := (DG 0 0)
private theorem d3596_ok : checkDesubTree certSigmaS1Tbl h3574_st ((A0.setP 0 1).setS 1 1) d3596 = true := rfl
private def d3593_l1 : List DesubTree := d3596 :: d3593_l2
private theorem d3593_l1_ok : checkDesubChildren certSigmaS1Tbl h3574_st (A0.setP 0 1) 1 T 1 d3593_l1 = true := checkDesubChildren_cons_of d3596_ok d3593_l2_ok
private def d3597 : DesubTree := (DG 0 0)
private theorem d3597_ok : checkDesubTree certSigmaS1Tbl h3574_st ((A0.setP 0 1).setS 1 0) d3597 = true := rfl
private def d3593_l0 : List DesubTree := d3597 :: d3593_l1
private theorem d3593_l0_ok : checkDesubChildren certSigmaS1Tbl h3574_st (A0.setP 0 1) 1 T 0 d3593_l0 = true := checkDesubChildren_cons_of d3597_ok d3593_l1_ok
private def d3593 : DesubTree := BS 1 d3593_l0
private theorem d3593_ok : checkDesubTree certSigmaS1Tbl h3574_st (A0.setP 0 1) d3593 = true := checkDesubTree_branchS_of rfl d3593_l0_ok
private def d3575_l1 : List DesubTree := d3593 :: d3575_l2
private theorem d3575_l1_ok : checkDesubChildren certSigmaS1Tbl h3574_st A0 0 F 1 d3575_l1 = true := checkDesubChildren_cons_of d3593_ok d3575_l2_ok
private def d3598 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3598_ok : checkDesubTree certSigmaS1Tbl h3574_st (A0.setP 0 0) d3598 = true := rfl
private def d3575_l0 : List DesubTree := d3598 :: d3575_l1
private theorem d3575_l0_ok : checkDesubChildren certSigmaS1Tbl h3574_st A0 0 F 0 d3575_l0 = true := checkDesubChildren_cons_of d3598_ok d3575_l1_ok
private def d3575 : DesubTree := BP 0 d3575_l0
private theorem d3575_ok : checkDesubTree certSigmaS1Tbl h3574_st A0 d3575 = true := checkDesubTree_branchP_of rfl d3575_l0_ok
private def h3574 : HereWit := HD d3575
private theorem h3574_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,T,F,F,T,F,F,T,F] h3574 = true := checkHereWit_deadDesub_of (st' := h3574_st) rfl d3575_ok
private def t3599 : ShortTree := PF
private theorem t3599_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,T,F,F,T,F,F,T,F,F] t3599 = true := rfl
private def h3601_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,F,F,T,F,T]] [] [])] 7)
private def d3602_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d3602_tl_ok : checkDesubChildren certSigmaS1Tbl h3601_st A0 0 F 8 d3602_tl = true := rfl
private def d3603 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3603_ok : checkDesubTree certSigmaS1Tbl h3601_st (A0.setP 0 7) d3603 = true := rfl
private def d3602_l7 : List DesubTree := d3603 :: d3602_tl
private theorem d3602_l7_ok : checkDesubChildren certSigmaS1Tbl h3601_st A0 0 F 7 d3602_l7 = true := checkDesubChildren_cons_of d3603_ok d3602_tl_ok
private def d3604 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3604_ok : checkDesubTree certSigmaS1Tbl h3601_st (A0.setP 0 6) d3604 = true := rfl
private def d3602_l6 : List DesubTree := d3604 :: d3602_l7
private theorem d3602_l6_ok : checkDesubChildren certSigmaS1Tbl h3601_st A0 0 F 6 d3602_l6 = true := checkDesubChildren_cons_of d3604_ok d3602_l7_ok
private def d3605 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3605_ok : checkDesubTree certSigmaS1Tbl h3601_st (A0.setP 0 5) d3605 = true := rfl
private def d3602_l5 : List DesubTree := d3605 :: d3602_l6
private theorem d3602_l5_ok : checkDesubChildren certSigmaS1Tbl h3601_st A0 0 F 5 d3602_l5 = true := checkDesubChildren_cons_of d3605_ok d3602_l6_ok
private def d3606 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d3606_ok : checkDesubTree certSigmaS1Tbl h3601_st (A0.setP 0 4) d3606 = true := rfl
private def d3602_l4 : List DesubTree := d3606 :: d3602_l5
private theorem d3602_l4_ok : checkDesubChildren certSigmaS1Tbl h3601_st A0 0 F 4 d3602_l4 = true := checkDesubChildren_cons_of d3606_ok d3602_l5_ok
private def d3607_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3607_tl_ok : checkDesubChildren certSigmaS1Tbl h3601_st (A0.setP 0 3) 1 T 5 d3607_tl = true := rfl
private def d3608 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3608_ok : checkDesubTree certSigmaS1Tbl h3601_st ((A0.setP 0 3).setS 1 4) d3608 = true := rfl
private def d3607_l4 : List DesubTree := d3608 :: d3607_tl
private theorem d3607_l4_ok : checkDesubChildren certSigmaS1Tbl h3601_st (A0.setP 0 3) 1 T 4 d3607_l4 = true := checkDesubChildren_cons_of d3608_ok d3607_tl_ok
private def d3609 : DesubTree := (DG 0 0)
private theorem d3609_ok : checkDesubTree certSigmaS1Tbl h3601_st ((A0.setP 0 3).setS 1 3) d3609 = true := rfl
private def d3607_l3 : List DesubTree := d3609 :: d3607_l4
private theorem d3607_l3_ok : checkDesubChildren certSigmaS1Tbl h3601_st (A0.setP 0 3) 1 T 3 d3607_l3 = true := checkDesubChildren_cons_of d3609_ok d3607_l4_ok
private def d3610 : DesubTree := (DG 0 0)
private theorem d3610_ok : checkDesubTree certSigmaS1Tbl h3601_st ((A0.setP 0 3).setS 1 2) d3610 = true := rfl
private def d3607_l2 : List DesubTree := d3610 :: d3607_l3
private theorem d3607_l2_ok : checkDesubChildren certSigmaS1Tbl h3601_st (A0.setP 0 3) 1 T 2 d3607_l2 = true := checkDesubChildren_cons_of d3610_ok d3607_l3_ok
private def d3611 : DesubTree := (DG 0 0)
private theorem d3611_ok : checkDesubTree certSigmaS1Tbl h3601_st ((A0.setP 0 3).setS 1 1) d3611 = true := rfl
private def d3607_l1 : List DesubTree := d3611 :: d3607_l2
private theorem d3607_l1_ok : checkDesubChildren certSigmaS1Tbl h3601_st (A0.setP 0 3) 1 T 1 d3607_l1 = true := checkDesubChildren_cons_of d3611_ok d3607_l2_ok
private def d3612 : DesubTree := (DG 0 0)
private theorem d3612_ok : checkDesubTree certSigmaS1Tbl h3601_st ((A0.setP 0 3).setS 1 0) d3612 = true := rfl
private def d3607_l0 : List DesubTree := d3612 :: d3607_l1
private theorem d3607_l0_ok : checkDesubChildren certSigmaS1Tbl h3601_st (A0.setP 0 3) 1 T 0 d3607_l0 = true := checkDesubChildren_cons_of d3612_ok d3607_l1_ok
private def d3607 : DesubTree := BS 1 d3607_l0
private theorem d3607_ok : checkDesubTree certSigmaS1Tbl h3601_st (A0.setP 0 3) d3607 = true := checkDesubTree_branchS_of rfl d3607_l0_ok
private def d3602_l3 : List DesubTree := d3607 :: d3602_l4
private theorem d3602_l3_ok : checkDesubChildren certSigmaS1Tbl h3601_st A0 0 F 3 d3602_l3 = true := checkDesubChildren_cons_of d3607_ok d3602_l4_ok
private def d3613_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d3613_tl_ok : checkDesubChildren certSigmaS1Tbl h3601_st (A0.setP 0 2) 1 T 6 d3613_tl = true := rfl
private def d3614 : DesubTree := (DG 0 0)
private theorem d3614_ok : checkDesubTree certSigmaS1Tbl h3601_st ((A0.setP 0 2).setS 1 5) d3614 = true := rfl
private def d3613_l5 : List DesubTree := d3614 :: d3613_tl
private theorem d3613_l5_ok : checkDesubChildren certSigmaS1Tbl h3601_st (A0.setP 0 2) 1 T 5 d3613_l5 = true := checkDesubChildren_cons_of d3614_ok d3613_tl_ok
private def d3615 : DesubTree := (DG 0 0)
private theorem d3615_ok : checkDesubTree certSigmaS1Tbl h3601_st ((A0.setP 0 2).setS 1 4) d3615 = true := rfl
private def d3613_l4 : List DesubTree := d3615 :: d3613_l5
private theorem d3613_l4_ok : checkDesubChildren certSigmaS1Tbl h3601_st (A0.setP 0 2) 1 T 4 d3613_l4 = true := checkDesubChildren_cons_of d3615_ok d3613_l5_ok
private def d3616 : DesubTree := (DG 0 0)
private theorem d3616_ok : checkDesubTree certSigmaS1Tbl h3601_st ((A0.setP 0 2).setS 1 3) d3616 = true := rfl
private def d3613_l3 : List DesubTree := d3616 :: d3613_l4
private theorem d3613_l3_ok : checkDesubChildren certSigmaS1Tbl h3601_st (A0.setP 0 2) 1 T 3 d3613_l3 = true := checkDesubChildren_cons_of d3616_ok d3613_l4_ok
private def d3617 : DesubTree := (DG 0 0)
private theorem d3617_ok : checkDesubTree certSigmaS1Tbl h3601_st ((A0.setP 0 2).setS 1 2) d3617 = true := rfl
private def d3613_l2 : List DesubTree := d3617 :: d3613_l3
private theorem d3613_l2_ok : checkDesubChildren certSigmaS1Tbl h3601_st (A0.setP 0 2) 1 T 2 d3613_l2 = true := checkDesubChildren_cons_of d3617_ok d3613_l3_ok
private def d3618 : DesubTree := (DG 0 0)
private theorem d3618_ok : checkDesubTree certSigmaS1Tbl h3601_st ((A0.setP 0 2).setS 1 1) d3618 = true := rfl
private def d3613_l1 : List DesubTree := d3618 :: d3613_l2
private theorem d3613_l1_ok : checkDesubChildren certSigmaS1Tbl h3601_st (A0.setP 0 2) 1 T 1 d3613_l1 = true := checkDesubChildren_cons_of d3618_ok d3613_l2_ok
private def d3619 : DesubTree := (DG 0 0)
private theorem d3619_ok : checkDesubTree certSigmaS1Tbl h3601_st ((A0.setP 0 2).setS 1 0) d3619 = true := rfl
private def d3613_l0 : List DesubTree := d3619 :: d3613_l1
private theorem d3613_l0_ok : checkDesubChildren certSigmaS1Tbl h3601_st (A0.setP 0 2) 1 T 0 d3613_l0 = true := checkDesubChildren_cons_of d3619_ok d3613_l1_ok
private def d3613 : DesubTree := BS 1 d3613_l0
private theorem d3613_ok : checkDesubTree certSigmaS1Tbl h3601_st (A0.setP 0 2) d3613 = true := checkDesubTree_branchS_of rfl d3613_l0_ok
private def d3602_l2 : List DesubTree := d3613 :: d3602_l3
private theorem d3602_l2_ok : checkDesubChildren certSigmaS1Tbl h3601_st A0 0 F 2 d3602_l2 = true := checkDesubChildren_cons_of d3613_ok d3602_l3_ok
private def d3620_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3620_tl_ok : checkDesubChildren certSigmaS1Tbl h3601_st (A0.setP 0 1) 1 T 4 d3620_tl = true := rfl
private def d3621 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3621_ok : checkDesubTree certSigmaS1Tbl h3601_st ((A0.setP 0 1).setS 1 3) d3621 = true := rfl
private def d3620_l3 : List DesubTree := d3621 :: d3620_tl
private theorem d3620_l3_ok : checkDesubChildren certSigmaS1Tbl h3601_st (A0.setP 0 1) 1 T 3 d3620_l3 = true := checkDesubChildren_cons_of d3621_ok d3620_tl_ok
private def d3622 : DesubTree := (DG 0 0)
private theorem d3622_ok : checkDesubTree certSigmaS1Tbl h3601_st ((A0.setP 0 1).setS 1 2) d3622 = true := rfl
private def d3620_l2 : List DesubTree := d3622 :: d3620_l3
private theorem d3620_l2_ok : checkDesubChildren certSigmaS1Tbl h3601_st (A0.setP 0 1) 1 T 2 d3620_l2 = true := checkDesubChildren_cons_of d3622_ok d3620_l3_ok
private def d3623 : DesubTree := (DG 0 0)
private theorem d3623_ok : checkDesubTree certSigmaS1Tbl h3601_st ((A0.setP 0 1).setS 1 1) d3623 = true := rfl
private def d3620_l1 : List DesubTree := d3623 :: d3620_l2
private theorem d3620_l1_ok : checkDesubChildren certSigmaS1Tbl h3601_st (A0.setP 0 1) 1 T 1 d3620_l1 = true := checkDesubChildren_cons_of d3623_ok d3620_l2_ok
private def d3624 : DesubTree := (DG 0 0)
private theorem d3624_ok : checkDesubTree certSigmaS1Tbl h3601_st ((A0.setP 0 1).setS 1 0) d3624 = true := rfl
private def d3620_l0 : List DesubTree := d3624 :: d3620_l1
private theorem d3620_l0_ok : checkDesubChildren certSigmaS1Tbl h3601_st (A0.setP 0 1) 1 T 0 d3620_l0 = true := checkDesubChildren_cons_of d3624_ok d3620_l1_ok
private def d3620 : DesubTree := BS 1 d3620_l0
private theorem d3620_ok : checkDesubTree certSigmaS1Tbl h3601_st (A0.setP 0 1) d3620 = true := checkDesubTree_branchS_of rfl d3620_l0_ok
private def d3602_l1 : List DesubTree := d3620 :: d3602_l2
private theorem d3602_l1_ok : checkDesubChildren certSigmaS1Tbl h3601_st A0 0 F 1 d3602_l1 = true := checkDesubChildren_cons_of d3620_ok d3602_l2_ok
private def d3625 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3625_ok : checkDesubTree certSigmaS1Tbl h3601_st (A0.setP 0 0) d3625 = true := rfl
private def d3602_l0 : List DesubTree := d3625 :: d3602_l1
private theorem d3602_l0_ok : checkDesubChildren certSigmaS1Tbl h3601_st A0 0 F 0 d3602_l0 = true := checkDesubChildren_cons_of d3625_ok d3602_l1_ok
private def d3602 : DesubTree := BP 0 d3602_l0
private theorem d3602_ok : checkDesubTree certSigmaS1Tbl h3601_st A0 d3602 = true := checkDesubTree_branchP_of rfl d3602_l0_ok
private def h3601 : HereWit := HD d3602
private theorem h3601_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,T,F,F,T,F,F,T,F,T] h3601 = true := checkHereWit_deadDesub_of (st' := h3601_st) rfl d3602_ok
private def t3626 : ShortTree := PF
private theorem t3626_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,T,F,F,T,F,F,T,F,T,F] t3626 = true := rfl
private def h3628_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,F,F,T,F,T,T]] [] [])] 7)
private def d3629_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d3629_tl_ok : checkDesubChildren certSigmaS1Tbl h3628_st A0 0 F 8 d3629_tl = true := rfl
private def d3630 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3630_ok : checkDesubTree certSigmaS1Tbl h3628_st (A0.setP 0 7) d3630 = true := rfl
private def d3629_l7 : List DesubTree := d3630 :: d3629_tl
private theorem d3629_l7_ok : checkDesubChildren certSigmaS1Tbl h3628_st A0 0 F 7 d3629_l7 = true := checkDesubChildren_cons_of d3630_ok d3629_tl_ok
private def d3631 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3631_ok : checkDesubTree certSigmaS1Tbl h3628_st (A0.setP 0 6) d3631 = true := rfl
private def d3629_l6 : List DesubTree := d3631 :: d3629_l7
private theorem d3629_l6_ok : checkDesubChildren certSigmaS1Tbl h3628_st A0 0 F 6 d3629_l6 = true := checkDesubChildren_cons_of d3631_ok d3629_l7_ok
private def d3632 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3632_ok : checkDesubTree certSigmaS1Tbl h3628_st (A0.setP 0 5) d3632 = true := rfl
private def d3629_l5 : List DesubTree := d3632 :: d3629_l6
private theorem d3629_l5_ok : checkDesubChildren certSigmaS1Tbl h3628_st A0 0 F 5 d3629_l5 = true := checkDesubChildren_cons_of d3632_ok d3629_l6_ok
private def d3633 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d3633_ok : checkDesubTree certSigmaS1Tbl h3628_st (A0.setP 0 4) d3633 = true := rfl
private def d3629_l4 : List DesubTree := d3633 :: d3629_l5
private theorem d3629_l4_ok : checkDesubChildren certSigmaS1Tbl h3628_st A0 0 F 4 d3629_l4 = true := checkDesubChildren_cons_of d3633_ok d3629_l5_ok
private def d3634_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3634_tl_ok : checkDesubChildren certSigmaS1Tbl h3628_st (A0.setP 0 3) 1 T 5 d3634_tl = true := rfl
private def d3635 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3635_ok : checkDesubTree certSigmaS1Tbl h3628_st ((A0.setP 0 3).setS 1 4) d3635 = true := rfl
private def d3634_l4 : List DesubTree := d3635 :: d3634_tl
private theorem d3634_l4_ok : checkDesubChildren certSigmaS1Tbl h3628_st (A0.setP 0 3) 1 T 4 d3634_l4 = true := checkDesubChildren_cons_of d3635_ok d3634_tl_ok
private def d3636 : DesubTree := (DG 0 0)
private theorem d3636_ok : checkDesubTree certSigmaS1Tbl h3628_st ((A0.setP 0 3).setS 1 3) d3636 = true := rfl
private def d3634_l3 : List DesubTree := d3636 :: d3634_l4
private theorem d3634_l3_ok : checkDesubChildren certSigmaS1Tbl h3628_st (A0.setP 0 3) 1 T 3 d3634_l3 = true := checkDesubChildren_cons_of d3636_ok d3634_l4_ok
private def d3637 : DesubTree := (DG 0 0)
private theorem d3637_ok : checkDesubTree certSigmaS1Tbl h3628_st ((A0.setP 0 3).setS 1 2) d3637 = true := rfl
private def d3634_l2 : List DesubTree := d3637 :: d3634_l3
private theorem d3634_l2_ok : checkDesubChildren certSigmaS1Tbl h3628_st (A0.setP 0 3) 1 T 2 d3634_l2 = true := checkDesubChildren_cons_of d3637_ok d3634_l3_ok
private def d3638 : DesubTree := (DG 0 0)
private theorem d3638_ok : checkDesubTree certSigmaS1Tbl h3628_st ((A0.setP 0 3).setS 1 1) d3638 = true := rfl
private def d3634_l1 : List DesubTree := d3638 :: d3634_l2
private theorem d3634_l1_ok : checkDesubChildren certSigmaS1Tbl h3628_st (A0.setP 0 3) 1 T 1 d3634_l1 = true := checkDesubChildren_cons_of d3638_ok d3634_l2_ok
private def d3639 : DesubTree := (DG 0 0)
private theorem d3639_ok : checkDesubTree certSigmaS1Tbl h3628_st ((A0.setP 0 3).setS 1 0) d3639 = true := rfl
private def d3634_l0 : List DesubTree := d3639 :: d3634_l1
private theorem d3634_l0_ok : checkDesubChildren certSigmaS1Tbl h3628_st (A0.setP 0 3) 1 T 0 d3634_l0 = true := checkDesubChildren_cons_of d3639_ok d3634_l1_ok
private def d3634 : DesubTree := BS 1 d3634_l0
private theorem d3634_ok : checkDesubTree certSigmaS1Tbl h3628_st (A0.setP 0 3) d3634 = true := checkDesubTree_branchS_of rfl d3634_l0_ok
private def d3629_l3 : List DesubTree := d3634 :: d3629_l4
private theorem d3629_l3_ok : checkDesubChildren certSigmaS1Tbl h3628_st A0 0 F 3 d3629_l3 = true := checkDesubChildren_cons_of d3634_ok d3629_l4_ok
private def d3640_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d3640_tl_ok : checkDesubChildren certSigmaS1Tbl h3628_st (A0.setP 0 2) 1 T 6 d3640_tl = true := rfl
private def d3641 : DesubTree := (DG 0 0)
private theorem d3641_ok : checkDesubTree certSigmaS1Tbl h3628_st ((A0.setP 0 2).setS 1 5) d3641 = true := rfl
private def d3640_l5 : List DesubTree := d3641 :: d3640_tl
private theorem d3640_l5_ok : checkDesubChildren certSigmaS1Tbl h3628_st (A0.setP 0 2) 1 T 5 d3640_l5 = true := checkDesubChildren_cons_of d3641_ok d3640_tl_ok
private def d3642 : DesubTree := (DG 0 0)
private theorem d3642_ok : checkDesubTree certSigmaS1Tbl h3628_st ((A0.setP 0 2).setS 1 4) d3642 = true := rfl
private def d3640_l4 : List DesubTree := d3642 :: d3640_l5
private theorem d3640_l4_ok : checkDesubChildren certSigmaS1Tbl h3628_st (A0.setP 0 2) 1 T 4 d3640_l4 = true := checkDesubChildren_cons_of d3642_ok d3640_l5_ok
private def d3643 : DesubTree := (DG 0 0)
private theorem d3643_ok : checkDesubTree certSigmaS1Tbl h3628_st ((A0.setP 0 2).setS 1 3) d3643 = true := rfl
private def d3640_l3 : List DesubTree := d3643 :: d3640_l4
private theorem d3640_l3_ok : checkDesubChildren certSigmaS1Tbl h3628_st (A0.setP 0 2) 1 T 3 d3640_l3 = true := checkDesubChildren_cons_of d3643_ok d3640_l4_ok
private def d3644 : DesubTree := (DG 0 0)
private theorem d3644_ok : checkDesubTree certSigmaS1Tbl h3628_st ((A0.setP 0 2).setS 1 2) d3644 = true := rfl
private def d3640_l2 : List DesubTree := d3644 :: d3640_l3
private theorem d3640_l2_ok : checkDesubChildren certSigmaS1Tbl h3628_st (A0.setP 0 2) 1 T 2 d3640_l2 = true := checkDesubChildren_cons_of d3644_ok d3640_l3_ok
private def d3645 : DesubTree := (DG 0 0)
private theorem d3645_ok : checkDesubTree certSigmaS1Tbl h3628_st ((A0.setP 0 2).setS 1 1) d3645 = true := rfl
private def d3640_l1 : List DesubTree := d3645 :: d3640_l2
private theorem d3640_l1_ok : checkDesubChildren certSigmaS1Tbl h3628_st (A0.setP 0 2) 1 T 1 d3640_l1 = true := checkDesubChildren_cons_of d3645_ok d3640_l2_ok
private def d3646 : DesubTree := (DG 0 0)
private theorem d3646_ok : checkDesubTree certSigmaS1Tbl h3628_st ((A0.setP 0 2).setS 1 0) d3646 = true := rfl
private def d3640_l0 : List DesubTree := d3646 :: d3640_l1
private theorem d3640_l0_ok : checkDesubChildren certSigmaS1Tbl h3628_st (A0.setP 0 2) 1 T 0 d3640_l0 = true := checkDesubChildren_cons_of d3646_ok d3640_l1_ok
private def d3640 : DesubTree := BS 1 d3640_l0
private theorem d3640_ok : checkDesubTree certSigmaS1Tbl h3628_st (A0.setP 0 2) d3640 = true := checkDesubTree_branchS_of rfl d3640_l0_ok
private def d3629_l2 : List DesubTree := d3640 :: d3629_l3
private theorem d3629_l2_ok : checkDesubChildren certSigmaS1Tbl h3628_st A0 0 F 2 d3629_l2 = true := checkDesubChildren_cons_of d3640_ok d3629_l3_ok
private def d3647_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3647_tl_ok : checkDesubChildren certSigmaS1Tbl h3628_st (A0.setP 0 1) 1 T 4 d3647_tl = true := rfl
private def d3648 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3648_ok : checkDesubTree certSigmaS1Tbl h3628_st ((A0.setP 0 1).setS 1 3) d3648 = true := rfl
private def d3647_l3 : List DesubTree := d3648 :: d3647_tl
private theorem d3647_l3_ok : checkDesubChildren certSigmaS1Tbl h3628_st (A0.setP 0 1) 1 T 3 d3647_l3 = true := checkDesubChildren_cons_of d3648_ok d3647_tl_ok
private def d3649 : DesubTree := (DG 0 0)
private theorem d3649_ok : checkDesubTree certSigmaS1Tbl h3628_st ((A0.setP 0 1).setS 1 2) d3649 = true := rfl
private def d3647_l2 : List DesubTree := d3649 :: d3647_l3
private theorem d3647_l2_ok : checkDesubChildren certSigmaS1Tbl h3628_st (A0.setP 0 1) 1 T 2 d3647_l2 = true := checkDesubChildren_cons_of d3649_ok d3647_l3_ok
private def d3650 : DesubTree := (DG 0 0)
private theorem d3650_ok : checkDesubTree certSigmaS1Tbl h3628_st ((A0.setP 0 1).setS 1 1) d3650 = true := rfl
private def d3647_l1 : List DesubTree := d3650 :: d3647_l2
private theorem d3647_l1_ok : checkDesubChildren certSigmaS1Tbl h3628_st (A0.setP 0 1) 1 T 1 d3647_l1 = true := checkDesubChildren_cons_of d3650_ok d3647_l2_ok
private def d3651 : DesubTree := (DG 0 0)
private theorem d3651_ok : checkDesubTree certSigmaS1Tbl h3628_st ((A0.setP 0 1).setS 1 0) d3651 = true := rfl
private def d3647_l0 : List DesubTree := d3651 :: d3647_l1
private theorem d3647_l0_ok : checkDesubChildren certSigmaS1Tbl h3628_st (A0.setP 0 1) 1 T 0 d3647_l0 = true := checkDesubChildren_cons_of d3651_ok d3647_l1_ok
private def d3647 : DesubTree := BS 1 d3647_l0
private theorem d3647_ok : checkDesubTree certSigmaS1Tbl h3628_st (A0.setP 0 1) d3647 = true := checkDesubTree_branchS_of rfl d3647_l0_ok
private def d3629_l1 : List DesubTree := d3647 :: d3629_l2
private theorem d3629_l1_ok : checkDesubChildren certSigmaS1Tbl h3628_st A0 0 F 1 d3629_l1 = true := checkDesubChildren_cons_of d3647_ok d3629_l2_ok
private def d3652 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3652_ok : checkDesubTree certSigmaS1Tbl h3628_st (A0.setP 0 0) d3652 = true := rfl
private def d3629_l0 : List DesubTree := d3652 :: d3629_l1
private theorem d3629_l0_ok : checkDesubChildren certSigmaS1Tbl h3628_st A0 0 F 0 d3629_l0 = true := checkDesubChildren_cons_of d3652_ok d3629_l1_ok
private def d3629 : DesubTree := BP 0 d3629_l0
private theorem d3629_ok : checkDesubTree certSigmaS1Tbl h3628_st A0 d3629 = true := checkDesubTree_branchP_of rfl d3629_l0_ok
private def h3628 : HereWit := HD d3629
private theorem h3628_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,T,F,F,T,F,F,T,F,T,T] h3628 = true := checkHereWit_deadDesub_of (st' := h3628_st) rfl d3629_ok
private def h3654_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,F,F,T,F,T,T,F]] [] [])] 7)
private def d3655_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d3655_tl_ok : checkDesubChildren certSigmaS1Tbl h3654_st A0 0 F 8 d3655_tl = true := rfl
private def d3656 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3656_ok : checkDesubTree certSigmaS1Tbl h3654_st (A0.setP 0 7) d3656 = true := rfl
private def d3655_l7 : List DesubTree := d3656 :: d3655_tl
private theorem d3655_l7_ok : checkDesubChildren certSigmaS1Tbl h3654_st A0 0 F 7 d3655_l7 = true := checkDesubChildren_cons_of d3656_ok d3655_tl_ok
private def d3657 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3657_ok : checkDesubTree certSigmaS1Tbl h3654_st (A0.setP 0 6) d3657 = true := rfl
private def d3655_l6 : List DesubTree := d3657 :: d3655_l7
private theorem d3655_l6_ok : checkDesubChildren certSigmaS1Tbl h3654_st A0 0 F 6 d3655_l6 = true := checkDesubChildren_cons_of d3657_ok d3655_l7_ok
private def d3658 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3658_ok : checkDesubTree certSigmaS1Tbl h3654_st (A0.setP 0 5) d3658 = true := rfl
private def d3655_l5 : List DesubTree := d3658 :: d3655_l6
private theorem d3655_l5_ok : checkDesubChildren certSigmaS1Tbl h3654_st A0 0 F 5 d3655_l5 = true := checkDesubChildren_cons_of d3658_ok d3655_l6_ok
private def d3659 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d3659_ok : checkDesubTree certSigmaS1Tbl h3654_st (A0.setP 0 4) d3659 = true := rfl
private def d3655_l4 : List DesubTree := d3659 :: d3655_l5
private theorem d3655_l4_ok : checkDesubChildren certSigmaS1Tbl h3654_st A0 0 F 4 d3655_l4 = true := checkDesubChildren_cons_of d3659_ok d3655_l5_ok
private def d3660_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3660_tl_ok : checkDesubChildren certSigmaS1Tbl h3654_st (A0.setP 0 3) 1 T 5 d3660_tl = true := rfl
private def d3661 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3661_ok : checkDesubTree certSigmaS1Tbl h3654_st ((A0.setP 0 3).setS 1 4) d3661 = true := rfl
private def d3660_l4 : List DesubTree := d3661 :: d3660_tl
private theorem d3660_l4_ok : checkDesubChildren certSigmaS1Tbl h3654_st (A0.setP 0 3) 1 T 4 d3660_l4 = true := checkDesubChildren_cons_of d3661_ok d3660_tl_ok
private def d3662 : DesubTree := (DG 0 0)
private theorem d3662_ok : checkDesubTree certSigmaS1Tbl h3654_st ((A0.setP 0 3).setS 1 3) d3662 = true := rfl
private def d3660_l3 : List DesubTree := d3662 :: d3660_l4
private theorem d3660_l3_ok : checkDesubChildren certSigmaS1Tbl h3654_st (A0.setP 0 3) 1 T 3 d3660_l3 = true := checkDesubChildren_cons_of d3662_ok d3660_l4_ok
private def d3663 : DesubTree := (DG 0 0)
private theorem d3663_ok : checkDesubTree certSigmaS1Tbl h3654_st ((A0.setP 0 3).setS 1 2) d3663 = true := rfl
private def d3660_l2 : List DesubTree := d3663 :: d3660_l3
private theorem d3660_l2_ok : checkDesubChildren certSigmaS1Tbl h3654_st (A0.setP 0 3) 1 T 2 d3660_l2 = true := checkDesubChildren_cons_of d3663_ok d3660_l3_ok
private def d3664 : DesubTree := (DG 0 0)
private theorem d3664_ok : checkDesubTree certSigmaS1Tbl h3654_st ((A0.setP 0 3).setS 1 1) d3664 = true := rfl
private def d3660_l1 : List DesubTree := d3664 :: d3660_l2
private theorem d3660_l1_ok : checkDesubChildren certSigmaS1Tbl h3654_st (A0.setP 0 3) 1 T 1 d3660_l1 = true := checkDesubChildren_cons_of d3664_ok d3660_l2_ok
private def d3665 : DesubTree := (DG 0 0)
private theorem d3665_ok : checkDesubTree certSigmaS1Tbl h3654_st ((A0.setP 0 3).setS 1 0) d3665 = true := rfl
private def d3660_l0 : List DesubTree := d3665 :: d3660_l1
private theorem d3660_l0_ok : checkDesubChildren certSigmaS1Tbl h3654_st (A0.setP 0 3) 1 T 0 d3660_l0 = true := checkDesubChildren_cons_of d3665_ok d3660_l1_ok
private def d3660 : DesubTree := BS 1 d3660_l0
private theorem d3660_ok : checkDesubTree certSigmaS1Tbl h3654_st (A0.setP 0 3) d3660 = true := checkDesubTree_branchS_of rfl d3660_l0_ok
private def d3655_l3 : List DesubTree := d3660 :: d3655_l4
private theorem d3655_l3_ok : checkDesubChildren certSigmaS1Tbl h3654_st A0 0 F 3 d3655_l3 = true := checkDesubChildren_cons_of d3660_ok d3655_l4_ok
private def d3666_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d3666_tl_ok : checkDesubChildren certSigmaS1Tbl h3654_st (A0.setP 0 2) 1 T 6 d3666_tl = true := rfl
private def d3667 : DesubTree := (DG 0 0)
private theorem d3667_ok : checkDesubTree certSigmaS1Tbl h3654_st ((A0.setP 0 2).setS 1 5) d3667 = true := rfl
private def d3666_l5 : List DesubTree := d3667 :: d3666_tl
private theorem d3666_l5_ok : checkDesubChildren certSigmaS1Tbl h3654_st (A0.setP 0 2) 1 T 5 d3666_l5 = true := checkDesubChildren_cons_of d3667_ok d3666_tl_ok
private def d3668 : DesubTree := (DG 0 0)
private theorem d3668_ok : checkDesubTree certSigmaS1Tbl h3654_st ((A0.setP 0 2).setS 1 4) d3668 = true := rfl
private def d3666_l4 : List DesubTree := d3668 :: d3666_l5
private theorem d3666_l4_ok : checkDesubChildren certSigmaS1Tbl h3654_st (A0.setP 0 2) 1 T 4 d3666_l4 = true := checkDesubChildren_cons_of d3668_ok d3666_l5_ok
private def d3669 : DesubTree := (DG 0 0)
private theorem d3669_ok : checkDesubTree certSigmaS1Tbl h3654_st ((A0.setP 0 2).setS 1 3) d3669 = true := rfl
private def d3666_l3 : List DesubTree := d3669 :: d3666_l4
private theorem d3666_l3_ok : checkDesubChildren certSigmaS1Tbl h3654_st (A0.setP 0 2) 1 T 3 d3666_l3 = true := checkDesubChildren_cons_of d3669_ok d3666_l4_ok
private def d3670 : DesubTree := (DG 0 0)
private theorem d3670_ok : checkDesubTree certSigmaS1Tbl h3654_st ((A0.setP 0 2).setS 1 2) d3670 = true := rfl
private def d3666_l2 : List DesubTree := d3670 :: d3666_l3
private theorem d3666_l2_ok : checkDesubChildren certSigmaS1Tbl h3654_st (A0.setP 0 2) 1 T 2 d3666_l2 = true := checkDesubChildren_cons_of d3670_ok d3666_l3_ok
private def d3671 : DesubTree := (DG 0 0)
private theorem d3671_ok : checkDesubTree certSigmaS1Tbl h3654_st ((A0.setP 0 2).setS 1 1) d3671 = true := rfl
private def d3666_l1 : List DesubTree := d3671 :: d3666_l2
private theorem d3666_l1_ok : checkDesubChildren certSigmaS1Tbl h3654_st (A0.setP 0 2) 1 T 1 d3666_l1 = true := checkDesubChildren_cons_of d3671_ok d3666_l2_ok
private def d3672 : DesubTree := (DG 0 0)
private theorem d3672_ok : checkDesubTree certSigmaS1Tbl h3654_st ((A0.setP 0 2).setS 1 0) d3672 = true := rfl
private def d3666_l0 : List DesubTree := d3672 :: d3666_l1
private theorem d3666_l0_ok : checkDesubChildren certSigmaS1Tbl h3654_st (A0.setP 0 2) 1 T 0 d3666_l0 = true := checkDesubChildren_cons_of d3672_ok d3666_l1_ok
private def d3666 : DesubTree := BS 1 d3666_l0
private theorem d3666_ok : checkDesubTree certSigmaS1Tbl h3654_st (A0.setP 0 2) d3666 = true := checkDesubTree_branchS_of rfl d3666_l0_ok
private def d3655_l2 : List DesubTree := d3666 :: d3655_l3
private theorem d3655_l2_ok : checkDesubChildren certSigmaS1Tbl h3654_st A0 0 F 2 d3655_l2 = true := checkDesubChildren_cons_of d3666_ok d3655_l3_ok
private def d3673_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3673_tl_ok : checkDesubChildren certSigmaS1Tbl h3654_st (A0.setP 0 1) 1 T 4 d3673_tl = true := rfl
private def d3674 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3674_ok : checkDesubTree certSigmaS1Tbl h3654_st ((A0.setP 0 1).setS 1 3) d3674 = true := rfl
private def d3673_l3 : List DesubTree := d3674 :: d3673_tl
private theorem d3673_l3_ok : checkDesubChildren certSigmaS1Tbl h3654_st (A0.setP 0 1) 1 T 3 d3673_l3 = true := checkDesubChildren_cons_of d3674_ok d3673_tl_ok
private def d3675 : DesubTree := (DG 0 0)
private theorem d3675_ok : checkDesubTree certSigmaS1Tbl h3654_st ((A0.setP 0 1).setS 1 2) d3675 = true := rfl
private def d3673_l2 : List DesubTree := d3675 :: d3673_l3
private theorem d3673_l2_ok : checkDesubChildren certSigmaS1Tbl h3654_st (A0.setP 0 1) 1 T 2 d3673_l2 = true := checkDesubChildren_cons_of d3675_ok d3673_l3_ok
private def d3676 : DesubTree := (DG 0 0)
private theorem d3676_ok : checkDesubTree certSigmaS1Tbl h3654_st ((A0.setP 0 1).setS 1 1) d3676 = true := rfl
private def d3673_l1 : List DesubTree := d3676 :: d3673_l2
private theorem d3673_l1_ok : checkDesubChildren certSigmaS1Tbl h3654_st (A0.setP 0 1) 1 T 1 d3673_l1 = true := checkDesubChildren_cons_of d3676_ok d3673_l2_ok
private def d3677 : DesubTree := (DG 0 0)
private theorem d3677_ok : checkDesubTree certSigmaS1Tbl h3654_st ((A0.setP 0 1).setS 1 0) d3677 = true := rfl
private def d3673_l0 : List DesubTree := d3677 :: d3673_l1
private theorem d3673_l0_ok : checkDesubChildren certSigmaS1Tbl h3654_st (A0.setP 0 1) 1 T 0 d3673_l0 = true := checkDesubChildren_cons_of d3677_ok d3673_l1_ok
private def d3673 : DesubTree := BS 1 d3673_l0
private theorem d3673_ok : checkDesubTree certSigmaS1Tbl h3654_st (A0.setP 0 1) d3673 = true := checkDesubTree_branchS_of rfl d3673_l0_ok
private def d3655_l1 : List DesubTree := d3673 :: d3655_l2
private theorem d3655_l1_ok : checkDesubChildren certSigmaS1Tbl h3654_st A0 0 F 1 d3655_l1 = true := checkDesubChildren_cons_of d3673_ok d3655_l2_ok
private def d3678 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3678_ok : checkDesubTree certSigmaS1Tbl h3654_st (A0.setP 0 0) d3678 = true := rfl
private def d3655_l0 : List DesubTree := d3678 :: d3655_l1
private theorem d3655_l0_ok : checkDesubChildren certSigmaS1Tbl h3654_st A0 0 F 0 d3655_l0 = true := checkDesubChildren_cons_of d3678_ok d3655_l1_ok
private def d3655 : DesubTree := BP 0 d3655_l0
private theorem d3655_ok : checkDesubTree certSigmaS1Tbl h3654_st A0 d3655 = true := checkDesubTree_branchP_of rfl d3655_l0_ok
private def h3654 : HereWit := HD d3655
private theorem h3654_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,T,F,F,T,F,F,T,F,T,T,F] h3654 = true := checkHereWit_deadDesub_of (st' := h3654_st) rfl d3655_ok
private def t3653 : ShortTree := SL h3654
private theorem t3653_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,T,F,F,T,F,F,T,F,T,T,F] t3653 = true := checkShortTree_leaf_of rfl h3654_ok
private def t3679 : ShortTree := PF
private theorem t3679_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,T,F,F,T,F,F,T,F,T,T,T] t3679 = true := rfl
private def t3627 : ShortTree := SN (some h3628) t3653 t3679
private theorem t3627_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,T,F,F,T,F,F,T,F,T,T] t3627 = true := checkShortTree_node_of h3628_ok t3653_ok t3679_ok
private def t3600 : ShortTree := SN (some h3601) t3626 t3627
private theorem t3600_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,T,F,F,T,F,F,T,F,T] t3600 = true := checkShortTree_node_of h3601_ok t3626_ok t3627_ok
private def t3573 : ShortTree := SN (some h3574) t3599 t3600
private theorem t3573_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,T,F,F,T,F,F,T,F] t3573 = true := checkShortTree_node_of h3574_ok t3599_ok t3600_ok
private def h3681_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,T,F,F,T,F,F,T,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,F,T,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,F,F,T,T]] [] [])] 7)
private def d3682_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d3682_tl_ok : checkDesubChildren certSigmaS1Tbl h3681_st A0 0 F 8 d3682_tl = true := rfl
private def d3683 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3683_ok : checkDesubTree certSigmaS1Tbl h3681_st (A0.setP 0 7) d3683 = true := rfl
private def d3682_l7 : List DesubTree := d3683 :: d3682_tl
private theorem d3682_l7_ok : checkDesubChildren certSigmaS1Tbl h3681_st A0 0 F 7 d3682_l7 = true := checkDesubChildren_cons_of d3683_ok d3682_tl_ok
private def d3684 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3684_ok : checkDesubTree certSigmaS1Tbl h3681_st (A0.setP 0 6) d3684 = true := rfl
private def d3682_l6 : List DesubTree := d3684 :: d3682_l7
private theorem d3682_l6_ok : checkDesubChildren certSigmaS1Tbl h3681_st A0 0 F 6 d3682_l6 = true := checkDesubChildren_cons_of d3684_ok d3682_l7_ok
private def d3685 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3685_ok : checkDesubTree certSigmaS1Tbl h3681_st (A0.setP 0 5) d3685 = true := rfl
private def d3682_l5 : List DesubTree := d3685 :: d3682_l6
private theorem d3682_l5_ok : checkDesubChildren certSigmaS1Tbl h3681_st A0 0 F 5 d3682_l5 = true := checkDesubChildren_cons_of d3685_ok d3682_l6_ok
private def d3686 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d3686_ok : checkDesubTree certSigmaS1Tbl h3681_st (A0.setP 0 4) d3686 = true := rfl
private def d3682_l4 : List DesubTree := d3686 :: d3682_l5
private theorem d3682_l4_ok : checkDesubChildren certSigmaS1Tbl h3681_st A0 0 F 4 d3682_l4 = true := checkDesubChildren_cons_of d3686_ok d3682_l5_ok
private def d3687_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3687_tl_ok : checkDesubChildren certSigmaS1Tbl h3681_st (A0.setP 0 3) 1 T 5 d3687_tl = true := rfl
private def d3688 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3688_ok : checkDesubTree certSigmaS1Tbl h3681_st ((A0.setP 0 3).setS 1 4) d3688 = true := rfl
private def d3687_l4 : List DesubTree := d3688 :: d3687_tl
private theorem d3687_l4_ok : checkDesubChildren certSigmaS1Tbl h3681_st (A0.setP 0 3) 1 T 4 d3687_l4 = true := checkDesubChildren_cons_of d3688_ok d3687_tl_ok
private def d3689 : DesubTree := (DG 0 0)
private theorem d3689_ok : checkDesubTree certSigmaS1Tbl h3681_st ((A0.setP 0 3).setS 1 3) d3689 = true := rfl
private def d3687_l3 : List DesubTree := d3689 :: d3687_l4
private theorem d3687_l3_ok : checkDesubChildren certSigmaS1Tbl h3681_st (A0.setP 0 3) 1 T 3 d3687_l3 = true := checkDesubChildren_cons_of d3689_ok d3687_l4_ok
private def d3690 : DesubTree := (DG 0 0)
private theorem d3690_ok : checkDesubTree certSigmaS1Tbl h3681_st ((A0.setP 0 3).setS 1 2) d3690 = true := rfl
private def d3687_l2 : List DesubTree := d3690 :: d3687_l3
private theorem d3687_l2_ok : checkDesubChildren certSigmaS1Tbl h3681_st (A0.setP 0 3) 1 T 2 d3687_l2 = true := checkDesubChildren_cons_of d3690_ok d3687_l3_ok
private def d3691 : DesubTree := (DG 0 0)
private theorem d3691_ok : checkDesubTree certSigmaS1Tbl h3681_st ((A0.setP 0 3).setS 1 1) d3691 = true := rfl
private def d3687_l1 : List DesubTree := d3691 :: d3687_l2
private theorem d3687_l1_ok : checkDesubChildren certSigmaS1Tbl h3681_st (A0.setP 0 3) 1 T 1 d3687_l1 = true := checkDesubChildren_cons_of d3691_ok d3687_l2_ok
private def d3692 : DesubTree := (DG 0 0)
private theorem d3692_ok : checkDesubTree certSigmaS1Tbl h3681_st ((A0.setP 0 3).setS 1 0) d3692 = true := rfl
private def d3687_l0 : List DesubTree := d3692 :: d3687_l1
private theorem d3687_l0_ok : checkDesubChildren certSigmaS1Tbl h3681_st (A0.setP 0 3) 1 T 0 d3687_l0 = true := checkDesubChildren_cons_of d3692_ok d3687_l1_ok
private def d3687 : DesubTree := BS 1 d3687_l0
private theorem d3687_ok : checkDesubTree certSigmaS1Tbl h3681_st (A0.setP 0 3) d3687 = true := checkDesubTree_branchS_of rfl d3687_l0_ok
private def d3682_l3 : List DesubTree := d3687 :: d3682_l4
private theorem d3682_l3_ok : checkDesubChildren certSigmaS1Tbl h3681_st A0 0 F 3 d3682_l3 = true := checkDesubChildren_cons_of d3687_ok d3682_l4_ok
private def d3693_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d3693_tl_ok : checkDesubChildren certSigmaS1Tbl h3681_st (A0.setP 0 2) 1 T 6 d3693_tl = true := rfl
private def d3694 : DesubTree := (DG 0 0)
private theorem d3694_ok : checkDesubTree certSigmaS1Tbl h3681_st ((A0.setP 0 2).setS 1 5) d3694 = true := rfl
private def d3693_l5 : List DesubTree := d3694 :: d3693_tl
private theorem d3693_l5_ok : checkDesubChildren certSigmaS1Tbl h3681_st (A0.setP 0 2) 1 T 5 d3693_l5 = true := checkDesubChildren_cons_of d3694_ok d3693_tl_ok
private def d3695 : DesubTree := (DG 0 0)
private theorem d3695_ok : checkDesubTree certSigmaS1Tbl h3681_st ((A0.setP 0 2).setS 1 4) d3695 = true := rfl
private def d3693_l4 : List DesubTree := d3695 :: d3693_l5
private theorem d3693_l4_ok : checkDesubChildren certSigmaS1Tbl h3681_st (A0.setP 0 2) 1 T 4 d3693_l4 = true := checkDesubChildren_cons_of d3695_ok d3693_l5_ok
private def d3696 : DesubTree := (DG 0 0)
private theorem d3696_ok : checkDesubTree certSigmaS1Tbl h3681_st ((A0.setP 0 2).setS 1 3) d3696 = true := rfl
private def d3693_l3 : List DesubTree := d3696 :: d3693_l4
private theorem d3693_l3_ok : checkDesubChildren certSigmaS1Tbl h3681_st (A0.setP 0 2) 1 T 3 d3693_l3 = true := checkDesubChildren_cons_of d3696_ok d3693_l4_ok
private def d3697 : DesubTree := (DG 0 0)
private theorem d3697_ok : checkDesubTree certSigmaS1Tbl h3681_st ((A0.setP 0 2).setS 1 2) d3697 = true := rfl
private def d3693_l2 : List DesubTree := d3697 :: d3693_l3
private theorem d3693_l2_ok : checkDesubChildren certSigmaS1Tbl h3681_st (A0.setP 0 2) 1 T 2 d3693_l2 = true := checkDesubChildren_cons_of d3697_ok d3693_l3_ok
private def d3698 : DesubTree := (DG 0 0)
private theorem d3698_ok : checkDesubTree certSigmaS1Tbl h3681_st ((A0.setP 0 2).setS 1 1) d3698 = true := rfl
private def d3693_l1 : List DesubTree := d3698 :: d3693_l2
private theorem d3693_l1_ok : checkDesubChildren certSigmaS1Tbl h3681_st (A0.setP 0 2) 1 T 1 d3693_l1 = true := checkDesubChildren_cons_of d3698_ok d3693_l2_ok
private def d3699 : DesubTree := (DG 0 0)
private theorem d3699_ok : checkDesubTree certSigmaS1Tbl h3681_st ((A0.setP 0 2).setS 1 0) d3699 = true := rfl
private def d3693_l0 : List DesubTree := d3699 :: d3693_l1
private theorem d3693_l0_ok : checkDesubChildren certSigmaS1Tbl h3681_st (A0.setP 0 2) 1 T 0 d3693_l0 = true := checkDesubChildren_cons_of d3699_ok d3693_l1_ok
private def d3693 : DesubTree := BS 1 d3693_l0
private theorem d3693_ok : checkDesubTree certSigmaS1Tbl h3681_st (A0.setP 0 2) d3693 = true := checkDesubTree_branchS_of rfl d3693_l0_ok
private def d3682_l2 : List DesubTree := d3693 :: d3682_l3
private theorem d3682_l2_ok : checkDesubChildren certSigmaS1Tbl h3681_st A0 0 F 2 d3682_l2 = true := checkDesubChildren_cons_of d3693_ok d3682_l3_ok
private def d3700_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3700_tl_ok : checkDesubChildren certSigmaS1Tbl h3681_st (A0.setP 0 1) 1 T 4 d3700_tl = true := rfl
private def d3701 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3701_ok : checkDesubTree certSigmaS1Tbl h3681_st ((A0.setP 0 1).setS 1 3) d3701 = true := rfl
private def d3700_l3 : List DesubTree := d3701 :: d3700_tl
private theorem d3700_l3_ok : checkDesubChildren certSigmaS1Tbl h3681_st (A0.setP 0 1) 1 T 3 d3700_l3 = true := checkDesubChildren_cons_of d3701_ok d3700_tl_ok
private def d3702 : DesubTree := (DG 0 0)
private theorem d3702_ok : checkDesubTree certSigmaS1Tbl h3681_st ((A0.setP 0 1).setS 1 2) d3702 = true := rfl
private def d3700_l2 : List DesubTree := d3702 :: d3700_l3
private theorem d3700_l2_ok : checkDesubChildren certSigmaS1Tbl h3681_st (A0.setP 0 1) 1 T 2 d3700_l2 = true := checkDesubChildren_cons_of d3702_ok d3700_l3_ok
private def d3703 : DesubTree := (DG 0 0)
private theorem d3703_ok : checkDesubTree certSigmaS1Tbl h3681_st ((A0.setP 0 1).setS 1 1) d3703 = true := rfl
private def d3700_l1 : List DesubTree := d3703 :: d3700_l2
private theorem d3700_l1_ok : checkDesubChildren certSigmaS1Tbl h3681_st (A0.setP 0 1) 1 T 1 d3700_l1 = true := checkDesubChildren_cons_of d3703_ok d3700_l2_ok
private def d3704 : DesubTree := (DG 0 0)
private theorem d3704_ok : checkDesubTree certSigmaS1Tbl h3681_st ((A0.setP 0 1).setS 1 0) d3704 = true := rfl
private def d3700_l0 : List DesubTree := d3704 :: d3700_l1
private theorem d3700_l0_ok : checkDesubChildren certSigmaS1Tbl h3681_st (A0.setP 0 1) 1 T 0 d3700_l0 = true := checkDesubChildren_cons_of d3704_ok d3700_l1_ok
private def d3700 : DesubTree := BS 1 d3700_l0
private theorem d3700_ok : checkDesubTree certSigmaS1Tbl h3681_st (A0.setP 0 1) d3700 = true := checkDesubTree_branchS_of rfl d3700_l0_ok
private def d3682_l1 : List DesubTree := d3700 :: d3682_l2
private theorem d3682_l1_ok : checkDesubChildren certSigmaS1Tbl h3681_st A0 0 F 1 d3682_l1 = true := checkDesubChildren_cons_of d3700_ok d3682_l2_ok
private def d3705 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3705_ok : checkDesubTree certSigmaS1Tbl h3681_st (A0.setP 0 0) d3705 = true := rfl
private def d3682_l0 : List DesubTree := d3705 :: d3682_l1
private theorem d3682_l0_ok : checkDesubChildren certSigmaS1Tbl h3681_st A0 0 F 0 d3682_l0 = true := checkDesubChildren_cons_of d3705_ok d3682_l1_ok
private def d3682 : DesubTree := BP 0 d3682_l0
private theorem d3682_ok : checkDesubTree certSigmaS1Tbl h3681_st A0 d3682 = true := checkDesubTree_branchP_of rfl d3682_l0_ok
private def h3681 : HereWit := HD d3682
private theorem h3681_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,T,F,F,T,F,F,T,T] h3681 = true := checkHereWit_deadDesub_of (st' := h3681_st) rfl d3682_ok
private def h3707_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,T,F,F,T,F,F,T,T,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,F,T,T,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,F,F,T,T,F]] [] [])] 7)
private def d3708_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d3708_tl_ok : checkDesubChildren certSigmaS1Tbl h3707_st A0 0 F 8 d3708_tl = true := rfl
private def d3709 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3709_ok : checkDesubTree certSigmaS1Tbl h3707_st (A0.setP 0 7) d3709 = true := rfl
private def d3708_l7 : List DesubTree := d3709 :: d3708_tl
private theorem d3708_l7_ok : checkDesubChildren certSigmaS1Tbl h3707_st A0 0 F 7 d3708_l7 = true := checkDesubChildren_cons_of d3709_ok d3708_tl_ok
private def d3710 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3710_ok : checkDesubTree certSigmaS1Tbl h3707_st (A0.setP 0 6) d3710 = true := rfl
private def d3708_l6 : List DesubTree := d3710 :: d3708_l7
private theorem d3708_l6_ok : checkDesubChildren certSigmaS1Tbl h3707_st A0 0 F 6 d3708_l6 = true := checkDesubChildren_cons_of d3710_ok d3708_l7_ok
private def d3711 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3711_ok : checkDesubTree certSigmaS1Tbl h3707_st (A0.setP 0 5) d3711 = true := rfl
private def d3708_l5 : List DesubTree := d3711 :: d3708_l6
private theorem d3708_l5_ok : checkDesubChildren certSigmaS1Tbl h3707_st A0 0 F 5 d3708_l5 = true := checkDesubChildren_cons_of d3711_ok d3708_l6_ok
private def d3712 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d3712_ok : checkDesubTree certSigmaS1Tbl h3707_st (A0.setP 0 4) d3712 = true := rfl
private def d3708_l4 : List DesubTree := d3712 :: d3708_l5
private theorem d3708_l4_ok : checkDesubChildren certSigmaS1Tbl h3707_st A0 0 F 4 d3708_l4 = true := checkDesubChildren_cons_of d3712_ok d3708_l5_ok
private def d3713_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3713_tl_ok : checkDesubChildren certSigmaS1Tbl h3707_st (A0.setP 0 3) 1 T 5 d3713_tl = true := rfl
private def d3714 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3714_ok : checkDesubTree certSigmaS1Tbl h3707_st ((A0.setP 0 3).setS 1 4) d3714 = true := rfl
private def d3713_l4 : List DesubTree := d3714 :: d3713_tl
private theorem d3713_l4_ok : checkDesubChildren certSigmaS1Tbl h3707_st (A0.setP 0 3) 1 T 4 d3713_l4 = true := checkDesubChildren_cons_of d3714_ok d3713_tl_ok
private def d3715 : DesubTree := (DG 0 0)
private theorem d3715_ok : checkDesubTree certSigmaS1Tbl h3707_st ((A0.setP 0 3).setS 1 3) d3715 = true := rfl
private def d3713_l3 : List DesubTree := d3715 :: d3713_l4
private theorem d3713_l3_ok : checkDesubChildren certSigmaS1Tbl h3707_st (A0.setP 0 3) 1 T 3 d3713_l3 = true := checkDesubChildren_cons_of d3715_ok d3713_l4_ok
private def d3716 : DesubTree := (DG 0 0)
private theorem d3716_ok : checkDesubTree certSigmaS1Tbl h3707_st ((A0.setP 0 3).setS 1 2) d3716 = true := rfl
private def d3713_l2 : List DesubTree := d3716 :: d3713_l3
private theorem d3713_l2_ok : checkDesubChildren certSigmaS1Tbl h3707_st (A0.setP 0 3) 1 T 2 d3713_l2 = true := checkDesubChildren_cons_of d3716_ok d3713_l3_ok
private def d3717 : DesubTree := (DG 0 0)
private theorem d3717_ok : checkDesubTree certSigmaS1Tbl h3707_st ((A0.setP 0 3).setS 1 1) d3717 = true := rfl
private def d3713_l1 : List DesubTree := d3717 :: d3713_l2
private theorem d3713_l1_ok : checkDesubChildren certSigmaS1Tbl h3707_st (A0.setP 0 3) 1 T 1 d3713_l1 = true := checkDesubChildren_cons_of d3717_ok d3713_l2_ok
private def d3718 : DesubTree := (DG 0 0)
private theorem d3718_ok : checkDesubTree certSigmaS1Tbl h3707_st ((A0.setP 0 3).setS 1 0) d3718 = true := rfl
private def d3713_l0 : List DesubTree := d3718 :: d3713_l1
private theorem d3713_l0_ok : checkDesubChildren certSigmaS1Tbl h3707_st (A0.setP 0 3) 1 T 0 d3713_l0 = true := checkDesubChildren_cons_of d3718_ok d3713_l1_ok
private def d3713 : DesubTree := BS 1 d3713_l0
private theorem d3713_ok : checkDesubTree certSigmaS1Tbl h3707_st (A0.setP 0 3) d3713 = true := checkDesubTree_branchS_of rfl d3713_l0_ok
private def d3708_l3 : List DesubTree := d3713 :: d3708_l4
private theorem d3708_l3_ok : checkDesubChildren certSigmaS1Tbl h3707_st A0 0 F 3 d3708_l3 = true := checkDesubChildren_cons_of d3713_ok d3708_l4_ok
private def d3719_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d3719_tl_ok : checkDesubChildren certSigmaS1Tbl h3707_st (A0.setP 0 2) 1 T 6 d3719_tl = true := rfl
private def d3720 : DesubTree := (DG 0 0)
private theorem d3720_ok : checkDesubTree certSigmaS1Tbl h3707_st ((A0.setP 0 2).setS 1 5) d3720 = true := rfl
private def d3719_l5 : List DesubTree := d3720 :: d3719_tl
private theorem d3719_l5_ok : checkDesubChildren certSigmaS1Tbl h3707_st (A0.setP 0 2) 1 T 5 d3719_l5 = true := checkDesubChildren_cons_of d3720_ok d3719_tl_ok
private def d3721 : DesubTree := (DG 0 0)
private theorem d3721_ok : checkDesubTree certSigmaS1Tbl h3707_st ((A0.setP 0 2).setS 1 4) d3721 = true := rfl
private def d3719_l4 : List DesubTree := d3721 :: d3719_l5
private theorem d3719_l4_ok : checkDesubChildren certSigmaS1Tbl h3707_st (A0.setP 0 2) 1 T 4 d3719_l4 = true := checkDesubChildren_cons_of d3721_ok d3719_l5_ok
private def d3722 : DesubTree := (DG 0 0)
private theorem d3722_ok : checkDesubTree certSigmaS1Tbl h3707_st ((A0.setP 0 2).setS 1 3) d3722 = true := rfl
private def d3719_l3 : List DesubTree := d3722 :: d3719_l4
private theorem d3719_l3_ok : checkDesubChildren certSigmaS1Tbl h3707_st (A0.setP 0 2) 1 T 3 d3719_l3 = true := checkDesubChildren_cons_of d3722_ok d3719_l4_ok
private def d3723 : DesubTree := (DG 0 0)
private theorem d3723_ok : checkDesubTree certSigmaS1Tbl h3707_st ((A0.setP 0 2).setS 1 2) d3723 = true := rfl
private def d3719_l2 : List DesubTree := d3723 :: d3719_l3
private theorem d3719_l2_ok : checkDesubChildren certSigmaS1Tbl h3707_st (A0.setP 0 2) 1 T 2 d3719_l2 = true := checkDesubChildren_cons_of d3723_ok d3719_l3_ok
private def d3724 : DesubTree := (DG 0 0)
private theorem d3724_ok : checkDesubTree certSigmaS1Tbl h3707_st ((A0.setP 0 2).setS 1 1) d3724 = true := rfl
private def d3719_l1 : List DesubTree := d3724 :: d3719_l2
private theorem d3719_l1_ok : checkDesubChildren certSigmaS1Tbl h3707_st (A0.setP 0 2) 1 T 1 d3719_l1 = true := checkDesubChildren_cons_of d3724_ok d3719_l2_ok
private def d3725 : DesubTree := (DG 0 0)
private theorem d3725_ok : checkDesubTree certSigmaS1Tbl h3707_st ((A0.setP 0 2).setS 1 0) d3725 = true := rfl
private def d3719_l0 : List DesubTree := d3725 :: d3719_l1
private theorem d3719_l0_ok : checkDesubChildren certSigmaS1Tbl h3707_st (A0.setP 0 2) 1 T 0 d3719_l0 = true := checkDesubChildren_cons_of d3725_ok d3719_l1_ok
private def d3719 : DesubTree := BS 1 d3719_l0
private theorem d3719_ok : checkDesubTree certSigmaS1Tbl h3707_st (A0.setP 0 2) d3719 = true := checkDesubTree_branchS_of rfl d3719_l0_ok
private def d3708_l2 : List DesubTree := d3719 :: d3708_l3
private theorem d3708_l2_ok : checkDesubChildren certSigmaS1Tbl h3707_st A0 0 F 2 d3708_l2 = true := checkDesubChildren_cons_of d3719_ok d3708_l3_ok
private def d3726_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3726_tl_ok : checkDesubChildren certSigmaS1Tbl h3707_st (A0.setP 0 1) 1 T 4 d3726_tl = true := rfl
private def d3727 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3727_ok : checkDesubTree certSigmaS1Tbl h3707_st ((A0.setP 0 1).setS 1 3) d3727 = true := rfl
private def d3726_l3 : List DesubTree := d3727 :: d3726_tl
private theorem d3726_l3_ok : checkDesubChildren certSigmaS1Tbl h3707_st (A0.setP 0 1) 1 T 3 d3726_l3 = true := checkDesubChildren_cons_of d3727_ok d3726_tl_ok
private def d3728 : DesubTree := (DG 0 0)
private theorem d3728_ok : checkDesubTree certSigmaS1Tbl h3707_st ((A0.setP 0 1).setS 1 2) d3728 = true := rfl
private def d3726_l2 : List DesubTree := d3728 :: d3726_l3
private theorem d3726_l2_ok : checkDesubChildren certSigmaS1Tbl h3707_st (A0.setP 0 1) 1 T 2 d3726_l2 = true := checkDesubChildren_cons_of d3728_ok d3726_l3_ok
private def d3729 : DesubTree := (DG 0 0)
private theorem d3729_ok : checkDesubTree certSigmaS1Tbl h3707_st ((A0.setP 0 1).setS 1 1) d3729 = true := rfl
private def d3726_l1 : List DesubTree := d3729 :: d3726_l2
private theorem d3726_l1_ok : checkDesubChildren certSigmaS1Tbl h3707_st (A0.setP 0 1) 1 T 1 d3726_l1 = true := checkDesubChildren_cons_of d3729_ok d3726_l2_ok
private def d3730 : DesubTree := (DG 0 0)
private theorem d3730_ok : checkDesubTree certSigmaS1Tbl h3707_st ((A0.setP 0 1).setS 1 0) d3730 = true := rfl
private def d3726_l0 : List DesubTree := d3730 :: d3726_l1
private theorem d3726_l0_ok : checkDesubChildren certSigmaS1Tbl h3707_st (A0.setP 0 1) 1 T 0 d3726_l0 = true := checkDesubChildren_cons_of d3730_ok d3726_l1_ok
private def d3726 : DesubTree := BS 1 d3726_l0
private theorem d3726_ok : checkDesubTree certSigmaS1Tbl h3707_st (A0.setP 0 1) d3726 = true := checkDesubTree_branchS_of rfl d3726_l0_ok
private def d3708_l1 : List DesubTree := d3726 :: d3708_l2
private theorem d3708_l1_ok : checkDesubChildren certSigmaS1Tbl h3707_st A0 0 F 1 d3708_l1 = true := checkDesubChildren_cons_of d3726_ok d3708_l2_ok
private def d3731 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3731_ok : checkDesubTree certSigmaS1Tbl h3707_st (A0.setP 0 0) d3731 = true := rfl
private def d3708_l0 : List DesubTree := d3731 :: d3708_l1
private theorem d3708_l0_ok : checkDesubChildren certSigmaS1Tbl h3707_st A0 0 F 0 d3708_l0 = true := checkDesubChildren_cons_of d3731_ok d3708_l1_ok
private def d3708 : DesubTree := BP 0 d3708_l0
private theorem d3708_ok : checkDesubTree certSigmaS1Tbl h3707_st A0 d3708 = true := checkDesubTree_branchP_of rfl d3708_l0_ok
private def h3707 : HereWit := HD d3708
private theorem h3707_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,T,F,F,T,F,F,T,T,F] h3707 = true := checkHereWit_deadDesub_of (st' := h3707_st) rfl d3708_ok
private def h3733_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,T,F,F,T,F,F,T,T,F,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,F,T,T,F,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,F,F,T,T,F,F]] [] [])] 7)
private def d3734_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d3734_tl_ok : checkDesubChildren certSigmaS1Tbl h3733_st A0 0 F 8 d3734_tl = true := rfl
private def d3735 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3735_ok : checkDesubTree certSigmaS1Tbl h3733_st (A0.setP 0 7) d3735 = true := rfl
private def d3734_l7 : List DesubTree := d3735 :: d3734_tl
private theorem d3734_l7_ok : checkDesubChildren certSigmaS1Tbl h3733_st A0 0 F 7 d3734_l7 = true := checkDesubChildren_cons_of d3735_ok d3734_tl_ok
private def d3736 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3736_ok : checkDesubTree certSigmaS1Tbl h3733_st (A0.setP 0 6) d3736 = true := rfl
private def d3734_l6 : List DesubTree := d3736 :: d3734_l7
private theorem d3734_l6_ok : checkDesubChildren certSigmaS1Tbl h3733_st A0 0 F 6 d3734_l6 = true := checkDesubChildren_cons_of d3736_ok d3734_l7_ok
private def d3737 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3737_ok : checkDesubTree certSigmaS1Tbl h3733_st (A0.setP 0 5) d3737 = true := rfl
private def d3734_l5 : List DesubTree := d3737 :: d3734_l6
private theorem d3734_l5_ok : checkDesubChildren certSigmaS1Tbl h3733_st A0 0 F 5 d3734_l5 = true := checkDesubChildren_cons_of d3737_ok d3734_l6_ok
private def d3738 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d3738_ok : checkDesubTree certSigmaS1Tbl h3733_st (A0.setP 0 4) d3738 = true := rfl
private def d3734_l4 : List DesubTree := d3738 :: d3734_l5
private theorem d3734_l4_ok : checkDesubChildren certSigmaS1Tbl h3733_st A0 0 F 4 d3734_l4 = true := checkDesubChildren_cons_of d3738_ok d3734_l5_ok
private def d3739_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3739_tl_ok : checkDesubChildren certSigmaS1Tbl h3733_st (A0.setP 0 3) 1 T 5 d3739_tl = true := rfl
private def d3740 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3740_ok : checkDesubTree certSigmaS1Tbl h3733_st ((A0.setP 0 3).setS 1 4) d3740 = true := rfl
private def d3739_l4 : List DesubTree := d3740 :: d3739_tl
private theorem d3739_l4_ok : checkDesubChildren certSigmaS1Tbl h3733_st (A0.setP 0 3) 1 T 4 d3739_l4 = true := checkDesubChildren_cons_of d3740_ok d3739_tl_ok
private def d3741 : DesubTree := (DG 0 0)
private theorem d3741_ok : checkDesubTree certSigmaS1Tbl h3733_st ((A0.setP 0 3).setS 1 3) d3741 = true := rfl
private def d3739_l3 : List DesubTree := d3741 :: d3739_l4
private theorem d3739_l3_ok : checkDesubChildren certSigmaS1Tbl h3733_st (A0.setP 0 3) 1 T 3 d3739_l3 = true := checkDesubChildren_cons_of d3741_ok d3739_l4_ok
private def d3742 : DesubTree := (DG 0 0)
private theorem d3742_ok : checkDesubTree certSigmaS1Tbl h3733_st ((A0.setP 0 3).setS 1 2) d3742 = true := rfl
private def d3739_l2 : List DesubTree := d3742 :: d3739_l3
private theorem d3739_l2_ok : checkDesubChildren certSigmaS1Tbl h3733_st (A0.setP 0 3) 1 T 2 d3739_l2 = true := checkDesubChildren_cons_of d3742_ok d3739_l3_ok
private def d3743 : DesubTree := (DG 0 0)
private theorem d3743_ok : checkDesubTree certSigmaS1Tbl h3733_st ((A0.setP 0 3).setS 1 1) d3743 = true := rfl
private def d3739_l1 : List DesubTree := d3743 :: d3739_l2
private theorem d3739_l1_ok : checkDesubChildren certSigmaS1Tbl h3733_st (A0.setP 0 3) 1 T 1 d3739_l1 = true := checkDesubChildren_cons_of d3743_ok d3739_l2_ok
private def d3744 : DesubTree := (DG 0 0)
private theorem d3744_ok : checkDesubTree certSigmaS1Tbl h3733_st ((A0.setP 0 3).setS 1 0) d3744 = true := rfl
private def d3739_l0 : List DesubTree := d3744 :: d3739_l1
private theorem d3739_l0_ok : checkDesubChildren certSigmaS1Tbl h3733_st (A0.setP 0 3) 1 T 0 d3739_l0 = true := checkDesubChildren_cons_of d3744_ok d3739_l1_ok
private def d3739 : DesubTree := BS 1 d3739_l0
private theorem d3739_ok : checkDesubTree certSigmaS1Tbl h3733_st (A0.setP 0 3) d3739 = true := checkDesubTree_branchS_of rfl d3739_l0_ok
private def d3734_l3 : List DesubTree := d3739 :: d3734_l4
private theorem d3734_l3_ok : checkDesubChildren certSigmaS1Tbl h3733_st A0 0 F 3 d3734_l3 = true := checkDesubChildren_cons_of d3739_ok d3734_l4_ok
private def d3745_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d3745_tl_ok : checkDesubChildren certSigmaS1Tbl h3733_st (A0.setP 0 2) 1 T 6 d3745_tl = true := rfl
private def d3746 : DesubTree := (DG 0 0)
private theorem d3746_ok : checkDesubTree certSigmaS1Tbl h3733_st ((A0.setP 0 2).setS 1 5) d3746 = true := rfl
private def d3745_l5 : List DesubTree := d3746 :: d3745_tl
private theorem d3745_l5_ok : checkDesubChildren certSigmaS1Tbl h3733_st (A0.setP 0 2) 1 T 5 d3745_l5 = true := checkDesubChildren_cons_of d3746_ok d3745_tl_ok
private def d3747 : DesubTree := (DG 0 0)
private theorem d3747_ok : checkDesubTree certSigmaS1Tbl h3733_st ((A0.setP 0 2).setS 1 4) d3747 = true := rfl
private def d3745_l4 : List DesubTree := d3747 :: d3745_l5
private theorem d3745_l4_ok : checkDesubChildren certSigmaS1Tbl h3733_st (A0.setP 0 2) 1 T 4 d3745_l4 = true := checkDesubChildren_cons_of d3747_ok d3745_l5_ok
private def d3748 : DesubTree := (DG 0 0)
private theorem d3748_ok : checkDesubTree certSigmaS1Tbl h3733_st ((A0.setP 0 2).setS 1 3) d3748 = true := rfl
private def d3745_l3 : List DesubTree := d3748 :: d3745_l4
private theorem d3745_l3_ok : checkDesubChildren certSigmaS1Tbl h3733_st (A0.setP 0 2) 1 T 3 d3745_l3 = true := checkDesubChildren_cons_of d3748_ok d3745_l4_ok
private def d3749 : DesubTree := (DG 0 0)
private theorem d3749_ok : checkDesubTree certSigmaS1Tbl h3733_st ((A0.setP 0 2).setS 1 2) d3749 = true := rfl
private def d3745_l2 : List DesubTree := d3749 :: d3745_l3
private theorem d3745_l2_ok : checkDesubChildren certSigmaS1Tbl h3733_st (A0.setP 0 2) 1 T 2 d3745_l2 = true := checkDesubChildren_cons_of d3749_ok d3745_l3_ok
private def d3750 : DesubTree := (DG 0 0)
private theorem d3750_ok : checkDesubTree certSigmaS1Tbl h3733_st ((A0.setP 0 2).setS 1 1) d3750 = true := rfl
private def d3745_l1 : List DesubTree := d3750 :: d3745_l2
private theorem d3745_l1_ok : checkDesubChildren certSigmaS1Tbl h3733_st (A0.setP 0 2) 1 T 1 d3745_l1 = true := checkDesubChildren_cons_of d3750_ok d3745_l2_ok
private def d3751 : DesubTree := (DG 0 0)
private theorem d3751_ok : checkDesubTree certSigmaS1Tbl h3733_st ((A0.setP 0 2).setS 1 0) d3751 = true := rfl
private def d3745_l0 : List DesubTree := d3751 :: d3745_l1
private theorem d3745_l0_ok : checkDesubChildren certSigmaS1Tbl h3733_st (A0.setP 0 2) 1 T 0 d3745_l0 = true := checkDesubChildren_cons_of d3751_ok d3745_l1_ok
private def d3745 : DesubTree := BS 1 d3745_l0
private theorem d3745_ok : checkDesubTree certSigmaS1Tbl h3733_st (A0.setP 0 2) d3745 = true := checkDesubTree_branchS_of rfl d3745_l0_ok
private def d3734_l2 : List DesubTree := d3745 :: d3734_l3
private theorem d3734_l2_ok : checkDesubChildren certSigmaS1Tbl h3733_st A0 0 F 2 d3734_l2 = true := checkDesubChildren_cons_of d3745_ok d3734_l3_ok
private def d3752_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3752_tl_ok : checkDesubChildren certSigmaS1Tbl h3733_st (A0.setP 0 1) 1 T 4 d3752_tl = true := rfl
private def d3753 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3753_ok : checkDesubTree certSigmaS1Tbl h3733_st ((A0.setP 0 1).setS 1 3) d3753 = true := rfl
private def d3752_l3 : List DesubTree := d3753 :: d3752_tl
private theorem d3752_l3_ok : checkDesubChildren certSigmaS1Tbl h3733_st (A0.setP 0 1) 1 T 3 d3752_l3 = true := checkDesubChildren_cons_of d3753_ok d3752_tl_ok
private def d3754 : DesubTree := (DG 0 0)
private theorem d3754_ok : checkDesubTree certSigmaS1Tbl h3733_st ((A0.setP 0 1).setS 1 2) d3754 = true := rfl
private def d3752_l2 : List DesubTree := d3754 :: d3752_l3
private theorem d3752_l2_ok : checkDesubChildren certSigmaS1Tbl h3733_st (A0.setP 0 1) 1 T 2 d3752_l2 = true := checkDesubChildren_cons_of d3754_ok d3752_l3_ok
private def d3755 : DesubTree := (DG 0 0)
private theorem d3755_ok : checkDesubTree certSigmaS1Tbl h3733_st ((A0.setP 0 1).setS 1 1) d3755 = true := rfl
private def d3752_l1 : List DesubTree := d3755 :: d3752_l2
private theorem d3752_l1_ok : checkDesubChildren certSigmaS1Tbl h3733_st (A0.setP 0 1) 1 T 1 d3752_l1 = true := checkDesubChildren_cons_of d3755_ok d3752_l2_ok
private def d3756 : DesubTree := (DG 0 0)
private theorem d3756_ok : checkDesubTree certSigmaS1Tbl h3733_st ((A0.setP 0 1).setS 1 0) d3756 = true := rfl
private def d3752_l0 : List DesubTree := d3756 :: d3752_l1
private theorem d3752_l0_ok : checkDesubChildren certSigmaS1Tbl h3733_st (A0.setP 0 1) 1 T 0 d3752_l0 = true := checkDesubChildren_cons_of d3756_ok d3752_l1_ok
private def d3752 : DesubTree := BS 1 d3752_l0
private theorem d3752_ok : checkDesubTree certSigmaS1Tbl h3733_st (A0.setP 0 1) d3752 = true := checkDesubTree_branchS_of rfl d3752_l0_ok
private def d3734_l1 : List DesubTree := d3752 :: d3734_l2
private theorem d3734_l1_ok : checkDesubChildren certSigmaS1Tbl h3733_st A0 0 F 1 d3734_l1 = true := checkDesubChildren_cons_of d3752_ok d3734_l2_ok
private def d3757 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3757_ok : checkDesubTree certSigmaS1Tbl h3733_st (A0.setP 0 0) d3757 = true := rfl
private def d3734_l0 : List DesubTree := d3757 :: d3734_l1
private theorem d3734_l0_ok : checkDesubChildren certSigmaS1Tbl h3733_st A0 0 F 0 d3734_l0 = true := checkDesubChildren_cons_of d3757_ok d3734_l1_ok
private def d3734 : DesubTree := BP 0 d3734_l0
private theorem d3734_ok : checkDesubTree certSigmaS1Tbl h3733_st A0 d3734 = true := checkDesubTree_branchP_of rfl d3734_l0_ok
private def h3733 : HereWit := HD d3734
private theorem h3733_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,T,F,F,T,F,F,T,T,F,F] h3733 = true := checkHereWit_deadDesub_of (st' := h3733_st) rfl d3734_ok
private def t3758 : ShortTree := PF
private theorem t3758_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,T,F,F,T,F,F,T,T,F,F,F] t3758 = true := rfl
private def h3760_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,T,F,F,T,F,F,T,T,F,F,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,F,T,T,F,F,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,F,F,T,T,F,F,T]] [] [])] 7)
private def d3761_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d3761_tl_ok : checkDesubChildren certSigmaS1Tbl h3760_st A0 0 F 8 d3761_tl = true := rfl
private def d3762 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3762_ok : checkDesubTree certSigmaS1Tbl h3760_st (A0.setP 0 7) d3762 = true := rfl
private def d3761_l7 : List DesubTree := d3762 :: d3761_tl
private theorem d3761_l7_ok : checkDesubChildren certSigmaS1Tbl h3760_st A0 0 F 7 d3761_l7 = true := checkDesubChildren_cons_of d3762_ok d3761_tl_ok
private def d3763 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3763_ok : checkDesubTree certSigmaS1Tbl h3760_st (A0.setP 0 6) d3763 = true := rfl
private def d3761_l6 : List DesubTree := d3763 :: d3761_l7
private theorem d3761_l6_ok : checkDesubChildren certSigmaS1Tbl h3760_st A0 0 F 6 d3761_l6 = true := checkDesubChildren_cons_of d3763_ok d3761_l7_ok
private def d3764 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3764_ok : checkDesubTree certSigmaS1Tbl h3760_st (A0.setP 0 5) d3764 = true := rfl
private def d3761_l5 : List DesubTree := d3764 :: d3761_l6
private theorem d3761_l5_ok : checkDesubChildren certSigmaS1Tbl h3760_st A0 0 F 5 d3761_l5 = true := checkDesubChildren_cons_of d3764_ok d3761_l6_ok
private def d3765 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d3765_ok : checkDesubTree certSigmaS1Tbl h3760_st (A0.setP 0 4) d3765 = true := rfl
private def d3761_l4 : List DesubTree := d3765 :: d3761_l5
private theorem d3761_l4_ok : checkDesubChildren certSigmaS1Tbl h3760_st A0 0 F 4 d3761_l4 = true := checkDesubChildren_cons_of d3765_ok d3761_l5_ok
private def d3766_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3766_tl_ok : checkDesubChildren certSigmaS1Tbl h3760_st (A0.setP 0 3) 1 T 5 d3766_tl = true := rfl
private def d3767 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3767_ok : checkDesubTree certSigmaS1Tbl h3760_st ((A0.setP 0 3).setS 1 4) d3767 = true := rfl
private def d3766_l4 : List DesubTree := d3767 :: d3766_tl
private theorem d3766_l4_ok : checkDesubChildren certSigmaS1Tbl h3760_st (A0.setP 0 3) 1 T 4 d3766_l4 = true := checkDesubChildren_cons_of d3767_ok d3766_tl_ok
private def d3768 : DesubTree := (DG 0 0)
private theorem d3768_ok : checkDesubTree certSigmaS1Tbl h3760_st ((A0.setP 0 3).setS 1 3) d3768 = true := rfl
private def d3766_l3 : List DesubTree := d3768 :: d3766_l4
private theorem d3766_l3_ok : checkDesubChildren certSigmaS1Tbl h3760_st (A0.setP 0 3) 1 T 3 d3766_l3 = true := checkDesubChildren_cons_of d3768_ok d3766_l4_ok
private def d3769 : DesubTree := (DG 0 0)
private theorem d3769_ok : checkDesubTree certSigmaS1Tbl h3760_st ((A0.setP 0 3).setS 1 2) d3769 = true := rfl
private def d3766_l2 : List DesubTree := d3769 :: d3766_l3
private theorem d3766_l2_ok : checkDesubChildren certSigmaS1Tbl h3760_st (A0.setP 0 3) 1 T 2 d3766_l2 = true := checkDesubChildren_cons_of d3769_ok d3766_l3_ok
private def d3770 : DesubTree := (DG 0 0)
private theorem d3770_ok : checkDesubTree certSigmaS1Tbl h3760_st ((A0.setP 0 3).setS 1 1) d3770 = true := rfl
private def d3766_l1 : List DesubTree := d3770 :: d3766_l2
private theorem d3766_l1_ok : checkDesubChildren certSigmaS1Tbl h3760_st (A0.setP 0 3) 1 T 1 d3766_l1 = true := checkDesubChildren_cons_of d3770_ok d3766_l2_ok
private def d3771 : DesubTree := (DG 0 0)
private theorem d3771_ok : checkDesubTree certSigmaS1Tbl h3760_st ((A0.setP 0 3).setS 1 0) d3771 = true := rfl
private def d3766_l0 : List DesubTree := d3771 :: d3766_l1
private theorem d3766_l0_ok : checkDesubChildren certSigmaS1Tbl h3760_st (A0.setP 0 3) 1 T 0 d3766_l0 = true := checkDesubChildren_cons_of d3771_ok d3766_l1_ok
private def d3766 : DesubTree := BS 1 d3766_l0
private theorem d3766_ok : checkDesubTree certSigmaS1Tbl h3760_st (A0.setP 0 3) d3766 = true := checkDesubTree_branchS_of rfl d3766_l0_ok
private def d3761_l3 : List DesubTree := d3766 :: d3761_l4
private theorem d3761_l3_ok : checkDesubChildren certSigmaS1Tbl h3760_st A0 0 F 3 d3761_l3 = true := checkDesubChildren_cons_of d3766_ok d3761_l4_ok
private def d3772_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d3772_tl_ok : checkDesubChildren certSigmaS1Tbl h3760_st (A0.setP 0 2) 1 T 6 d3772_tl = true := rfl
private def d3773 : DesubTree := (DG 0 0)
private theorem d3773_ok : checkDesubTree certSigmaS1Tbl h3760_st ((A0.setP 0 2).setS 1 5) d3773 = true := rfl
private def d3772_l5 : List DesubTree := d3773 :: d3772_tl
private theorem d3772_l5_ok : checkDesubChildren certSigmaS1Tbl h3760_st (A0.setP 0 2) 1 T 5 d3772_l5 = true := checkDesubChildren_cons_of d3773_ok d3772_tl_ok
private def d3774 : DesubTree := (DG 0 0)
private theorem d3774_ok : checkDesubTree certSigmaS1Tbl h3760_st ((A0.setP 0 2).setS 1 4) d3774 = true := rfl
private def d3772_l4 : List DesubTree := d3774 :: d3772_l5
private theorem d3772_l4_ok : checkDesubChildren certSigmaS1Tbl h3760_st (A0.setP 0 2) 1 T 4 d3772_l4 = true := checkDesubChildren_cons_of d3774_ok d3772_l5_ok
private def d3775 : DesubTree := (DG 0 0)
private theorem d3775_ok : checkDesubTree certSigmaS1Tbl h3760_st ((A0.setP 0 2).setS 1 3) d3775 = true := rfl
private def d3772_l3 : List DesubTree := d3775 :: d3772_l4
private theorem d3772_l3_ok : checkDesubChildren certSigmaS1Tbl h3760_st (A0.setP 0 2) 1 T 3 d3772_l3 = true := checkDesubChildren_cons_of d3775_ok d3772_l4_ok
private def d3776 : DesubTree := (DG 0 0)
private theorem d3776_ok : checkDesubTree certSigmaS1Tbl h3760_st ((A0.setP 0 2).setS 1 2) d3776 = true := rfl
private def d3772_l2 : List DesubTree := d3776 :: d3772_l3
private theorem d3772_l2_ok : checkDesubChildren certSigmaS1Tbl h3760_st (A0.setP 0 2) 1 T 2 d3772_l2 = true := checkDesubChildren_cons_of d3776_ok d3772_l3_ok
private def d3777 : DesubTree := (DG 0 0)
private theorem d3777_ok : checkDesubTree certSigmaS1Tbl h3760_st ((A0.setP 0 2).setS 1 1) d3777 = true := rfl
private def d3772_l1 : List DesubTree := d3777 :: d3772_l2
private theorem d3772_l1_ok : checkDesubChildren certSigmaS1Tbl h3760_st (A0.setP 0 2) 1 T 1 d3772_l1 = true := checkDesubChildren_cons_of d3777_ok d3772_l2_ok
private def d3778 : DesubTree := (DG 0 0)
private theorem d3778_ok : checkDesubTree certSigmaS1Tbl h3760_st ((A0.setP 0 2).setS 1 0) d3778 = true := rfl
private def d3772_l0 : List DesubTree := d3778 :: d3772_l1
private theorem d3772_l0_ok : checkDesubChildren certSigmaS1Tbl h3760_st (A0.setP 0 2) 1 T 0 d3772_l0 = true := checkDesubChildren_cons_of d3778_ok d3772_l1_ok
private def d3772 : DesubTree := BS 1 d3772_l0
private theorem d3772_ok : checkDesubTree certSigmaS1Tbl h3760_st (A0.setP 0 2) d3772 = true := checkDesubTree_branchS_of rfl d3772_l0_ok
private def d3761_l2 : List DesubTree := d3772 :: d3761_l3
private theorem d3761_l2_ok : checkDesubChildren certSigmaS1Tbl h3760_st A0 0 F 2 d3761_l2 = true := checkDesubChildren_cons_of d3772_ok d3761_l3_ok
private def d3779_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3779_tl_ok : checkDesubChildren certSigmaS1Tbl h3760_st (A0.setP 0 1) 1 T 4 d3779_tl = true := rfl
private def d3780 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3780_ok : checkDesubTree certSigmaS1Tbl h3760_st ((A0.setP 0 1).setS 1 3) d3780 = true := rfl
private def d3779_l3 : List DesubTree := d3780 :: d3779_tl
private theorem d3779_l3_ok : checkDesubChildren certSigmaS1Tbl h3760_st (A0.setP 0 1) 1 T 3 d3779_l3 = true := checkDesubChildren_cons_of d3780_ok d3779_tl_ok
private def d3781 : DesubTree := (DG 0 0)
private theorem d3781_ok : checkDesubTree certSigmaS1Tbl h3760_st ((A0.setP 0 1).setS 1 2) d3781 = true := rfl
private def d3779_l2 : List DesubTree := d3781 :: d3779_l3
private theorem d3779_l2_ok : checkDesubChildren certSigmaS1Tbl h3760_st (A0.setP 0 1) 1 T 2 d3779_l2 = true := checkDesubChildren_cons_of d3781_ok d3779_l3_ok
private def d3782 : DesubTree := (DG 0 0)
private theorem d3782_ok : checkDesubTree certSigmaS1Tbl h3760_st ((A0.setP 0 1).setS 1 1) d3782 = true := rfl
private def d3779_l1 : List DesubTree := d3782 :: d3779_l2
private theorem d3779_l1_ok : checkDesubChildren certSigmaS1Tbl h3760_st (A0.setP 0 1) 1 T 1 d3779_l1 = true := checkDesubChildren_cons_of d3782_ok d3779_l2_ok
private def d3783 : DesubTree := (DG 0 0)
private theorem d3783_ok : checkDesubTree certSigmaS1Tbl h3760_st ((A0.setP 0 1).setS 1 0) d3783 = true := rfl
private def d3779_l0 : List DesubTree := d3783 :: d3779_l1
private theorem d3779_l0_ok : checkDesubChildren certSigmaS1Tbl h3760_st (A0.setP 0 1) 1 T 0 d3779_l0 = true := checkDesubChildren_cons_of d3783_ok d3779_l1_ok
private def d3779 : DesubTree := BS 1 d3779_l0
private theorem d3779_ok : checkDesubTree certSigmaS1Tbl h3760_st (A0.setP 0 1) d3779 = true := checkDesubTree_branchS_of rfl d3779_l0_ok
private def d3761_l1 : List DesubTree := d3779 :: d3761_l2
private theorem d3761_l1_ok : checkDesubChildren certSigmaS1Tbl h3760_st A0 0 F 1 d3761_l1 = true := checkDesubChildren_cons_of d3779_ok d3761_l2_ok
private def d3784 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3784_ok : checkDesubTree certSigmaS1Tbl h3760_st (A0.setP 0 0) d3784 = true := rfl
private def d3761_l0 : List DesubTree := d3784 :: d3761_l1
private theorem d3761_l0_ok : checkDesubChildren certSigmaS1Tbl h3760_st A0 0 F 0 d3761_l0 = true := checkDesubChildren_cons_of d3784_ok d3761_l1_ok
private def d3761 : DesubTree := BP 0 d3761_l0
private theorem d3761_ok : checkDesubTree certSigmaS1Tbl h3760_st A0 d3761 = true := checkDesubTree_branchP_of rfl d3761_l0_ok
private def h3760 : HereWit := HD d3761
private theorem h3760_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,T,F,F,T,F,F,T,T,F,F,T] h3760 = true := checkHereWit_deadDesub_of (st' := h3760_st) rfl d3761_ok
private def t3759 : ShortTree := SL h3760
private theorem t3759_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,T,F,F,T,F,F,T,T,F,F,T] t3759 = true := checkShortTree_leaf_of rfl h3760_ok
private def t3732 : ShortTree := SN (some h3733) t3758 t3759
private theorem t3732_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,T,F,F,T,F,F,T,T,F,F] t3732 = true := checkShortTree_node_of h3733_ok t3758_ok t3759_ok
private def t3785 : ShortTree := PF
private theorem t3785_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,T,F,F,T,F,F,T,T,F,T] t3785 = true := rfl
private def t3706 : ShortTree := SN (some h3707) t3732 t3785
private theorem t3706_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,T,F,F,T,F,F,T,T,F] t3706 = true := checkShortTree_node_of h3707_ok t3732_ok t3785_ok
private def t3786 : ShortTree := PF
private theorem t3786_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,T,F,F,T,F,F,T,T,T] t3786 = true := rfl
private def t3680 : ShortTree := SN (some h3681) t3706 t3786
private theorem t3680_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,T,F,F,T,F,F,T,T] t3680 = true := checkShortTree_node_of h3681_ok t3706_ok t3786_ok
private def t3547 : ShortTree := SN (some h3548) t3573 t3680
private theorem t3547_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,T,F,F,T,F,F,T] t3547 = true := checkShortTree_node_of h3548_ok t3573_ok t3680_ok
private def t3544 : ShortTree := SN (some h3545) t3546 t3547
private theorem t3544_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,T,F,F,T,F,F] t3544 = true := checkShortTree_node_of h3545_ok t3546_ok t3547_ok
private def h3788_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,T,F,F,T,F,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,F,T]] [] [])] 7)
private def d3789_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d3789_tl_ok : checkDesubChildren certSigmaS1Tbl h3788_st A0 0 F 8 d3789_tl = true := rfl
private def d3790 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3790_ok : checkDesubTree certSigmaS1Tbl h3788_st (A0.setP 0 7) d3790 = true := rfl
private def d3789_l7 : List DesubTree := d3790 :: d3789_tl
private theorem d3789_l7_ok : checkDesubChildren certSigmaS1Tbl h3788_st A0 0 F 7 d3789_l7 = true := checkDesubChildren_cons_of d3790_ok d3789_tl_ok
private def d3791 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3791_ok : checkDesubTree certSigmaS1Tbl h3788_st (A0.setP 0 6) d3791 = true := rfl
private def d3789_l6 : List DesubTree := d3791 :: d3789_l7
private theorem d3789_l6_ok : checkDesubChildren certSigmaS1Tbl h3788_st A0 0 F 6 d3789_l6 = true := checkDesubChildren_cons_of d3791_ok d3789_l7_ok
private def d3792 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3792_ok : checkDesubTree certSigmaS1Tbl h3788_st (A0.setP 0 5) d3792 = true := rfl
private def d3789_l5 : List DesubTree := d3792 :: d3789_l6
private theorem d3789_l5_ok : checkDesubChildren certSigmaS1Tbl h3788_st A0 0 F 5 d3789_l5 = true := checkDesubChildren_cons_of d3792_ok d3789_l6_ok
private def d3793 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d3793_ok : checkDesubTree certSigmaS1Tbl h3788_st (A0.setP 0 4) d3793 = true := rfl
private def d3789_l4 : List DesubTree := d3793 :: d3789_l5
private theorem d3789_l4_ok : checkDesubChildren certSigmaS1Tbl h3788_st A0 0 F 4 d3789_l4 = true := checkDesubChildren_cons_of d3793_ok d3789_l5_ok
private def d3794_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3794_tl_ok : checkDesubChildren certSigmaS1Tbl h3788_st (A0.setP 0 3) 1 T 5 d3794_tl = true := rfl
private def d3795 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3795_ok : checkDesubTree certSigmaS1Tbl h3788_st ((A0.setP 0 3).setS 1 4) d3795 = true := rfl
private def d3794_l4 : List DesubTree := d3795 :: d3794_tl
private theorem d3794_l4_ok : checkDesubChildren certSigmaS1Tbl h3788_st (A0.setP 0 3) 1 T 4 d3794_l4 = true := checkDesubChildren_cons_of d3795_ok d3794_tl_ok
private def d3796 : DesubTree := (DG 0 0)
private theorem d3796_ok : checkDesubTree certSigmaS1Tbl h3788_st ((A0.setP 0 3).setS 1 3) d3796 = true := rfl
private def d3794_l3 : List DesubTree := d3796 :: d3794_l4
private theorem d3794_l3_ok : checkDesubChildren certSigmaS1Tbl h3788_st (A0.setP 0 3) 1 T 3 d3794_l3 = true := checkDesubChildren_cons_of d3796_ok d3794_l4_ok
private def d3797 : DesubTree := (DG 0 0)
private theorem d3797_ok : checkDesubTree certSigmaS1Tbl h3788_st ((A0.setP 0 3).setS 1 2) d3797 = true := rfl
private def d3794_l2 : List DesubTree := d3797 :: d3794_l3
private theorem d3794_l2_ok : checkDesubChildren certSigmaS1Tbl h3788_st (A0.setP 0 3) 1 T 2 d3794_l2 = true := checkDesubChildren_cons_of d3797_ok d3794_l3_ok
private def d3798 : DesubTree := (DG 0 0)
private theorem d3798_ok : checkDesubTree certSigmaS1Tbl h3788_st ((A0.setP 0 3).setS 1 1) d3798 = true := rfl
private def d3794_l1 : List DesubTree := d3798 :: d3794_l2
private theorem d3794_l1_ok : checkDesubChildren certSigmaS1Tbl h3788_st (A0.setP 0 3) 1 T 1 d3794_l1 = true := checkDesubChildren_cons_of d3798_ok d3794_l2_ok
private def d3799 : DesubTree := (DG 0 0)
private theorem d3799_ok : checkDesubTree certSigmaS1Tbl h3788_st ((A0.setP 0 3).setS 1 0) d3799 = true := rfl
private def d3794_l0 : List DesubTree := d3799 :: d3794_l1
private theorem d3794_l0_ok : checkDesubChildren certSigmaS1Tbl h3788_st (A0.setP 0 3) 1 T 0 d3794_l0 = true := checkDesubChildren_cons_of d3799_ok d3794_l1_ok
private def d3794 : DesubTree := BS 1 d3794_l0
private theorem d3794_ok : checkDesubTree certSigmaS1Tbl h3788_st (A0.setP 0 3) d3794 = true := checkDesubTree_branchS_of rfl d3794_l0_ok
private def d3789_l3 : List DesubTree := d3794 :: d3789_l4
private theorem d3789_l3_ok : checkDesubChildren certSigmaS1Tbl h3788_st A0 0 F 3 d3789_l3 = true := checkDesubChildren_cons_of d3794_ok d3789_l4_ok
private def d3800_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d3800_tl_ok : checkDesubChildren certSigmaS1Tbl h3788_st (A0.setP 0 2) 1 T 6 d3800_tl = true := rfl
private def d3801 : DesubTree := (DG 0 0)
private theorem d3801_ok : checkDesubTree certSigmaS1Tbl h3788_st ((A0.setP 0 2).setS 1 5) d3801 = true := rfl
private def d3800_l5 : List DesubTree := d3801 :: d3800_tl
private theorem d3800_l5_ok : checkDesubChildren certSigmaS1Tbl h3788_st (A0.setP 0 2) 1 T 5 d3800_l5 = true := checkDesubChildren_cons_of d3801_ok d3800_tl_ok
private def d3802 : DesubTree := (DG 0 0)
private theorem d3802_ok : checkDesubTree certSigmaS1Tbl h3788_st ((A0.setP 0 2).setS 1 4) d3802 = true := rfl
private def d3800_l4 : List DesubTree := d3802 :: d3800_l5
private theorem d3800_l4_ok : checkDesubChildren certSigmaS1Tbl h3788_st (A0.setP 0 2) 1 T 4 d3800_l4 = true := checkDesubChildren_cons_of d3802_ok d3800_l5_ok
private def d3803 : DesubTree := (DG 0 0)
private theorem d3803_ok : checkDesubTree certSigmaS1Tbl h3788_st ((A0.setP 0 2).setS 1 3) d3803 = true := rfl
private def d3800_l3 : List DesubTree := d3803 :: d3800_l4
private theorem d3800_l3_ok : checkDesubChildren certSigmaS1Tbl h3788_st (A0.setP 0 2) 1 T 3 d3800_l3 = true := checkDesubChildren_cons_of d3803_ok d3800_l4_ok
private def d3804 : DesubTree := (DG 0 0)
private theorem d3804_ok : checkDesubTree certSigmaS1Tbl h3788_st ((A0.setP 0 2).setS 1 2) d3804 = true := rfl
private def d3800_l2 : List DesubTree := d3804 :: d3800_l3
private theorem d3800_l2_ok : checkDesubChildren certSigmaS1Tbl h3788_st (A0.setP 0 2) 1 T 2 d3800_l2 = true := checkDesubChildren_cons_of d3804_ok d3800_l3_ok
private def d3805 : DesubTree := (DG 0 0)
private theorem d3805_ok : checkDesubTree certSigmaS1Tbl h3788_st ((A0.setP 0 2).setS 1 1) d3805 = true := rfl
private def d3800_l1 : List DesubTree := d3805 :: d3800_l2
private theorem d3800_l1_ok : checkDesubChildren certSigmaS1Tbl h3788_st (A0.setP 0 2) 1 T 1 d3800_l1 = true := checkDesubChildren_cons_of d3805_ok d3800_l2_ok
private def d3806 : DesubTree := (DG 0 0)
private theorem d3806_ok : checkDesubTree certSigmaS1Tbl h3788_st ((A0.setP 0 2).setS 1 0) d3806 = true := rfl
private def d3800_l0 : List DesubTree := d3806 :: d3800_l1
private theorem d3800_l0_ok : checkDesubChildren certSigmaS1Tbl h3788_st (A0.setP 0 2) 1 T 0 d3800_l0 = true := checkDesubChildren_cons_of d3806_ok d3800_l1_ok
private def d3800 : DesubTree := BS 1 d3800_l0
private theorem d3800_ok : checkDesubTree certSigmaS1Tbl h3788_st (A0.setP 0 2) d3800 = true := checkDesubTree_branchS_of rfl d3800_l0_ok
private def d3789_l2 : List DesubTree := d3800 :: d3789_l3
private theorem d3789_l2_ok : checkDesubChildren certSigmaS1Tbl h3788_st A0 0 F 2 d3789_l2 = true := checkDesubChildren_cons_of d3800_ok d3789_l3_ok
private def d3807_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3807_tl_ok : checkDesubChildren certSigmaS1Tbl h3788_st (A0.setP 0 1) 1 T 4 d3807_tl = true := rfl
private def d3808 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3808_ok : checkDesubTree certSigmaS1Tbl h3788_st ((A0.setP 0 1).setS 1 3) d3808 = true := rfl
private def d3807_l3 : List DesubTree := d3808 :: d3807_tl
private theorem d3807_l3_ok : checkDesubChildren certSigmaS1Tbl h3788_st (A0.setP 0 1) 1 T 3 d3807_l3 = true := checkDesubChildren_cons_of d3808_ok d3807_tl_ok
private def d3809 : DesubTree := (DG 0 0)
private theorem d3809_ok : checkDesubTree certSigmaS1Tbl h3788_st ((A0.setP 0 1).setS 1 2) d3809 = true := rfl
private def d3807_l2 : List DesubTree := d3809 :: d3807_l3
private theorem d3807_l2_ok : checkDesubChildren certSigmaS1Tbl h3788_st (A0.setP 0 1) 1 T 2 d3807_l2 = true := checkDesubChildren_cons_of d3809_ok d3807_l3_ok
private def d3810 : DesubTree := (DG 0 0)
private theorem d3810_ok : checkDesubTree certSigmaS1Tbl h3788_st ((A0.setP 0 1).setS 1 1) d3810 = true := rfl
private def d3807_l1 : List DesubTree := d3810 :: d3807_l2
private theorem d3807_l1_ok : checkDesubChildren certSigmaS1Tbl h3788_st (A0.setP 0 1) 1 T 1 d3807_l1 = true := checkDesubChildren_cons_of d3810_ok d3807_l2_ok
private def d3811 : DesubTree := (DG 0 0)
private theorem d3811_ok : checkDesubTree certSigmaS1Tbl h3788_st ((A0.setP 0 1).setS 1 0) d3811 = true := rfl
private def d3807_l0 : List DesubTree := d3811 :: d3807_l1
private theorem d3807_l0_ok : checkDesubChildren certSigmaS1Tbl h3788_st (A0.setP 0 1) 1 T 0 d3807_l0 = true := checkDesubChildren_cons_of d3811_ok d3807_l1_ok
private def d3807 : DesubTree := BS 1 d3807_l0
private theorem d3807_ok : checkDesubTree certSigmaS1Tbl h3788_st (A0.setP 0 1) d3807 = true := checkDesubTree_branchS_of rfl d3807_l0_ok
private def d3789_l1 : List DesubTree := d3807 :: d3789_l2
private theorem d3789_l1_ok : checkDesubChildren certSigmaS1Tbl h3788_st A0 0 F 1 d3789_l1 = true := checkDesubChildren_cons_of d3807_ok d3789_l2_ok
private def d3812 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3812_ok : checkDesubTree certSigmaS1Tbl h3788_st (A0.setP 0 0) d3812 = true := rfl
private def d3789_l0 : List DesubTree := d3812 :: d3789_l1
private theorem d3789_l0_ok : checkDesubChildren certSigmaS1Tbl h3788_st A0 0 F 0 d3789_l0 = true := checkDesubChildren_cons_of d3812_ok d3789_l1_ok
private def d3789 : DesubTree := BP 0 d3789_l0
private theorem d3789_ok : checkDesubTree certSigmaS1Tbl h3788_st A0 d3789 = true := checkDesubTree_branchP_of rfl d3789_l0_ok
private def h3788 : HereWit := HD d3789
private theorem h3788_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,T,F,F,T,F,T] h3788 = true := checkHereWit_deadDesub_of (st' := h3788_st) rfl d3789_ok
private def t3813 : ShortTree := PF
private theorem t3813_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,T,F,F,T,F,T,F] t3813 = true := rfl
private def h3815_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,T,F,F,T,F,T,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,T,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,F,T,T]] [] [])] 7)
private def d3816_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d3816_tl_ok : checkDesubChildren certSigmaS1Tbl h3815_st A0 0 F 8 d3816_tl = true := rfl
private def d3817 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3817_ok : checkDesubTree certSigmaS1Tbl h3815_st (A0.setP 0 7) d3817 = true := rfl
private def d3816_l7 : List DesubTree := d3817 :: d3816_tl
private theorem d3816_l7_ok : checkDesubChildren certSigmaS1Tbl h3815_st A0 0 F 7 d3816_l7 = true := checkDesubChildren_cons_of d3817_ok d3816_tl_ok
private def d3818 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3818_ok : checkDesubTree certSigmaS1Tbl h3815_st (A0.setP 0 6) d3818 = true := rfl
private def d3816_l6 : List DesubTree := d3818 :: d3816_l7
private theorem d3816_l6_ok : checkDesubChildren certSigmaS1Tbl h3815_st A0 0 F 6 d3816_l6 = true := checkDesubChildren_cons_of d3818_ok d3816_l7_ok
private def d3819 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3819_ok : checkDesubTree certSigmaS1Tbl h3815_st (A0.setP 0 5) d3819 = true := rfl
private def d3816_l5 : List DesubTree := d3819 :: d3816_l6
private theorem d3816_l5_ok : checkDesubChildren certSigmaS1Tbl h3815_st A0 0 F 5 d3816_l5 = true := checkDesubChildren_cons_of d3819_ok d3816_l6_ok
private def d3820 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d3820_ok : checkDesubTree certSigmaS1Tbl h3815_st (A0.setP 0 4) d3820 = true := rfl
private def d3816_l4 : List DesubTree := d3820 :: d3816_l5
private theorem d3816_l4_ok : checkDesubChildren certSigmaS1Tbl h3815_st A0 0 F 4 d3816_l4 = true := checkDesubChildren_cons_of d3820_ok d3816_l5_ok
private def d3821_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3821_tl_ok : checkDesubChildren certSigmaS1Tbl h3815_st (A0.setP 0 3) 1 T 5 d3821_tl = true := rfl
private def d3822 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3822_ok : checkDesubTree certSigmaS1Tbl h3815_st ((A0.setP 0 3).setS 1 4) d3822 = true := rfl
private def d3821_l4 : List DesubTree := d3822 :: d3821_tl
private theorem d3821_l4_ok : checkDesubChildren certSigmaS1Tbl h3815_st (A0.setP 0 3) 1 T 4 d3821_l4 = true := checkDesubChildren_cons_of d3822_ok d3821_tl_ok
private def d3823 : DesubTree := (DG 0 0)
private theorem d3823_ok : checkDesubTree certSigmaS1Tbl h3815_st ((A0.setP 0 3).setS 1 3) d3823 = true := rfl
private def d3821_l3 : List DesubTree := d3823 :: d3821_l4
private theorem d3821_l3_ok : checkDesubChildren certSigmaS1Tbl h3815_st (A0.setP 0 3) 1 T 3 d3821_l3 = true := checkDesubChildren_cons_of d3823_ok d3821_l4_ok
private def d3824 : DesubTree := (DG 0 0)
private theorem d3824_ok : checkDesubTree certSigmaS1Tbl h3815_st ((A0.setP 0 3).setS 1 2) d3824 = true := rfl
private def d3821_l2 : List DesubTree := d3824 :: d3821_l3
private theorem d3821_l2_ok : checkDesubChildren certSigmaS1Tbl h3815_st (A0.setP 0 3) 1 T 2 d3821_l2 = true := checkDesubChildren_cons_of d3824_ok d3821_l3_ok
private def d3825 : DesubTree := (DG 0 0)
private theorem d3825_ok : checkDesubTree certSigmaS1Tbl h3815_st ((A0.setP 0 3).setS 1 1) d3825 = true := rfl
private def d3821_l1 : List DesubTree := d3825 :: d3821_l2
private theorem d3821_l1_ok : checkDesubChildren certSigmaS1Tbl h3815_st (A0.setP 0 3) 1 T 1 d3821_l1 = true := checkDesubChildren_cons_of d3825_ok d3821_l2_ok
private def d3826 : DesubTree := (DG 0 0)
private theorem d3826_ok : checkDesubTree certSigmaS1Tbl h3815_st ((A0.setP 0 3).setS 1 0) d3826 = true := rfl
private def d3821_l0 : List DesubTree := d3826 :: d3821_l1
private theorem d3821_l0_ok : checkDesubChildren certSigmaS1Tbl h3815_st (A0.setP 0 3) 1 T 0 d3821_l0 = true := checkDesubChildren_cons_of d3826_ok d3821_l1_ok
private def d3821 : DesubTree := BS 1 d3821_l0
private theorem d3821_ok : checkDesubTree certSigmaS1Tbl h3815_st (A0.setP 0 3) d3821 = true := checkDesubTree_branchS_of rfl d3821_l0_ok
private def d3816_l3 : List DesubTree := d3821 :: d3816_l4
private theorem d3816_l3_ok : checkDesubChildren certSigmaS1Tbl h3815_st A0 0 F 3 d3816_l3 = true := checkDesubChildren_cons_of d3821_ok d3816_l4_ok
private def d3827_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d3827_tl_ok : checkDesubChildren certSigmaS1Tbl h3815_st (A0.setP 0 2) 1 T 6 d3827_tl = true := rfl
private def d3828 : DesubTree := (DG 0 0)
private theorem d3828_ok : checkDesubTree certSigmaS1Tbl h3815_st ((A0.setP 0 2).setS 1 5) d3828 = true := rfl
private def d3827_l5 : List DesubTree := d3828 :: d3827_tl
private theorem d3827_l5_ok : checkDesubChildren certSigmaS1Tbl h3815_st (A0.setP 0 2) 1 T 5 d3827_l5 = true := checkDesubChildren_cons_of d3828_ok d3827_tl_ok
private def d3829 : DesubTree := (DG 0 0)
private theorem d3829_ok : checkDesubTree certSigmaS1Tbl h3815_st ((A0.setP 0 2).setS 1 4) d3829 = true := rfl
private def d3827_l4 : List DesubTree := d3829 :: d3827_l5
private theorem d3827_l4_ok : checkDesubChildren certSigmaS1Tbl h3815_st (A0.setP 0 2) 1 T 4 d3827_l4 = true := checkDesubChildren_cons_of d3829_ok d3827_l5_ok
private def d3830 : DesubTree := (DG 0 0)
private theorem d3830_ok : checkDesubTree certSigmaS1Tbl h3815_st ((A0.setP 0 2).setS 1 3) d3830 = true := rfl
private def d3827_l3 : List DesubTree := d3830 :: d3827_l4
private theorem d3827_l3_ok : checkDesubChildren certSigmaS1Tbl h3815_st (A0.setP 0 2) 1 T 3 d3827_l3 = true := checkDesubChildren_cons_of d3830_ok d3827_l4_ok
private def d3831 : DesubTree := (DG 0 0)
private theorem d3831_ok : checkDesubTree certSigmaS1Tbl h3815_st ((A0.setP 0 2).setS 1 2) d3831 = true := rfl
private def d3827_l2 : List DesubTree := d3831 :: d3827_l3
private theorem d3827_l2_ok : checkDesubChildren certSigmaS1Tbl h3815_st (A0.setP 0 2) 1 T 2 d3827_l2 = true := checkDesubChildren_cons_of d3831_ok d3827_l3_ok
private def d3832 : DesubTree := (DG 0 0)
private theorem d3832_ok : checkDesubTree certSigmaS1Tbl h3815_st ((A0.setP 0 2).setS 1 1) d3832 = true := rfl
private def d3827_l1 : List DesubTree := d3832 :: d3827_l2
private theorem d3827_l1_ok : checkDesubChildren certSigmaS1Tbl h3815_st (A0.setP 0 2) 1 T 1 d3827_l1 = true := checkDesubChildren_cons_of d3832_ok d3827_l2_ok
private def d3833 : DesubTree := (DG 0 0)
private theorem d3833_ok : checkDesubTree certSigmaS1Tbl h3815_st ((A0.setP 0 2).setS 1 0) d3833 = true := rfl
private def d3827_l0 : List DesubTree := d3833 :: d3827_l1
private theorem d3827_l0_ok : checkDesubChildren certSigmaS1Tbl h3815_st (A0.setP 0 2) 1 T 0 d3827_l0 = true := checkDesubChildren_cons_of d3833_ok d3827_l1_ok
private def d3827 : DesubTree := BS 1 d3827_l0
private theorem d3827_ok : checkDesubTree certSigmaS1Tbl h3815_st (A0.setP 0 2) d3827 = true := checkDesubTree_branchS_of rfl d3827_l0_ok
private def d3816_l2 : List DesubTree := d3827 :: d3816_l3
private theorem d3816_l2_ok : checkDesubChildren certSigmaS1Tbl h3815_st A0 0 F 2 d3816_l2 = true := checkDesubChildren_cons_of d3827_ok d3816_l3_ok
private def d3834_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3834_tl_ok : checkDesubChildren certSigmaS1Tbl h3815_st (A0.setP 0 1) 1 T 4 d3834_tl = true := rfl
private def d3835 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3835_ok : checkDesubTree certSigmaS1Tbl h3815_st ((A0.setP 0 1).setS 1 3) d3835 = true := rfl
private def d3834_l3 : List DesubTree := d3835 :: d3834_tl
private theorem d3834_l3_ok : checkDesubChildren certSigmaS1Tbl h3815_st (A0.setP 0 1) 1 T 3 d3834_l3 = true := checkDesubChildren_cons_of d3835_ok d3834_tl_ok
private def d3836 : DesubTree := (DG 0 0)
private theorem d3836_ok : checkDesubTree certSigmaS1Tbl h3815_st ((A0.setP 0 1).setS 1 2) d3836 = true := rfl
private def d3834_l2 : List DesubTree := d3836 :: d3834_l3
private theorem d3834_l2_ok : checkDesubChildren certSigmaS1Tbl h3815_st (A0.setP 0 1) 1 T 2 d3834_l2 = true := checkDesubChildren_cons_of d3836_ok d3834_l3_ok
private def d3837 : DesubTree := (DG 0 0)
private theorem d3837_ok : checkDesubTree certSigmaS1Tbl h3815_st ((A0.setP 0 1).setS 1 1) d3837 = true := rfl
private def d3834_l1 : List DesubTree := d3837 :: d3834_l2
private theorem d3834_l1_ok : checkDesubChildren certSigmaS1Tbl h3815_st (A0.setP 0 1) 1 T 1 d3834_l1 = true := checkDesubChildren_cons_of d3837_ok d3834_l2_ok
private def d3838 : DesubTree := (DG 0 0)
private theorem d3838_ok : checkDesubTree certSigmaS1Tbl h3815_st ((A0.setP 0 1).setS 1 0) d3838 = true := rfl
private def d3834_l0 : List DesubTree := d3838 :: d3834_l1
private theorem d3834_l0_ok : checkDesubChildren certSigmaS1Tbl h3815_st (A0.setP 0 1) 1 T 0 d3834_l0 = true := checkDesubChildren_cons_of d3838_ok d3834_l1_ok
private def d3834 : DesubTree := BS 1 d3834_l0
private theorem d3834_ok : checkDesubTree certSigmaS1Tbl h3815_st (A0.setP 0 1) d3834 = true := checkDesubTree_branchS_of rfl d3834_l0_ok
private def d3816_l1 : List DesubTree := d3834 :: d3816_l2
private theorem d3816_l1_ok : checkDesubChildren certSigmaS1Tbl h3815_st A0 0 F 1 d3816_l1 = true := checkDesubChildren_cons_of d3834_ok d3816_l2_ok
private def d3839 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3839_ok : checkDesubTree certSigmaS1Tbl h3815_st (A0.setP 0 0) d3839 = true := rfl
private def d3816_l0 : List DesubTree := d3839 :: d3816_l1
private theorem d3816_l0_ok : checkDesubChildren certSigmaS1Tbl h3815_st A0 0 F 0 d3816_l0 = true := checkDesubChildren_cons_of d3839_ok d3816_l1_ok
private def d3816 : DesubTree := BP 0 d3816_l0
private theorem d3816_ok : checkDesubTree certSigmaS1Tbl h3815_st A0 d3816 = true := checkDesubTree_branchP_of rfl d3816_l0_ok
private def h3815 : HereWit := HD d3816
private theorem h3815_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,T,F,F,T,F,T,T] h3815 = true := checkHereWit_deadDesub_of (st' := h3815_st) rfl d3816_ok
private def h3841_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,T,F,F,T,F,T,T,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,T,T,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,F,T,T,F]] [] [])] 7)
private def d3842_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d3842_tl_ok : checkDesubChildren certSigmaS1Tbl h3841_st A0 0 F 8 d3842_tl = true := rfl
private def d3843 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3843_ok : checkDesubTree certSigmaS1Tbl h3841_st (A0.setP 0 7) d3843 = true := rfl
private def d3842_l7 : List DesubTree := d3843 :: d3842_tl
private theorem d3842_l7_ok : checkDesubChildren certSigmaS1Tbl h3841_st A0 0 F 7 d3842_l7 = true := checkDesubChildren_cons_of d3843_ok d3842_tl_ok
private def d3844 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3844_ok : checkDesubTree certSigmaS1Tbl h3841_st (A0.setP 0 6) d3844 = true := rfl
private def d3842_l6 : List DesubTree := d3844 :: d3842_l7
private theorem d3842_l6_ok : checkDesubChildren certSigmaS1Tbl h3841_st A0 0 F 6 d3842_l6 = true := checkDesubChildren_cons_of d3844_ok d3842_l7_ok
private def d3845 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3845_ok : checkDesubTree certSigmaS1Tbl h3841_st (A0.setP 0 5) d3845 = true := rfl
private def d3842_l5 : List DesubTree := d3845 :: d3842_l6
private theorem d3842_l5_ok : checkDesubChildren certSigmaS1Tbl h3841_st A0 0 F 5 d3842_l5 = true := checkDesubChildren_cons_of d3845_ok d3842_l6_ok
private def d3846 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d3846_ok : checkDesubTree certSigmaS1Tbl h3841_st (A0.setP 0 4) d3846 = true := rfl
private def d3842_l4 : List DesubTree := d3846 :: d3842_l5
private theorem d3842_l4_ok : checkDesubChildren certSigmaS1Tbl h3841_st A0 0 F 4 d3842_l4 = true := checkDesubChildren_cons_of d3846_ok d3842_l5_ok
private def d3847_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3847_tl_ok : checkDesubChildren certSigmaS1Tbl h3841_st (A0.setP 0 3) 1 T 5 d3847_tl = true := rfl
private def d3848 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3848_ok : checkDesubTree certSigmaS1Tbl h3841_st ((A0.setP 0 3).setS 1 4) d3848 = true := rfl
private def d3847_l4 : List DesubTree := d3848 :: d3847_tl
private theorem d3847_l4_ok : checkDesubChildren certSigmaS1Tbl h3841_st (A0.setP 0 3) 1 T 4 d3847_l4 = true := checkDesubChildren_cons_of d3848_ok d3847_tl_ok
private def d3849 : DesubTree := (DG 0 0)
private theorem d3849_ok : checkDesubTree certSigmaS1Tbl h3841_st ((A0.setP 0 3).setS 1 3) d3849 = true := rfl
private def d3847_l3 : List DesubTree := d3849 :: d3847_l4
private theorem d3847_l3_ok : checkDesubChildren certSigmaS1Tbl h3841_st (A0.setP 0 3) 1 T 3 d3847_l3 = true := checkDesubChildren_cons_of d3849_ok d3847_l4_ok
private def d3850 : DesubTree := (DG 0 0)
private theorem d3850_ok : checkDesubTree certSigmaS1Tbl h3841_st ((A0.setP 0 3).setS 1 2) d3850 = true := rfl
private def d3847_l2 : List DesubTree := d3850 :: d3847_l3
private theorem d3847_l2_ok : checkDesubChildren certSigmaS1Tbl h3841_st (A0.setP 0 3) 1 T 2 d3847_l2 = true := checkDesubChildren_cons_of d3850_ok d3847_l3_ok
private def d3851 : DesubTree := (DG 0 0)
private theorem d3851_ok : checkDesubTree certSigmaS1Tbl h3841_st ((A0.setP 0 3).setS 1 1) d3851 = true := rfl
private def d3847_l1 : List DesubTree := d3851 :: d3847_l2
private theorem d3847_l1_ok : checkDesubChildren certSigmaS1Tbl h3841_st (A0.setP 0 3) 1 T 1 d3847_l1 = true := checkDesubChildren_cons_of d3851_ok d3847_l2_ok
private def d3852 : DesubTree := (DG 0 0)
private theorem d3852_ok : checkDesubTree certSigmaS1Tbl h3841_st ((A0.setP 0 3).setS 1 0) d3852 = true := rfl
private def d3847_l0 : List DesubTree := d3852 :: d3847_l1
private theorem d3847_l0_ok : checkDesubChildren certSigmaS1Tbl h3841_st (A0.setP 0 3) 1 T 0 d3847_l0 = true := checkDesubChildren_cons_of d3852_ok d3847_l1_ok
private def d3847 : DesubTree := BS 1 d3847_l0
private theorem d3847_ok : checkDesubTree certSigmaS1Tbl h3841_st (A0.setP 0 3) d3847 = true := checkDesubTree_branchS_of rfl d3847_l0_ok
private def d3842_l3 : List DesubTree := d3847 :: d3842_l4
private theorem d3842_l3_ok : checkDesubChildren certSigmaS1Tbl h3841_st A0 0 F 3 d3842_l3 = true := checkDesubChildren_cons_of d3847_ok d3842_l4_ok
private def d3853_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d3853_tl_ok : checkDesubChildren certSigmaS1Tbl h3841_st (A0.setP 0 2) 1 T 6 d3853_tl = true := rfl
private def d3854 : DesubTree := (DG 0 0)
private theorem d3854_ok : checkDesubTree certSigmaS1Tbl h3841_st ((A0.setP 0 2).setS 1 5) d3854 = true := rfl
private def d3853_l5 : List DesubTree := d3854 :: d3853_tl
private theorem d3853_l5_ok : checkDesubChildren certSigmaS1Tbl h3841_st (A0.setP 0 2) 1 T 5 d3853_l5 = true := checkDesubChildren_cons_of d3854_ok d3853_tl_ok
private def d3855 : DesubTree := (DG 0 0)
private theorem d3855_ok : checkDesubTree certSigmaS1Tbl h3841_st ((A0.setP 0 2).setS 1 4) d3855 = true := rfl
private def d3853_l4 : List DesubTree := d3855 :: d3853_l5
private theorem d3853_l4_ok : checkDesubChildren certSigmaS1Tbl h3841_st (A0.setP 0 2) 1 T 4 d3853_l4 = true := checkDesubChildren_cons_of d3855_ok d3853_l5_ok
private def d3856 : DesubTree := (DG 0 0)
private theorem d3856_ok : checkDesubTree certSigmaS1Tbl h3841_st ((A0.setP 0 2).setS 1 3) d3856 = true := rfl
private def d3853_l3 : List DesubTree := d3856 :: d3853_l4
private theorem d3853_l3_ok : checkDesubChildren certSigmaS1Tbl h3841_st (A0.setP 0 2) 1 T 3 d3853_l3 = true := checkDesubChildren_cons_of d3856_ok d3853_l4_ok
private def d3857 : DesubTree := (DG 0 0)
private theorem d3857_ok : checkDesubTree certSigmaS1Tbl h3841_st ((A0.setP 0 2).setS 1 2) d3857 = true := rfl
private def d3853_l2 : List DesubTree := d3857 :: d3853_l3
private theorem d3853_l2_ok : checkDesubChildren certSigmaS1Tbl h3841_st (A0.setP 0 2) 1 T 2 d3853_l2 = true := checkDesubChildren_cons_of d3857_ok d3853_l3_ok
private def d3858 : DesubTree := (DG 0 0)
private theorem d3858_ok : checkDesubTree certSigmaS1Tbl h3841_st ((A0.setP 0 2).setS 1 1) d3858 = true := rfl
private def d3853_l1 : List DesubTree := d3858 :: d3853_l2
private theorem d3853_l1_ok : checkDesubChildren certSigmaS1Tbl h3841_st (A0.setP 0 2) 1 T 1 d3853_l1 = true := checkDesubChildren_cons_of d3858_ok d3853_l2_ok
private def d3859 : DesubTree := (DG 0 0)
private theorem d3859_ok : checkDesubTree certSigmaS1Tbl h3841_st ((A0.setP 0 2).setS 1 0) d3859 = true := rfl
private def d3853_l0 : List DesubTree := d3859 :: d3853_l1
private theorem d3853_l0_ok : checkDesubChildren certSigmaS1Tbl h3841_st (A0.setP 0 2) 1 T 0 d3853_l0 = true := checkDesubChildren_cons_of d3859_ok d3853_l1_ok
private def d3853 : DesubTree := BS 1 d3853_l0
private theorem d3853_ok : checkDesubTree certSigmaS1Tbl h3841_st (A0.setP 0 2) d3853 = true := checkDesubTree_branchS_of rfl d3853_l0_ok
private def d3842_l2 : List DesubTree := d3853 :: d3842_l3
private theorem d3842_l2_ok : checkDesubChildren certSigmaS1Tbl h3841_st A0 0 F 2 d3842_l2 = true := checkDesubChildren_cons_of d3853_ok d3842_l3_ok
private def d3860_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3860_tl_ok : checkDesubChildren certSigmaS1Tbl h3841_st (A0.setP 0 1) 1 T 4 d3860_tl = true := rfl
private def d3861 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3861_ok : checkDesubTree certSigmaS1Tbl h3841_st ((A0.setP 0 1).setS 1 3) d3861 = true := rfl
private def d3860_l3 : List DesubTree := d3861 :: d3860_tl
private theorem d3860_l3_ok : checkDesubChildren certSigmaS1Tbl h3841_st (A0.setP 0 1) 1 T 3 d3860_l3 = true := checkDesubChildren_cons_of d3861_ok d3860_tl_ok
private def d3862 : DesubTree := (DG 0 0)
private theorem d3862_ok : checkDesubTree certSigmaS1Tbl h3841_st ((A0.setP 0 1).setS 1 2) d3862 = true := rfl
private def d3860_l2 : List DesubTree := d3862 :: d3860_l3
private theorem d3860_l2_ok : checkDesubChildren certSigmaS1Tbl h3841_st (A0.setP 0 1) 1 T 2 d3860_l2 = true := checkDesubChildren_cons_of d3862_ok d3860_l3_ok
private def d3863 : DesubTree := (DG 0 0)
private theorem d3863_ok : checkDesubTree certSigmaS1Tbl h3841_st ((A0.setP 0 1).setS 1 1) d3863 = true := rfl
private def d3860_l1 : List DesubTree := d3863 :: d3860_l2
private theorem d3860_l1_ok : checkDesubChildren certSigmaS1Tbl h3841_st (A0.setP 0 1) 1 T 1 d3860_l1 = true := checkDesubChildren_cons_of d3863_ok d3860_l2_ok
private def d3864 : DesubTree := (DG 0 0)
private theorem d3864_ok : checkDesubTree certSigmaS1Tbl h3841_st ((A0.setP 0 1).setS 1 0) d3864 = true := rfl
private def d3860_l0 : List DesubTree := d3864 :: d3860_l1
private theorem d3860_l0_ok : checkDesubChildren certSigmaS1Tbl h3841_st (A0.setP 0 1) 1 T 0 d3860_l0 = true := checkDesubChildren_cons_of d3864_ok d3860_l1_ok
private def d3860 : DesubTree := BS 1 d3860_l0
private theorem d3860_ok : checkDesubTree certSigmaS1Tbl h3841_st (A0.setP 0 1) d3860 = true := checkDesubTree_branchS_of rfl d3860_l0_ok
private def d3842_l1 : List DesubTree := d3860 :: d3842_l2
private theorem d3842_l1_ok : checkDesubChildren certSigmaS1Tbl h3841_st A0 0 F 1 d3842_l1 = true := checkDesubChildren_cons_of d3860_ok d3842_l2_ok
private def d3865 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3865_ok : checkDesubTree certSigmaS1Tbl h3841_st (A0.setP 0 0) d3865 = true := rfl
private def d3842_l0 : List DesubTree := d3865 :: d3842_l1
private theorem d3842_l0_ok : checkDesubChildren certSigmaS1Tbl h3841_st A0 0 F 0 d3842_l0 = true := checkDesubChildren_cons_of d3865_ok d3842_l1_ok
private def d3842 : DesubTree := BP 0 d3842_l0
private theorem d3842_ok : checkDesubTree certSigmaS1Tbl h3841_st A0 d3842 = true := checkDesubTree_branchP_of rfl d3842_l0_ok
private def h3841 : HereWit := HD d3842
private theorem h3841_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,T,F,F,T,F,T,T,F] h3841 = true := checkHereWit_deadDesub_of (st' := h3841_st) rfl d3842_ok
private def h3867_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F]] [] [])] 7)
private def d3868_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d3868_tl_ok : checkDesubChildren certSigmaS1Tbl h3867_st A0 0 F 8 d3868_tl = true := rfl
private def d3869 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3869_ok : checkDesubTree certSigmaS1Tbl h3867_st (A0.setP 0 7) d3869 = true := rfl
private def d3868_l7 : List DesubTree := d3869 :: d3868_tl
private theorem d3868_l7_ok : checkDesubChildren certSigmaS1Tbl h3867_st A0 0 F 7 d3868_l7 = true := checkDesubChildren_cons_of d3869_ok d3868_tl_ok
private def d3870 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3870_ok : checkDesubTree certSigmaS1Tbl h3867_st (A0.setP 0 6) d3870 = true := rfl
private def d3868_l6 : List DesubTree := d3870 :: d3868_l7
private theorem d3868_l6_ok : checkDesubChildren certSigmaS1Tbl h3867_st A0 0 F 6 d3868_l6 = true := checkDesubChildren_cons_of d3870_ok d3868_l7_ok
private def d3871 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3871_ok : checkDesubTree certSigmaS1Tbl h3867_st (A0.setP 0 5) d3871 = true := rfl
private def d3868_l5 : List DesubTree := d3871 :: d3868_l6
private theorem d3868_l5_ok : checkDesubChildren certSigmaS1Tbl h3867_st A0 0 F 5 d3868_l5 = true := checkDesubChildren_cons_of d3871_ok d3868_l6_ok
private def d3872 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d3872_ok : checkDesubTree certSigmaS1Tbl h3867_st (A0.setP 0 4) d3872 = true := rfl
private def d3868_l4 : List DesubTree := d3872 :: d3868_l5
private theorem d3868_l4_ok : checkDesubChildren certSigmaS1Tbl h3867_st A0 0 F 4 d3868_l4 = true := checkDesubChildren_cons_of d3872_ok d3868_l5_ok
private def d3873_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3873_tl_ok : checkDesubChildren certSigmaS1Tbl h3867_st (A0.setP 0 3) 1 T 5 d3873_tl = true := rfl
private def d3874 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3874_ok : checkDesubTree certSigmaS1Tbl h3867_st ((A0.setP 0 3).setS 1 4) d3874 = true := rfl
private def d3873_l4 : List DesubTree := d3874 :: d3873_tl
private theorem d3873_l4_ok : checkDesubChildren certSigmaS1Tbl h3867_st (A0.setP 0 3) 1 T 4 d3873_l4 = true := checkDesubChildren_cons_of d3874_ok d3873_tl_ok
private def d3875 : DesubTree := (DG 0 0)
private theorem d3875_ok : checkDesubTree certSigmaS1Tbl h3867_st ((A0.setP 0 3).setS 1 3) d3875 = true := rfl
private def d3873_l3 : List DesubTree := d3875 :: d3873_l4
private theorem d3873_l3_ok : checkDesubChildren certSigmaS1Tbl h3867_st (A0.setP 0 3) 1 T 3 d3873_l3 = true := checkDesubChildren_cons_of d3875_ok d3873_l4_ok
private def d3876 : DesubTree := (DG 0 0)
private theorem d3876_ok : checkDesubTree certSigmaS1Tbl h3867_st ((A0.setP 0 3).setS 1 2) d3876 = true := rfl
private def d3873_l2 : List DesubTree := d3876 :: d3873_l3
private theorem d3873_l2_ok : checkDesubChildren certSigmaS1Tbl h3867_st (A0.setP 0 3) 1 T 2 d3873_l2 = true := checkDesubChildren_cons_of d3876_ok d3873_l3_ok
private def d3877 : DesubTree := (DG 0 0)
private theorem d3877_ok : checkDesubTree certSigmaS1Tbl h3867_st ((A0.setP 0 3).setS 1 1) d3877 = true := rfl
private def d3873_l1 : List DesubTree := d3877 :: d3873_l2
private theorem d3873_l1_ok : checkDesubChildren certSigmaS1Tbl h3867_st (A0.setP 0 3) 1 T 1 d3873_l1 = true := checkDesubChildren_cons_of d3877_ok d3873_l2_ok
private def d3878 : DesubTree := (DG 0 0)
private theorem d3878_ok : checkDesubTree certSigmaS1Tbl h3867_st ((A0.setP 0 3).setS 1 0) d3878 = true := rfl
private def d3873_l0 : List DesubTree := d3878 :: d3873_l1
private theorem d3873_l0_ok : checkDesubChildren certSigmaS1Tbl h3867_st (A0.setP 0 3) 1 T 0 d3873_l0 = true := checkDesubChildren_cons_of d3878_ok d3873_l1_ok
private def d3873 : DesubTree := BS 1 d3873_l0
private theorem d3873_ok : checkDesubTree certSigmaS1Tbl h3867_st (A0.setP 0 3) d3873 = true := checkDesubTree_branchS_of rfl d3873_l0_ok
private def d3868_l3 : List DesubTree := d3873 :: d3868_l4
private theorem d3868_l3_ok : checkDesubChildren certSigmaS1Tbl h3867_st A0 0 F 3 d3868_l3 = true := checkDesubChildren_cons_of d3873_ok d3868_l4_ok
private def d3879_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d3879_tl_ok : checkDesubChildren certSigmaS1Tbl h3867_st (A0.setP 0 2) 1 T 6 d3879_tl = true := rfl
private def d3880 : DesubTree := (DG 0 0)
private theorem d3880_ok : checkDesubTree certSigmaS1Tbl h3867_st ((A0.setP 0 2).setS 1 5) d3880 = true := rfl
private def d3879_l5 : List DesubTree := d3880 :: d3879_tl
private theorem d3879_l5_ok : checkDesubChildren certSigmaS1Tbl h3867_st (A0.setP 0 2) 1 T 5 d3879_l5 = true := checkDesubChildren_cons_of d3880_ok d3879_tl_ok
private def d3881 : DesubTree := (DG 0 0)
private theorem d3881_ok : checkDesubTree certSigmaS1Tbl h3867_st ((A0.setP 0 2).setS 1 4) d3881 = true := rfl
private def d3879_l4 : List DesubTree := d3881 :: d3879_l5
private theorem d3879_l4_ok : checkDesubChildren certSigmaS1Tbl h3867_st (A0.setP 0 2) 1 T 4 d3879_l4 = true := checkDesubChildren_cons_of d3881_ok d3879_l5_ok
private def d3882 : DesubTree := (DG 0 0)
private theorem d3882_ok : checkDesubTree certSigmaS1Tbl h3867_st ((A0.setP 0 2).setS 1 3) d3882 = true := rfl
private def d3879_l3 : List DesubTree := d3882 :: d3879_l4
private theorem d3879_l3_ok : checkDesubChildren certSigmaS1Tbl h3867_st (A0.setP 0 2) 1 T 3 d3879_l3 = true := checkDesubChildren_cons_of d3882_ok d3879_l4_ok
private def d3883 : DesubTree := (DG 0 0)
private theorem d3883_ok : checkDesubTree certSigmaS1Tbl h3867_st ((A0.setP 0 2).setS 1 2) d3883 = true := rfl
private def d3879_l2 : List DesubTree := d3883 :: d3879_l3
private theorem d3879_l2_ok : checkDesubChildren certSigmaS1Tbl h3867_st (A0.setP 0 2) 1 T 2 d3879_l2 = true := checkDesubChildren_cons_of d3883_ok d3879_l3_ok
private def d3884 : DesubTree := (DG 0 0)
private theorem d3884_ok : checkDesubTree certSigmaS1Tbl h3867_st ((A0.setP 0 2).setS 1 1) d3884 = true := rfl
private def d3879_l1 : List DesubTree := d3884 :: d3879_l2
private theorem d3879_l1_ok : checkDesubChildren certSigmaS1Tbl h3867_st (A0.setP 0 2) 1 T 1 d3879_l1 = true := checkDesubChildren_cons_of d3884_ok d3879_l2_ok
private def d3885 : DesubTree := (DG 0 0)
private theorem d3885_ok : checkDesubTree certSigmaS1Tbl h3867_st ((A0.setP 0 2).setS 1 0) d3885 = true := rfl
private def d3879_l0 : List DesubTree := d3885 :: d3879_l1
private theorem d3879_l0_ok : checkDesubChildren certSigmaS1Tbl h3867_st (A0.setP 0 2) 1 T 0 d3879_l0 = true := checkDesubChildren_cons_of d3885_ok d3879_l1_ok
private def d3879 : DesubTree := BS 1 d3879_l0
private theorem d3879_ok : checkDesubTree certSigmaS1Tbl h3867_st (A0.setP 0 2) d3879 = true := checkDesubTree_branchS_of rfl d3879_l0_ok
private def d3868_l2 : List DesubTree := d3879 :: d3868_l3
private theorem d3868_l2_ok : checkDesubChildren certSigmaS1Tbl h3867_st A0 0 F 2 d3868_l2 = true := checkDesubChildren_cons_of d3879_ok d3868_l3_ok
private def d3886_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3886_tl_ok : checkDesubChildren certSigmaS1Tbl h3867_st (A0.setP 0 1) 1 T 4 d3886_tl = true := rfl
private def d3887 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3887_ok : checkDesubTree certSigmaS1Tbl h3867_st ((A0.setP 0 1).setS 1 3) d3887 = true := rfl
private def d3886_l3 : List DesubTree := d3887 :: d3886_tl
private theorem d3886_l3_ok : checkDesubChildren certSigmaS1Tbl h3867_st (A0.setP 0 1) 1 T 3 d3886_l3 = true := checkDesubChildren_cons_of d3887_ok d3886_tl_ok
private def d3888 : DesubTree := (DG 0 0)
private theorem d3888_ok : checkDesubTree certSigmaS1Tbl h3867_st ((A0.setP 0 1).setS 1 2) d3888 = true := rfl
private def d3886_l2 : List DesubTree := d3888 :: d3886_l3
private theorem d3886_l2_ok : checkDesubChildren certSigmaS1Tbl h3867_st (A0.setP 0 1) 1 T 2 d3886_l2 = true := checkDesubChildren_cons_of d3888_ok d3886_l3_ok
private def d3889 : DesubTree := (DG 0 0)
private theorem d3889_ok : checkDesubTree certSigmaS1Tbl h3867_st ((A0.setP 0 1).setS 1 1) d3889 = true := rfl
private def d3886_l1 : List DesubTree := d3889 :: d3886_l2
private theorem d3886_l1_ok : checkDesubChildren certSigmaS1Tbl h3867_st (A0.setP 0 1) 1 T 1 d3886_l1 = true := checkDesubChildren_cons_of d3889_ok d3886_l2_ok
private def d3890 : DesubTree := (DG 0 0)
private theorem d3890_ok : checkDesubTree certSigmaS1Tbl h3867_st ((A0.setP 0 1).setS 1 0) d3890 = true := rfl
private def d3886_l0 : List DesubTree := d3890 :: d3886_l1
private theorem d3886_l0_ok : checkDesubChildren certSigmaS1Tbl h3867_st (A0.setP 0 1) 1 T 0 d3886_l0 = true := checkDesubChildren_cons_of d3890_ok d3886_l1_ok
private def d3886 : DesubTree := BS 1 d3886_l0
private theorem d3886_ok : checkDesubTree certSigmaS1Tbl h3867_st (A0.setP 0 1) d3886 = true := checkDesubTree_branchS_of rfl d3886_l0_ok
private def d3868_l1 : List DesubTree := d3886 :: d3868_l2
private theorem d3868_l1_ok : checkDesubChildren certSigmaS1Tbl h3867_st A0 0 F 1 d3868_l1 = true := checkDesubChildren_cons_of d3886_ok d3868_l2_ok
private def d3891 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3891_ok : checkDesubTree certSigmaS1Tbl h3867_st (A0.setP 0 0) d3891 = true := rfl
private def d3868_l0 : List DesubTree := d3891 :: d3868_l1
private theorem d3868_l0_ok : checkDesubChildren certSigmaS1Tbl h3867_st A0 0 F 0 d3868_l0 = true := checkDesubChildren_cons_of d3891_ok d3868_l1_ok
private def d3868 : DesubTree := BP 0 d3868_l0
private theorem d3868_ok : checkDesubTree certSigmaS1Tbl h3867_st A0 d3868 = true := checkDesubTree_branchP_of rfl d3868_l0_ok
private def h3867 : HereWit := HD d3868
private theorem h3867_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,T,F,F,T,F,T,T,F,F] h3867 = true := checkHereWit_deadDesub_of (st' := h3867_st) rfl d3868_ok
private def t3892 : ShortTree := PF
private theorem t3892_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,T,F,F,T,F,T,T,F,F,F] t3892 = true := rfl
private def h3894_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F,T]] [] [])] 7)
private def d3895_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d3895_tl_ok : checkDesubChildren certSigmaS1Tbl h3894_st A0 0 F 8 d3895_tl = true := rfl
private def d3896 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3896_ok : checkDesubTree certSigmaS1Tbl h3894_st (A0.setP 0 7) d3896 = true := rfl
private def d3895_l7 : List DesubTree := d3896 :: d3895_tl
private theorem d3895_l7_ok : checkDesubChildren certSigmaS1Tbl h3894_st A0 0 F 7 d3895_l7 = true := checkDesubChildren_cons_of d3896_ok d3895_tl_ok
private def d3897 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3897_ok : checkDesubTree certSigmaS1Tbl h3894_st (A0.setP 0 6) d3897 = true := rfl
private def d3895_l6 : List DesubTree := d3897 :: d3895_l7
private theorem d3895_l6_ok : checkDesubChildren certSigmaS1Tbl h3894_st A0 0 F 6 d3895_l6 = true := checkDesubChildren_cons_of d3897_ok d3895_l7_ok
private def d3898 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3898_ok : checkDesubTree certSigmaS1Tbl h3894_st (A0.setP 0 5) d3898 = true := rfl
private def d3895_l5 : List DesubTree := d3898 :: d3895_l6
private theorem d3895_l5_ok : checkDesubChildren certSigmaS1Tbl h3894_st A0 0 F 5 d3895_l5 = true := checkDesubChildren_cons_of d3898_ok d3895_l6_ok
private def d3899 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d3899_ok : checkDesubTree certSigmaS1Tbl h3894_st (A0.setP 0 4) d3899 = true := rfl
private def d3895_l4 : List DesubTree := d3899 :: d3895_l5
private theorem d3895_l4_ok : checkDesubChildren certSigmaS1Tbl h3894_st A0 0 F 4 d3895_l4 = true := checkDesubChildren_cons_of d3899_ok d3895_l5_ok
private def d3900_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3900_tl_ok : checkDesubChildren certSigmaS1Tbl h3894_st (A0.setP 0 3) 1 T 5 d3900_tl = true := rfl
private def d3901 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3901_ok : checkDesubTree certSigmaS1Tbl h3894_st ((A0.setP 0 3).setS 1 4) d3901 = true := rfl
private def d3900_l4 : List DesubTree := d3901 :: d3900_tl
private theorem d3900_l4_ok : checkDesubChildren certSigmaS1Tbl h3894_st (A0.setP 0 3) 1 T 4 d3900_l4 = true := checkDesubChildren_cons_of d3901_ok d3900_tl_ok
private def d3902 : DesubTree := (DG 0 0)
private theorem d3902_ok : checkDesubTree certSigmaS1Tbl h3894_st ((A0.setP 0 3).setS 1 3) d3902 = true := rfl
private def d3900_l3 : List DesubTree := d3902 :: d3900_l4
private theorem d3900_l3_ok : checkDesubChildren certSigmaS1Tbl h3894_st (A0.setP 0 3) 1 T 3 d3900_l3 = true := checkDesubChildren_cons_of d3902_ok d3900_l4_ok
private def d3903 : DesubTree := (DG 0 0)
private theorem d3903_ok : checkDesubTree certSigmaS1Tbl h3894_st ((A0.setP 0 3).setS 1 2) d3903 = true := rfl
private def d3900_l2 : List DesubTree := d3903 :: d3900_l3
private theorem d3900_l2_ok : checkDesubChildren certSigmaS1Tbl h3894_st (A0.setP 0 3) 1 T 2 d3900_l2 = true := checkDesubChildren_cons_of d3903_ok d3900_l3_ok
private def d3904 : DesubTree := (DG 0 0)
private theorem d3904_ok : checkDesubTree certSigmaS1Tbl h3894_st ((A0.setP 0 3).setS 1 1) d3904 = true := rfl
private def d3900_l1 : List DesubTree := d3904 :: d3900_l2
private theorem d3900_l1_ok : checkDesubChildren certSigmaS1Tbl h3894_st (A0.setP 0 3) 1 T 1 d3900_l1 = true := checkDesubChildren_cons_of d3904_ok d3900_l2_ok
private def d3905 : DesubTree := (DG 0 0)
private theorem d3905_ok : checkDesubTree certSigmaS1Tbl h3894_st ((A0.setP 0 3).setS 1 0) d3905 = true := rfl
private def d3900_l0 : List DesubTree := d3905 :: d3900_l1
private theorem d3900_l0_ok : checkDesubChildren certSigmaS1Tbl h3894_st (A0.setP 0 3) 1 T 0 d3900_l0 = true := checkDesubChildren_cons_of d3905_ok d3900_l1_ok
private def d3900 : DesubTree := BS 1 d3900_l0
private theorem d3900_ok : checkDesubTree certSigmaS1Tbl h3894_st (A0.setP 0 3) d3900 = true := checkDesubTree_branchS_of rfl d3900_l0_ok
private def d3895_l3 : List DesubTree := d3900 :: d3895_l4
private theorem d3895_l3_ok : checkDesubChildren certSigmaS1Tbl h3894_st A0 0 F 3 d3895_l3 = true := checkDesubChildren_cons_of d3900_ok d3895_l4_ok
private def d3906_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d3906_tl_ok : checkDesubChildren certSigmaS1Tbl h3894_st (A0.setP 0 2) 1 T 6 d3906_tl = true := rfl
private def d3907 : DesubTree := (DG 0 0)
private theorem d3907_ok : checkDesubTree certSigmaS1Tbl h3894_st ((A0.setP 0 2).setS 1 5) d3907 = true := rfl
private def d3906_l5 : List DesubTree := d3907 :: d3906_tl
private theorem d3906_l5_ok : checkDesubChildren certSigmaS1Tbl h3894_st (A0.setP 0 2) 1 T 5 d3906_l5 = true := checkDesubChildren_cons_of d3907_ok d3906_tl_ok
private def d3908 : DesubTree := (DG 0 0)
private theorem d3908_ok : checkDesubTree certSigmaS1Tbl h3894_st ((A0.setP 0 2).setS 1 4) d3908 = true := rfl
private def d3906_l4 : List DesubTree := d3908 :: d3906_l5
private theorem d3906_l4_ok : checkDesubChildren certSigmaS1Tbl h3894_st (A0.setP 0 2) 1 T 4 d3906_l4 = true := checkDesubChildren_cons_of d3908_ok d3906_l5_ok
private def d3909 : DesubTree := (DG 0 0)
private theorem d3909_ok : checkDesubTree certSigmaS1Tbl h3894_st ((A0.setP 0 2).setS 1 3) d3909 = true := rfl
private def d3906_l3 : List DesubTree := d3909 :: d3906_l4
private theorem d3906_l3_ok : checkDesubChildren certSigmaS1Tbl h3894_st (A0.setP 0 2) 1 T 3 d3906_l3 = true := checkDesubChildren_cons_of d3909_ok d3906_l4_ok
private def d3910 : DesubTree := (DG 0 0)
private theorem d3910_ok : checkDesubTree certSigmaS1Tbl h3894_st ((A0.setP 0 2).setS 1 2) d3910 = true := rfl
private def d3906_l2 : List DesubTree := d3910 :: d3906_l3
private theorem d3906_l2_ok : checkDesubChildren certSigmaS1Tbl h3894_st (A0.setP 0 2) 1 T 2 d3906_l2 = true := checkDesubChildren_cons_of d3910_ok d3906_l3_ok
private def d3911 : DesubTree := (DG 0 0)
private theorem d3911_ok : checkDesubTree certSigmaS1Tbl h3894_st ((A0.setP 0 2).setS 1 1) d3911 = true := rfl
private def d3906_l1 : List DesubTree := d3911 :: d3906_l2
private theorem d3906_l1_ok : checkDesubChildren certSigmaS1Tbl h3894_st (A0.setP 0 2) 1 T 1 d3906_l1 = true := checkDesubChildren_cons_of d3911_ok d3906_l2_ok
private def d3912 : DesubTree := (DG 0 0)
private theorem d3912_ok : checkDesubTree certSigmaS1Tbl h3894_st ((A0.setP 0 2).setS 1 0) d3912 = true := rfl
private def d3906_l0 : List DesubTree := d3912 :: d3906_l1
private theorem d3906_l0_ok : checkDesubChildren certSigmaS1Tbl h3894_st (A0.setP 0 2) 1 T 0 d3906_l0 = true := checkDesubChildren_cons_of d3912_ok d3906_l1_ok
private def d3906 : DesubTree := BS 1 d3906_l0
private theorem d3906_ok : checkDesubTree certSigmaS1Tbl h3894_st (A0.setP 0 2) d3906 = true := checkDesubTree_branchS_of rfl d3906_l0_ok
private def d3895_l2 : List DesubTree := d3906 :: d3895_l3
private theorem d3895_l2_ok : checkDesubChildren certSigmaS1Tbl h3894_st A0 0 F 2 d3895_l2 = true := checkDesubChildren_cons_of d3906_ok d3895_l3_ok
private def d3913_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3913_tl_ok : checkDesubChildren certSigmaS1Tbl h3894_st (A0.setP 0 1) 1 T 4 d3913_tl = true := rfl
private def d3914 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3914_ok : checkDesubTree certSigmaS1Tbl h3894_st ((A0.setP 0 1).setS 1 3) d3914 = true := rfl
private def d3913_l3 : List DesubTree := d3914 :: d3913_tl
private theorem d3913_l3_ok : checkDesubChildren certSigmaS1Tbl h3894_st (A0.setP 0 1) 1 T 3 d3913_l3 = true := checkDesubChildren_cons_of d3914_ok d3913_tl_ok
private def d3915 : DesubTree := (DG 0 0)
private theorem d3915_ok : checkDesubTree certSigmaS1Tbl h3894_st ((A0.setP 0 1).setS 1 2) d3915 = true := rfl
private def d3913_l2 : List DesubTree := d3915 :: d3913_l3
private theorem d3913_l2_ok : checkDesubChildren certSigmaS1Tbl h3894_st (A0.setP 0 1) 1 T 2 d3913_l2 = true := checkDesubChildren_cons_of d3915_ok d3913_l3_ok
private def d3916 : DesubTree := (DG 0 0)
private theorem d3916_ok : checkDesubTree certSigmaS1Tbl h3894_st ((A0.setP 0 1).setS 1 1) d3916 = true := rfl
private def d3913_l1 : List DesubTree := d3916 :: d3913_l2
private theorem d3913_l1_ok : checkDesubChildren certSigmaS1Tbl h3894_st (A0.setP 0 1) 1 T 1 d3913_l1 = true := checkDesubChildren_cons_of d3916_ok d3913_l2_ok
private def d3917 : DesubTree := (DG 0 0)
private theorem d3917_ok : checkDesubTree certSigmaS1Tbl h3894_st ((A0.setP 0 1).setS 1 0) d3917 = true := rfl
private def d3913_l0 : List DesubTree := d3917 :: d3913_l1
private theorem d3913_l0_ok : checkDesubChildren certSigmaS1Tbl h3894_st (A0.setP 0 1) 1 T 0 d3913_l0 = true := checkDesubChildren_cons_of d3917_ok d3913_l1_ok
private def d3913 : DesubTree := BS 1 d3913_l0
private theorem d3913_ok : checkDesubTree certSigmaS1Tbl h3894_st (A0.setP 0 1) d3913 = true := checkDesubTree_branchS_of rfl d3913_l0_ok
private def d3895_l1 : List DesubTree := d3913 :: d3895_l2
private theorem d3895_l1_ok : checkDesubChildren certSigmaS1Tbl h3894_st A0 0 F 1 d3895_l1 = true := checkDesubChildren_cons_of d3913_ok d3895_l2_ok
private def d3918 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3918_ok : checkDesubTree certSigmaS1Tbl h3894_st (A0.setP 0 0) d3918 = true := rfl
private def d3895_l0 : List DesubTree := d3918 :: d3895_l1
private theorem d3895_l0_ok : checkDesubChildren certSigmaS1Tbl h3894_st A0 0 F 0 d3895_l0 = true := checkDesubChildren_cons_of d3918_ok d3895_l1_ok
private def d3895 : DesubTree := BP 0 d3895_l0
private theorem d3895_ok : checkDesubTree certSigmaS1Tbl h3894_st A0 d3895 = true := checkDesubTree_branchP_of rfl d3895_l0_ok
private def h3894 : HereWit := HD d3895
private theorem h3894_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,T,F,F,T,F,T,T,F,F,T] h3894 = true := checkHereWit_deadDesub_of (st' := h3894_st) rfl d3895_ok
private def t3919 : ShortTree := PF
private theorem t3919_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,T,F,F,T,F,T,T,F,F,T,F] t3919 = true := rfl
private def h3921_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,F,T,T,F,F,T,T]] [] [])] 7)
private def d3922_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d3922_tl_ok : checkDesubChildren certSigmaS1Tbl h3921_st A0 0 F 8 d3922_tl = true := rfl
private def d3923 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3923_ok : checkDesubTree certSigmaS1Tbl h3921_st (A0.setP 0 7) d3923 = true := rfl
private def d3922_l7 : List DesubTree := d3923 :: d3922_tl
private theorem d3922_l7_ok : checkDesubChildren certSigmaS1Tbl h3921_st A0 0 F 7 d3922_l7 = true := checkDesubChildren_cons_of d3923_ok d3922_tl_ok
private def d3924 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3924_ok : checkDesubTree certSigmaS1Tbl h3921_st (A0.setP 0 6) d3924 = true := rfl
private def d3922_l6 : List DesubTree := d3924 :: d3922_l7
private theorem d3922_l6_ok : checkDesubChildren certSigmaS1Tbl h3921_st A0 0 F 6 d3922_l6 = true := checkDesubChildren_cons_of d3924_ok d3922_l7_ok
private def d3925 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3925_ok : checkDesubTree certSigmaS1Tbl h3921_st (A0.setP 0 5) d3925 = true := rfl
private def d3922_l5 : List DesubTree := d3925 :: d3922_l6
private theorem d3922_l5_ok : checkDesubChildren certSigmaS1Tbl h3921_st A0 0 F 5 d3922_l5 = true := checkDesubChildren_cons_of d3925_ok d3922_l6_ok
private def d3926 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d3926_ok : checkDesubTree certSigmaS1Tbl h3921_st (A0.setP 0 4) d3926 = true := rfl
private def d3922_l4 : List DesubTree := d3926 :: d3922_l5
private theorem d3922_l4_ok : checkDesubChildren certSigmaS1Tbl h3921_st A0 0 F 4 d3922_l4 = true := checkDesubChildren_cons_of d3926_ok d3922_l5_ok
private def d3927_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3927_tl_ok : checkDesubChildren certSigmaS1Tbl h3921_st (A0.setP 0 3) 1 T 5 d3927_tl = true := rfl
private def d3928 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3928_ok : checkDesubTree certSigmaS1Tbl h3921_st ((A0.setP 0 3).setS 1 4) d3928 = true := rfl
private def d3927_l4 : List DesubTree := d3928 :: d3927_tl
private theorem d3927_l4_ok : checkDesubChildren certSigmaS1Tbl h3921_st (A0.setP 0 3) 1 T 4 d3927_l4 = true := checkDesubChildren_cons_of d3928_ok d3927_tl_ok
private def d3929 : DesubTree := (DG 0 0)
private theorem d3929_ok : checkDesubTree certSigmaS1Tbl h3921_st ((A0.setP 0 3).setS 1 3) d3929 = true := rfl
private def d3927_l3 : List DesubTree := d3929 :: d3927_l4
private theorem d3927_l3_ok : checkDesubChildren certSigmaS1Tbl h3921_st (A0.setP 0 3) 1 T 3 d3927_l3 = true := checkDesubChildren_cons_of d3929_ok d3927_l4_ok
private def d3930 : DesubTree := (DG 0 0)
private theorem d3930_ok : checkDesubTree certSigmaS1Tbl h3921_st ((A0.setP 0 3).setS 1 2) d3930 = true := rfl
private def d3927_l2 : List DesubTree := d3930 :: d3927_l3
private theorem d3927_l2_ok : checkDesubChildren certSigmaS1Tbl h3921_st (A0.setP 0 3) 1 T 2 d3927_l2 = true := checkDesubChildren_cons_of d3930_ok d3927_l3_ok
private def d3931 : DesubTree := (DG 0 0)
private theorem d3931_ok : checkDesubTree certSigmaS1Tbl h3921_st ((A0.setP 0 3).setS 1 1) d3931 = true := rfl
private def d3927_l1 : List DesubTree := d3931 :: d3927_l2
private theorem d3927_l1_ok : checkDesubChildren certSigmaS1Tbl h3921_st (A0.setP 0 3) 1 T 1 d3927_l1 = true := checkDesubChildren_cons_of d3931_ok d3927_l2_ok
private def d3932 : DesubTree := (DG 0 0)
private theorem d3932_ok : checkDesubTree certSigmaS1Tbl h3921_st ((A0.setP 0 3).setS 1 0) d3932 = true := rfl
private def d3927_l0 : List DesubTree := d3932 :: d3927_l1
private theorem d3927_l0_ok : checkDesubChildren certSigmaS1Tbl h3921_st (A0.setP 0 3) 1 T 0 d3927_l0 = true := checkDesubChildren_cons_of d3932_ok d3927_l1_ok
private def d3927 : DesubTree := BS 1 d3927_l0
private theorem d3927_ok : checkDesubTree certSigmaS1Tbl h3921_st (A0.setP 0 3) d3927 = true := checkDesubTree_branchS_of rfl d3927_l0_ok
private def d3922_l3 : List DesubTree := d3927 :: d3922_l4
private theorem d3922_l3_ok : checkDesubChildren certSigmaS1Tbl h3921_st A0 0 F 3 d3922_l3 = true := checkDesubChildren_cons_of d3927_ok d3922_l4_ok
private def d3933_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d3933_tl_ok : checkDesubChildren certSigmaS1Tbl h3921_st (A0.setP 0 2) 1 T 6 d3933_tl = true := rfl
private def d3934 : DesubTree := (DG 0 0)
private theorem d3934_ok : checkDesubTree certSigmaS1Tbl h3921_st ((A0.setP 0 2).setS 1 5) d3934 = true := rfl
private def d3933_l5 : List DesubTree := d3934 :: d3933_tl
private theorem d3933_l5_ok : checkDesubChildren certSigmaS1Tbl h3921_st (A0.setP 0 2) 1 T 5 d3933_l5 = true := checkDesubChildren_cons_of d3934_ok d3933_tl_ok
private def d3935 : DesubTree := (DG 0 0)
private theorem d3935_ok : checkDesubTree certSigmaS1Tbl h3921_st ((A0.setP 0 2).setS 1 4) d3935 = true := rfl
private def d3933_l4 : List DesubTree := d3935 :: d3933_l5
private theorem d3933_l4_ok : checkDesubChildren certSigmaS1Tbl h3921_st (A0.setP 0 2) 1 T 4 d3933_l4 = true := checkDesubChildren_cons_of d3935_ok d3933_l5_ok
private def d3936 : DesubTree := (DG 0 0)
private theorem d3936_ok : checkDesubTree certSigmaS1Tbl h3921_st ((A0.setP 0 2).setS 1 3) d3936 = true := rfl
private def d3933_l3 : List DesubTree := d3936 :: d3933_l4
private theorem d3933_l3_ok : checkDesubChildren certSigmaS1Tbl h3921_st (A0.setP 0 2) 1 T 3 d3933_l3 = true := checkDesubChildren_cons_of d3936_ok d3933_l4_ok
private def d3937 : DesubTree := (DG 0 0)
private theorem d3937_ok : checkDesubTree certSigmaS1Tbl h3921_st ((A0.setP 0 2).setS 1 2) d3937 = true := rfl
private def d3933_l2 : List DesubTree := d3937 :: d3933_l3
private theorem d3933_l2_ok : checkDesubChildren certSigmaS1Tbl h3921_st (A0.setP 0 2) 1 T 2 d3933_l2 = true := checkDesubChildren_cons_of d3937_ok d3933_l3_ok
private def d3938 : DesubTree := (DG 0 0)
private theorem d3938_ok : checkDesubTree certSigmaS1Tbl h3921_st ((A0.setP 0 2).setS 1 1) d3938 = true := rfl
private def d3933_l1 : List DesubTree := d3938 :: d3933_l2
private theorem d3933_l1_ok : checkDesubChildren certSigmaS1Tbl h3921_st (A0.setP 0 2) 1 T 1 d3933_l1 = true := checkDesubChildren_cons_of d3938_ok d3933_l2_ok
private def d3939 : DesubTree := (DG 0 0)
private theorem d3939_ok : checkDesubTree certSigmaS1Tbl h3921_st ((A0.setP 0 2).setS 1 0) d3939 = true := rfl
private def d3933_l0 : List DesubTree := d3939 :: d3933_l1
private theorem d3933_l0_ok : checkDesubChildren certSigmaS1Tbl h3921_st (A0.setP 0 2) 1 T 0 d3933_l0 = true := checkDesubChildren_cons_of d3939_ok d3933_l1_ok
private def d3933 : DesubTree := BS 1 d3933_l0
private theorem d3933_ok : checkDesubTree certSigmaS1Tbl h3921_st (A0.setP 0 2) d3933 = true := checkDesubTree_branchS_of rfl d3933_l0_ok
private def d3922_l2 : List DesubTree := d3933 :: d3922_l3
private theorem d3922_l2_ok : checkDesubChildren certSigmaS1Tbl h3921_st A0 0 F 2 d3922_l2 = true := checkDesubChildren_cons_of d3933_ok d3922_l3_ok
private def d3940_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3940_tl_ok : checkDesubChildren certSigmaS1Tbl h3921_st (A0.setP 0 1) 1 T 4 d3940_tl = true := rfl
private def d3941 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3941_ok : checkDesubTree certSigmaS1Tbl h3921_st ((A0.setP 0 1).setS 1 3) d3941 = true := rfl
private def d3940_l3 : List DesubTree := d3941 :: d3940_tl
private theorem d3940_l3_ok : checkDesubChildren certSigmaS1Tbl h3921_st (A0.setP 0 1) 1 T 3 d3940_l3 = true := checkDesubChildren_cons_of d3941_ok d3940_tl_ok
private def d3942 : DesubTree := (DG 0 0)
private theorem d3942_ok : checkDesubTree certSigmaS1Tbl h3921_st ((A0.setP 0 1).setS 1 2) d3942 = true := rfl
private def d3940_l2 : List DesubTree := d3942 :: d3940_l3
private theorem d3940_l2_ok : checkDesubChildren certSigmaS1Tbl h3921_st (A0.setP 0 1) 1 T 2 d3940_l2 = true := checkDesubChildren_cons_of d3942_ok d3940_l3_ok
private def d3943 : DesubTree := (DG 0 0)
private theorem d3943_ok : checkDesubTree certSigmaS1Tbl h3921_st ((A0.setP 0 1).setS 1 1) d3943 = true := rfl
private def d3940_l1 : List DesubTree := d3943 :: d3940_l2
private theorem d3940_l1_ok : checkDesubChildren certSigmaS1Tbl h3921_st (A0.setP 0 1) 1 T 1 d3940_l1 = true := checkDesubChildren_cons_of d3943_ok d3940_l2_ok
private def d3944 : DesubTree := (DG 0 0)
private theorem d3944_ok : checkDesubTree certSigmaS1Tbl h3921_st ((A0.setP 0 1).setS 1 0) d3944 = true := rfl
private def d3940_l0 : List DesubTree := d3944 :: d3940_l1
private theorem d3940_l0_ok : checkDesubChildren certSigmaS1Tbl h3921_st (A0.setP 0 1) 1 T 0 d3940_l0 = true := checkDesubChildren_cons_of d3944_ok d3940_l1_ok
private def d3940 : DesubTree := BS 1 d3940_l0
private theorem d3940_ok : checkDesubTree certSigmaS1Tbl h3921_st (A0.setP 0 1) d3940 = true := checkDesubTree_branchS_of rfl d3940_l0_ok
private def d3922_l1 : List DesubTree := d3940 :: d3922_l2
private theorem d3922_l1_ok : checkDesubChildren certSigmaS1Tbl h3921_st A0 0 F 1 d3922_l1 = true := checkDesubChildren_cons_of d3940_ok d3922_l2_ok
private def d3945 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3945_ok : checkDesubTree certSigmaS1Tbl h3921_st (A0.setP 0 0) d3945 = true := rfl
private def d3922_l0 : List DesubTree := d3945 :: d3922_l1
private theorem d3922_l0_ok : checkDesubChildren certSigmaS1Tbl h3921_st A0 0 F 0 d3922_l0 = true := checkDesubChildren_cons_of d3945_ok d3922_l1_ok
private def d3922 : DesubTree := BP 0 d3922_l0
private theorem d3922_ok : checkDesubTree certSigmaS1Tbl h3921_st A0 d3922 = true := checkDesubTree_branchP_of rfl d3922_l0_ok
private def h3921 : HereWit := HD d3922
private theorem h3921_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,T,F,F,T,F,T,T,F,F,T,T] h3921 = true := checkHereWit_deadDesub_of (st' := h3921_st) rfl d3922_ok
private def t3920 : ShortTree := SL h3921
private theorem t3920_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,T,F,F,T,F,T,T,F,F,T,T] t3920 = true := checkShortTree_leaf_of rfl h3921_ok
private def t3893 : ShortTree := SN (some h3894) t3919 t3920
private theorem t3893_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,T,F,F,T,F,T,T,F,F,T] t3893 = true := checkShortTree_node_of h3894_ok t3919_ok t3920_ok
private def t3866 : ShortTree := SN (some h3867) t3892 t3893
private theorem t3866_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,T,F,F,T,F,T,T,F,F] t3866 = true := checkShortTree_node_of h3867_ok t3892_ok t3893_ok
private def t3946 : ShortTree := PF
private theorem t3946_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,T,F,F,T,F,T,T,F,T] t3946 = true := rfl
private def t3840 : ShortTree := SN (some h3841) t3866 t3946
private theorem t3840_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,T,F,F,T,F,T,T,F] t3840 = true := checkShortTree_node_of h3841_ok t3866_ok t3946_ok
private def t3947 : ShortTree := PF
private theorem t3947_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,T,F,F,T,F,T,T,T] t3947 = true := rfl
private def t3814 : ShortTree := SN (some h3815) t3840 t3947
private theorem t3814_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,T,F,F,T,F,T,T] t3814 = true := checkShortTree_node_of h3815_ok t3840_ok t3947_ok
private def t3787 : ShortTree := SN (some h3788) t3813 t3814
private theorem t3787_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,T,F,F,T,F,T] t3787 = true := checkShortTree_node_of h3788_ok t3813_ok t3814_ok
private def t3542 : ShortTree := SN (some h3543) t3544 t3787
private theorem t3542_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,T,F,F,T,F] t3542 = true := checkShortTree_node_of h3543_ok t3544_ok t3787_ok
private def h3949_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,T,F,F,T,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,T]] [] [])] 7)
private def d3950_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d3950_tl_ok : checkDesubChildren certSigmaS1Tbl h3949_st A0 0 F 8 d3950_tl = true := rfl
private def d3951 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3951_ok : checkDesubTree certSigmaS1Tbl h3949_st (A0.setP 0 7) d3951 = true := rfl
private def d3950_l7 : List DesubTree := d3951 :: d3950_tl
private theorem d3950_l7_ok : checkDesubChildren certSigmaS1Tbl h3949_st A0 0 F 7 d3950_l7 = true := checkDesubChildren_cons_of d3951_ok d3950_tl_ok
private def d3952 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3952_ok : checkDesubTree certSigmaS1Tbl h3949_st (A0.setP 0 6) d3952 = true := rfl
private def d3950_l6 : List DesubTree := d3952 :: d3950_l7
private theorem d3950_l6_ok : checkDesubChildren certSigmaS1Tbl h3949_st A0 0 F 6 d3950_l6 = true := checkDesubChildren_cons_of d3952_ok d3950_l7_ok
private def d3953 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3953_ok : checkDesubTree certSigmaS1Tbl h3949_st (A0.setP 0 5) d3953 = true := rfl
private def d3950_l5 : List DesubTree := d3953 :: d3950_l6
private theorem d3950_l5_ok : checkDesubChildren certSigmaS1Tbl h3949_st A0 0 F 5 d3950_l5 = true := checkDesubChildren_cons_of d3953_ok d3950_l6_ok
private def d3954 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d3954_ok : checkDesubTree certSigmaS1Tbl h3949_st (A0.setP 0 4) d3954 = true := rfl
private def d3950_l4 : List DesubTree := d3954 :: d3950_l5
private theorem d3950_l4_ok : checkDesubChildren certSigmaS1Tbl h3949_st A0 0 F 4 d3950_l4 = true := checkDesubChildren_cons_of d3954_ok d3950_l5_ok
private def d3955_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3955_tl_ok : checkDesubChildren certSigmaS1Tbl h3949_st (A0.setP 0 3) 1 T 5 d3955_tl = true := rfl
private def d3956 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3956_ok : checkDesubTree certSigmaS1Tbl h3949_st ((A0.setP 0 3).setS 1 4) d3956 = true := rfl
private def d3955_l4 : List DesubTree := d3956 :: d3955_tl
private theorem d3955_l4_ok : checkDesubChildren certSigmaS1Tbl h3949_st (A0.setP 0 3) 1 T 4 d3955_l4 = true := checkDesubChildren_cons_of d3956_ok d3955_tl_ok
private def d3957 : DesubTree := (DG 0 0)
private theorem d3957_ok : checkDesubTree certSigmaS1Tbl h3949_st ((A0.setP 0 3).setS 1 3) d3957 = true := rfl
private def d3955_l3 : List DesubTree := d3957 :: d3955_l4
private theorem d3955_l3_ok : checkDesubChildren certSigmaS1Tbl h3949_st (A0.setP 0 3) 1 T 3 d3955_l3 = true := checkDesubChildren_cons_of d3957_ok d3955_l4_ok
private def d3958 : DesubTree := (DG 0 0)
private theorem d3958_ok : checkDesubTree certSigmaS1Tbl h3949_st ((A0.setP 0 3).setS 1 2) d3958 = true := rfl
private def d3955_l2 : List DesubTree := d3958 :: d3955_l3
private theorem d3955_l2_ok : checkDesubChildren certSigmaS1Tbl h3949_st (A0.setP 0 3) 1 T 2 d3955_l2 = true := checkDesubChildren_cons_of d3958_ok d3955_l3_ok
private def d3959 : DesubTree := (DG 0 0)
private theorem d3959_ok : checkDesubTree certSigmaS1Tbl h3949_st ((A0.setP 0 3).setS 1 1) d3959 = true := rfl
private def d3955_l1 : List DesubTree := d3959 :: d3955_l2
private theorem d3955_l1_ok : checkDesubChildren certSigmaS1Tbl h3949_st (A0.setP 0 3) 1 T 1 d3955_l1 = true := checkDesubChildren_cons_of d3959_ok d3955_l2_ok
private def d3960 : DesubTree := (DG 0 0)
private theorem d3960_ok : checkDesubTree certSigmaS1Tbl h3949_st ((A0.setP 0 3).setS 1 0) d3960 = true := rfl
private def d3955_l0 : List DesubTree := d3960 :: d3955_l1
private theorem d3955_l0_ok : checkDesubChildren certSigmaS1Tbl h3949_st (A0.setP 0 3) 1 T 0 d3955_l0 = true := checkDesubChildren_cons_of d3960_ok d3955_l1_ok
private def d3955 : DesubTree := BS 1 d3955_l0
private theorem d3955_ok : checkDesubTree certSigmaS1Tbl h3949_st (A0.setP 0 3) d3955 = true := checkDesubTree_branchS_of rfl d3955_l0_ok
private def d3950_l3 : List DesubTree := d3955 :: d3950_l4
private theorem d3950_l3_ok : checkDesubChildren certSigmaS1Tbl h3949_st A0 0 F 3 d3950_l3 = true := checkDesubChildren_cons_of d3955_ok d3950_l4_ok
private def d3961_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d3961_tl_ok : checkDesubChildren certSigmaS1Tbl h3949_st (A0.setP 0 2) 1 T 6 d3961_tl = true := rfl
private def d3962 : DesubTree := (DG 0 0)
private theorem d3962_ok : checkDesubTree certSigmaS1Tbl h3949_st ((A0.setP 0 2).setS 1 5) d3962 = true := rfl
private def d3961_l5 : List DesubTree := d3962 :: d3961_tl
private theorem d3961_l5_ok : checkDesubChildren certSigmaS1Tbl h3949_st (A0.setP 0 2) 1 T 5 d3961_l5 = true := checkDesubChildren_cons_of d3962_ok d3961_tl_ok
private def d3963 : DesubTree := (DG 0 0)
private theorem d3963_ok : checkDesubTree certSigmaS1Tbl h3949_st ((A0.setP 0 2).setS 1 4) d3963 = true := rfl
private def d3961_l4 : List DesubTree := d3963 :: d3961_l5
private theorem d3961_l4_ok : checkDesubChildren certSigmaS1Tbl h3949_st (A0.setP 0 2) 1 T 4 d3961_l4 = true := checkDesubChildren_cons_of d3963_ok d3961_l5_ok
private def d3964 : DesubTree := (DG 0 0)
private theorem d3964_ok : checkDesubTree certSigmaS1Tbl h3949_st ((A0.setP 0 2).setS 1 3) d3964 = true := rfl
private def d3961_l3 : List DesubTree := d3964 :: d3961_l4
private theorem d3961_l3_ok : checkDesubChildren certSigmaS1Tbl h3949_st (A0.setP 0 2) 1 T 3 d3961_l3 = true := checkDesubChildren_cons_of d3964_ok d3961_l4_ok
private def d3965 : DesubTree := (DG 0 0)
private theorem d3965_ok : checkDesubTree certSigmaS1Tbl h3949_st ((A0.setP 0 2).setS 1 2) d3965 = true := rfl
private def d3961_l2 : List DesubTree := d3965 :: d3961_l3
private theorem d3961_l2_ok : checkDesubChildren certSigmaS1Tbl h3949_st (A0.setP 0 2) 1 T 2 d3961_l2 = true := checkDesubChildren_cons_of d3965_ok d3961_l3_ok
private def d3966 : DesubTree := (DG 0 0)
private theorem d3966_ok : checkDesubTree certSigmaS1Tbl h3949_st ((A0.setP 0 2).setS 1 1) d3966 = true := rfl
private def d3961_l1 : List DesubTree := d3966 :: d3961_l2
private theorem d3961_l1_ok : checkDesubChildren certSigmaS1Tbl h3949_st (A0.setP 0 2) 1 T 1 d3961_l1 = true := checkDesubChildren_cons_of d3966_ok d3961_l2_ok
private def d3967 : DesubTree := (DG 0 0)
private theorem d3967_ok : checkDesubTree certSigmaS1Tbl h3949_st ((A0.setP 0 2).setS 1 0) d3967 = true := rfl
private def d3961_l0 : List DesubTree := d3967 :: d3961_l1
private theorem d3961_l0_ok : checkDesubChildren certSigmaS1Tbl h3949_st (A0.setP 0 2) 1 T 0 d3961_l0 = true := checkDesubChildren_cons_of d3967_ok d3961_l1_ok
private def d3961 : DesubTree := BS 1 d3961_l0
private theorem d3961_ok : checkDesubTree certSigmaS1Tbl h3949_st (A0.setP 0 2) d3961 = true := checkDesubTree_branchS_of rfl d3961_l0_ok
private def d3950_l2 : List DesubTree := d3961 :: d3950_l3
private theorem d3950_l2_ok : checkDesubChildren certSigmaS1Tbl h3949_st A0 0 F 2 d3950_l2 = true := checkDesubChildren_cons_of d3961_ok d3950_l3_ok
private def d3968_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3968_tl_ok : checkDesubChildren certSigmaS1Tbl h3949_st (A0.setP 0 1) 1 T 4 d3968_tl = true := rfl
private def d3969 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3969_ok : checkDesubTree certSigmaS1Tbl h3949_st ((A0.setP 0 1).setS 1 3) d3969 = true := rfl
private def d3968_l3 : List DesubTree := d3969 :: d3968_tl
private theorem d3968_l3_ok : checkDesubChildren certSigmaS1Tbl h3949_st (A0.setP 0 1) 1 T 3 d3968_l3 = true := checkDesubChildren_cons_of d3969_ok d3968_tl_ok
private def d3970 : DesubTree := (DG 0 0)
private theorem d3970_ok : checkDesubTree certSigmaS1Tbl h3949_st ((A0.setP 0 1).setS 1 2) d3970 = true := rfl
private def d3968_l2 : List DesubTree := d3970 :: d3968_l3
private theorem d3968_l2_ok : checkDesubChildren certSigmaS1Tbl h3949_st (A0.setP 0 1) 1 T 2 d3968_l2 = true := checkDesubChildren_cons_of d3970_ok d3968_l3_ok
private def d3971 : DesubTree := (DG 0 0)
private theorem d3971_ok : checkDesubTree certSigmaS1Tbl h3949_st ((A0.setP 0 1).setS 1 1) d3971 = true := rfl
private def d3968_l1 : List DesubTree := d3971 :: d3968_l2
private theorem d3968_l1_ok : checkDesubChildren certSigmaS1Tbl h3949_st (A0.setP 0 1) 1 T 1 d3968_l1 = true := checkDesubChildren_cons_of d3971_ok d3968_l2_ok
private def d3972 : DesubTree := (DG 0 0)
private theorem d3972_ok : checkDesubTree certSigmaS1Tbl h3949_st ((A0.setP 0 1).setS 1 0) d3972 = true := rfl
private def d3968_l0 : List DesubTree := d3972 :: d3968_l1
private theorem d3968_l0_ok : checkDesubChildren certSigmaS1Tbl h3949_st (A0.setP 0 1) 1 T 0 d3968_l0 = true := checkDesubChildren_cons_of d3972_ok d3968_l1_ok
private def d3968 : DesubTree := BS 1 d3968_l0
private theorem d3968_ok : checkDesubTree certSigmaS1Tbl h3949_st (A0.setP 0 1) d3968 = true := checkDesubTree_branchS_of rfl d3968_l0_ok
private def d3950_l1 : List DesubTree := d3968 :: d3950_l2
private theorem d3950_l1_ok : checkDesubChildren certSigmaS1Tbl h3949_st A0 0 F 1 d3950_l1 = true := checkDesubChildren_cons_of d3968_ok d3950_l2_ok
private def d3973 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3973_ok : checkDesubTree certSigmaS1Tbl h3949_st (A0.setP 0 0) d3973 = true := rfl
private def d3950_l0 : List DesubTree := d3973 :: d3950_l1
private theorem d3950_l0_ok : checkDesubChildren certSigmaS1Tbl h3949_st A0 0 F 0 d3950_l0 = true := checkDesubChildren_cons_of d3973_ok d3950_l1_ok
private def d3950 : DesubTree := BP 0 d3950_l0
private theorem d3950_ok : checkDesubTree certSigmaS1Tbl h3949_st A0 d3950 = true := checkDesubTree_branchP_of rfl d3950_l0_ok
private def h3949 : HereWit := HD d3950
private theorem h3949_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,T,F,F,T,T] h3949 = true := checkHereWit_deadDesub_of (st' := h3949_st) rfl d3950_ok
private def h3975_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,T,F,F,T,T,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,T,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,T,F]] [] [])] 7)
private def d3976_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d3976_tl_ok : checkDesubChildren certSigmaS1Tbl h3975_st A0 0 F 8 d3976_tl = true := rfl
private def d3977 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3977_ok : checkDesubTree certSigmaS1Tbl h3975_st (A0.setP 0 7) d3977 = true := rfl
private def d3976_l7 : List DesubTree := d3977 :: d3976_tl
private theorem d3976_l7_ok : checkDesubChildren certSigmaS1Tbl h3975_st A0 0 F 7 d3976_l7 = true := checkDesubChildren_cons_of d3977_ok d3976_tl_ok
private def d3978 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3978_ok : checkDesubTree certSigmaS1Tbl h3975_st (A0.setP 0 6) d3978 = true := rfl
private def d3976_l6 : List DesubTree := d3978 :: d3976_l7
private theorem d3976_l6_ok : checkDesubChildren certSigmaS1Tbl h3975_st A0 0 F 6 d3976_l6 = true := checkDesubChildren_cons_of d3978_ok d3976_l7_ok
private def d3979 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3979_ok : checkDesubTree certSigmaS1Tbl h3975_st (A0.setP 0 5) d3979 = true := rfl
private def d3976_l5 : List DesubTree := d3979 :: d3976_l6
private theorem d3976_l5_ok : checkDesubChildren certSigmaS1Tbl h3975_st A0 0 F 5 d3976_l5 = true := checkDesubChildren_cons_of d3979_ok d3976_l6_ok
private def d3980 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d3980_ok : checkDesubTree certSigmaS1Tbl h3975_st (A0.setP 0 4) d3980 = true := rfl
private def d3976_l4 : List DesubTree := d3980 :: d3976_l5
private theorem d3976_l4_ok : checkDesubChildren certSigmaS1Tbl h3975_st A0 0 F 4 d3976_l4 = true := checkDesubChildren_cons_of d3980_ok d3976_l5_ok
private def d3981_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3981_tl_ok : checkDesubChildren certSigmaS1Tbl h3975_st (A0.setP 0 3) 1 T 5 d3981_tl = true := rfl
private def d3982 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3982_ok : checkDesubTree certSigmaS1Tbl h3975_st ((A0.setP 0 3).setS 1 4) d3982 = true := rfl
private def d3981_l4 : List DesubTree := d3982 :: d3981_tl
private theorem d3981_l4_ok : checkDesubChildren certSigmaS1Tbl h3975_st (A0.setP 0 3) 1 T 4 d3981_l4 = true := checkDesubChildren_cons_of d3982_ok d3981_tl_ok
private def d3983 : DesubTree := (DG 0 0)
private theorem d3983_ok : checkDesubTree certSigmaS1Tbl h3975_st ((A0.setP 0 3).setS 1 3) d3983 = true := rfl
private def d3981_l3 : List DesubTree := d3983 :: d3981_l4
private theorem d3981_l3_ok : checkDesubChildren certSigmaS1Tbl h3975_st (A0.setP 0 3) 1 T 3 d3981_l3 = true := checkDesubChildren_cons_of d3983_ok d3981_l4_ok
private def d3984 : DesubTree := (DG 0 0)
private theorem d3984_ok : checkDesubTree certSigmaS1Tbl h3975_st ((A0.setP 0 3).setS 1 2) d3984 = true := rfl
private def d3981_l2 : List DesubTree := d3984 :: d3981_l3
private theorem d3981_l2_ok : checkDesubChildren certSigmaS1Tbl h3975_st (A0.setP 0 3) 1 T 2 d3981_l2 = true := checkDesubChildren_cons_of d3984_ok d3981_l3_ok
private def d3985 : DesubTree := (DG 0 0)
private theorem d3985_ok : checkDesubTree certSigmaS1Tbl h3975_st ((A0.setP 0 3).setS 1 1) d3985 = true := rfl
private def d3981_l1 : List DesubTree := d3985 :: d3981_l2
private theorem d3981_l1_ok : checkDesubChildren certSigmaS1Tbl h3975_st (A0.setP 0 3) 1 T 1 d3981_l1 = true := checkDesubChildren_cons_of d3985_ok d3981_l2_ok
private def d3986 : DesubTree := (DG 0 0)
private theorem d3986_ok : checkDesubTree certSigmaS1Tbl h3975_st ((A0.setP 0 3).setS 1 0) d3986 = true := rfl
private def d3981_l0 : List DesubTree := d3986 :: d3981_l1
private theorem d3981_l0_ok : checkDesubChildren certSigmaS1Tbl h3975_st (A0.setP 0 3) 1 T 0 d3981_l0 = true := checkDesubChildren_cons_of d3986_ok d3981_l1_ok
private def d3981 : DesubTree := BS 1 d3981_l0
private theorem d3981_ok : checkDesubTree certSigmaS1Tbl h3975_st (A0.setP 0 3) d3981 = true := checkDesubTree_branchS_of rfl d3981_l0_ok
private def d3976_l3 : List DesubTree := d3981 :: d3976_l4
private theorem d3976_l3_ok : checkDesubChildren certSigmaS1Tbl h3975_st A0 0 F 3 d3976_l3 = true := checkDesubChildren_cons_of d3981_ok d3976_l4_ok
private def d3987_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d3987_tl_ok : checkDesubChildren certSigmaS1Tbl h3975_st (A0.setP 0 2) 1 T 6 d3987_tl = true := rfl
private def d3988 : DesubTree := (DG 0 0)
private theorem d3988_ok : checkDesubTree certSigmaS1Tbl h3975_st ((A0.setP 0 2).setS 1 5) d3988 = true := rfl
private def d3987_l5 : List DesubTree := d3988 :: d3987_tl
private theorem d3987_l5_ok : checkDesubChildren certSigmaS1Tbl h3975_st (A0.setP 0 2) 1 T 5 d3987_l5 = true := checkDesubChildren_cons_of d3988_ok d3987_tl_ok
private def d3989 : DesubTree := (DG 0 0)
private theorem d3989_ok : checkDesubTree certSigmaS1Tbl h3975_st ((A0.setP 0 2).setS 1 4) d3989 = true := rfl
private def d3987_l4 : List DesubTree := d3989 :: d3987_l5
private theorem d3987_l4_ok : checkDesubChildren certSigmaS1Tbl h3975_st (A0.setP 0 2) 1 T 4 d3987_l4 = true := checkDesubChildren_cons_of d3989_ok d3987_l5_ok
private def d3990 : DesubTree := (DG 0 0)
private theorem d3990_ok : checkDesubTree certSigmaS1Tbl h3975_st ((A0.setP 0 2).setS 1 3) d3990 = true := rfl
private def d3987_l3 : List DesubTree := d3990 :: d3987_l4
private theorem d3987_l3_ok : checkDesubChildren certSigmaS1Tbl h3975_st (A0.setP 0 2) 1 T 3 d3987_l3 = true := checkDesubChildren_cons_of d3990_ok d3987_l4_ok
private def d3991 : DesubTree := (DG 0 0)
private theorem d3991_ok : checkDesubTree certSigmaS1Tbl h3975_st ((A0.setP 0 2).setS 1 2) d3991 = true := rfl
private def d3987_l2 : List DesubTree := d3991 :: d3987_l3
private theorem d3987_l2_ok : checkDesubChildren certSigmaS1Tbl h3975_st (A0.setP 0 2) 1 T 2 d3987_l2 = true := checkDesubChildren_cons_of d3991_ok d3987_l3_ok
private def d3992 : DesubTree := (DG 0 0)
private theorem d3992_ok : checkDesubTree certSigmaS1Tbl h3975_st ((A0.setP 0 2).setS 1 1) d3992 = true := rfl
private def d3987_l1 : List DesubTree := d3992 :: d3987_l2
private theorem d3987_l1_ok : checkDesubChildren certSigmaS1Tbl h3975_st (A0.setP 0 2) 1 T 1 d3987_l1 = true := checkDesubChildren_cons_of d3992_ok d3987_l2_ok
private def d3993 : DesubTree := (DG 0 0)
private theorem d3993_ok : checkDesubTree certSigmaS1Tbl h3975_st ((A0.setP 0 2).setS 1 0) d3993 = true := rfl
private def d3987_l0 : List DesubTree := d3993 :: d3987_l1
private theorem d3987_l0_ok : checkDesubChildren certSigmaS1Tbl h3975_st (A0.setP 0 2) 1 T 0 d3987_l0 = true := checkDesubChildren_cons_of d3993_ok d3987_l1_ok
private def d3987 : DesubTree := BS 1 d3987_l0
private theorem d3987_ok : checkDesubTree certSigmaS1Tbl h3975_st (A0.setP 0 2) d3987 = true := checkDesubTree_branchS_of rfl d3987_l0_ok
private def d3976_l2 : List DesubTree := d3987 :: d3976_l3
private theorem d3976_l2_ok : checkDesubChildren certSigmaS1Tbl h3975_st A0 0 F 2 d3976_l2 = true := checkDesubChildren_cons_of d3987_ok d3976_l3_ok
private def d3994_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d3994_tl_ok : checkDesubChildren certSigmaS1Tbl h3975_st (A0.setP 0 1) 1 T 4 d3994_tl = true := rfl
private def d3995 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d3995_ok : checkDesubTree certSigmaS1Tbl h3975_st ((A0.setP 0 1).setS 1 3) d3995 = true := rfl
private def d3994_l3 : List DesubTree := d3995 :: d3994_tl
private theorem d3994_l3_ok : checkDesubChildren certSigmaS1Tbl h3975_st (A0.setP 0 1) 1 T 3 d3994_l3 = true := checkDesubChildren_cons_of d3995_ok d3994_tl_ok
private def d3996 : DesubTree := (DG 0 0)
private theorem d3996_ok : checkDesubTree certSigmaS1Tbl h3975_st ((A0.setP 0 1).setS 1 2) d3996 = true := rfl
private def d3994_l2 : List DesubTree := d3996 :: d3994_l3
private theorem d3994_l2_ok : checkDesubChildren certSigmaS1Tbl h3975_st (A0.setP 0 1) 1 T 2 d3994_l2 = true := checkDesubChildren_cons_of d3996_ok d3994_l3_ok
private def d3997 : DesubTree := (DG 0 0)
private theorem d3997_ok : checkDesubTree certSigmaS1Tbl h3975_st ((A0.setP 0 1).setS 1 1) d3997 = true := rfl
private def d3994_l1 : List DesubTree := d3997 :: d3994_l2
private theorem d3994_l1_ok : checkDesubChildren certSigmaS1Tbl h3975_st (A0.setP 0 1) 1 T 1 d3994_l1 = true := checkDesubChildren_cons_of d3997_ok d3994_l2_ok
private def d3998 : DesubTree := (DG 0 0)
private theorem d3998_ok : checkDesubTree certSigmaS1Tbl h3975_st ((A0.setP 0 1).setS 1 0) d3998 = true := rfl
private def d3994_l0 : List DesubTree := d3998 :: d3994_l1
private theorem d3994_l0_ok : checkDesubChildren certSigmaS1Tbl h3975_st (A0.setP 0 1) 1 T 0 d3994_l0 = true := checkDesubChildren_cons_of d3998_ok d3994_l1_ok
private def d3994 : DesubTree := BS 1 d3994_l0
private theorem d3994_ok : checkDesubTree certSigmaS1Tbl h3975_st (A0.setP 0 1) d3994 = true := checkDesubTree_branchS_of rfl d3994_l0_ok
private def d3976_l1 : List DesubTree := d3994 :: d3976_l2
private theorem d3976_l1_ok : checkDesubChildren certSigmaS1Tbl h3975_st A0 0 F 1 d3976_l1 = true := checkDesubChildren_cons_of d3994_ok d3976_l2_ok
private def d3999 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d3999_ok : checkDesubTree certSigmaS1Tbl h3975_st (A0.setP 0 0) d3999 = true := rfl
private def d3976_l0 : List DesubTree := d3999 :: d3976_l1
private theorem d3976_l0_ok : checkDesubChildren certSigmaS1Tbl h3975_st A0 0 F 0 d3976_l0 = true := checkDesubChildren_cons_of d3999_ok d3976_l1_ok
private def d3976 : DesubTree := BP 0 d3976_l0
private theorem d3976_ok : checkDesubTree certSigmaS1Tbl h3975_st A0 d3976 = true := checkDesubTree_branchP_of rfl d3976_l0_ok
private def h3975 : HereWit := HD d3976
private theorem h3975_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,T,F,F,T,T,F] h3975 = true := checkHereWit_deadDesub_of (st' := h3975_st) rfl d3976_ok
private def h4001_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,T,F,F,T,T,F,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,T,F,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,T,F,F]] [] [])] 7)
private def d4002_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d4002_tl_ok : checkDesubChildren certSigmaS1Tbl h4001_st A0 0 F 8 d4002_tl = true := rfl
private def d4003 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d4003_ok : checkDesubTree certSigmaS1Tbl h4001_st (A0.setP 0 7) d4003 = true := rfl
private def d4002_l7 : List DesubTree := d4003 :: d4002_tl
private theorem d4002_l7_ok : checkDesubChildren certSigmaS1Tbl h4001_st A0 0 F 7 d4002_l7 = true := checkDesubChildren_cons_of d4003_ok d4002_tl_ok
private def d4004 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d4004_ok : checkDesubTree certSigmaS1Tbl h4001_st (A0.setP 0 6) d4004 = true := rfl
private def d4002_l6 : List DesubTree := d4004 :: d4002_l7
private theorem d4002_l6_ok : checkDesubChildren certSigmaS1Tbl h4001_st A0 0 F 6 d4002_l6 = true := checkDesubChildren_cons_of d4004_ok d4002_l7_ok
private def d4005 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d4005_ok : checkDesubTree certSigmaS1Tbl h4001_st (A0.setP 0 5) d4005 = true := rfl
private def d4002_l5 : List DesubTree := d4005 :: d4002_l6
private theorem d4002_l5_ok : checkDesubChildren certSigmaS1Tbl h4001_st A0 0 F 5 d4002_l5 = true := checkDesubChildren_cons_of d4005_ok d4002_l6_ok
private def d4006 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d4006_ok : checkDesubTree certSigmaS1Tbl h4001_st (A0.setP 0 4) d4006 = true := rfl
private def d4002_l4 : List DesubTree := d4006 :: d4002_l5
private theorem d4002_l4_ok : checkDesubChildren certSigmaS1Tbl h4001_st A0 0 F 4 d4002_l4 = true := checkDesubChildren_cons_of d4006_ok d4002_l5_ok
private def d4007_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d4007_tl_ok : checkDesubChildren certSigmaS1Tbl h4001_st (A0.setP 0 3) 1 T 5 d4007_tl = true := rfl
private def d4008 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d4008_ok : checkDesubTree certSigmaS1Tbl h4001_st ((A0.setP 0 3).setS 1 4) d4008 = true := rfl
private def d4007_l4 : List DesubTree := d4008 :: d4007_tl
private theorem d4007_l4_ok : checkDesubChildren certSigmaS1Tbl h4001_st (A0.setP 0 3) 1 T 4 d4007_l4 = true := checkDesubChildren_cons_of d4008_ok d4007_tl_ok
private def d4009 : DesubTree := (DG 0 0)
private theorem d4009_ok : checkDesubTree certSigmaS1Tbl h4001_st ((A0.setP 0 3).setS 1 3) d4009 = true := rfl
private def d4007_l3 : List DesubTree := d4009 :: d4007_l4
private theorem d4007_l3_ok : checkDesubChildren certSigmaS1Tbl h4001_st (A0.setP 0 3) 1 T 3 d4007_l3 = true := checkDesubChildren_cons_of d4009_ok d4007_l4_ok
private def d4010 : DesubTree := (DG 0 0)
private theorem d4010_ok : checkDesubTree certSigmaS1Tbl h4001_st ((A0.setP 0 3).setS 1 2) d4010 = true := rfl
private def d4007_l2 : List DesubTree := d4010 :: d4007_l3
private theorem d4007_l2_ok : checkDesubChildren certSigmaS1Tbl h4001_st (A0.setP 0 3) 1 T 2 d4007_l2 = true := checkDesubChildren_cons_of d4010_ok d4007_l3_ok
private def d4011 : DesubTree := (DG 0 0)
private theorem d4011_ok : checkDesubTree certSigmaS1Tbl h4001_st ((A0.setP 0 3).setS 1 1) d4011 = true := rfl
private def d4007_l1 : List DesubTree := d4011 :: d4007_l2
private theorem d4007_l1_ok : checkDesubChildren certSigmaS1Tbl h4001_st (A0.setP 0 3) 1 T 1 d4007_l1 = true := checkDesubChildren_cons_of d4011_ok d4007_l2_ok
private def d4012 : DesubTree := (DG 0 0)
private theorem d4012_ok : checkDesubTree certSigmaS1Tbl h4001_st ((A0.setP 0 3).setS 1 0) d4012 = true := rfl
private def d4007_l0 : List DesubTree := d4012 :: d4007_l1
private theorem d4007_l0_ok : checkDesubChildren certSigmaS1Tbl h4001_st (A0.setP 0 3) 1 T 0 d4007_l0 = true := checkDesubChildren_cons_of d4012_ok d4007_l1_ok
private def d4007 : DesubTree := BS 1 d4007_l0
private theorem d4007_ok : checkDesubTree certSigmaS1Tbl h4001_st (A0.setP 0 3) d4007 = true := checkDesubTree_branchS_of rfl d4007_l0_ok
private def d4002_l3 : List DesubTree := d4007 :: d4002_l4
private theorem d4002_l3_ok : checkDesubChildren certSigmaS1Tbl h4001_st A0 0 F 3 d4002_l3 = true := checkDesubChildren_cons_of d4007_ok d4002_l4_ok
private def d4013_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d4013_tl_ok : checkDesubChildren certSigmaS1Tbl h4001_st (A0.setP 0 2) 1 T 6 d4013_tl = true := rfl
private def d4014 : DesubTree := (DG 0 0)
private theorem d4014_ok : checkDesubTree certSigmaS1Tbl h4001_st ((A0.setP 0 2).setS 1 5) d4014 = true := rfl
private def d4013_l5 : List DesubTree := d4014 :: d4013_tl
private theorem d4013_l5_ok : checkDesubChildren certSigmaS1Tbl h4001_st (A0.setP 0 2) 1 T 5 d4013_l5 = true := checkDesubChildren_cons_of d4014_ok d4013_tl_ok
private def d4015 : DesubTree := (DG 0 0)
private theorem d4015_ok : checkDesubTree certSigmaS1Tbl h4001_st ((A0.setP 0 2).setS 1 4) d4015 = true := rfl
private def d4013_l4 : List DesubTree := d4015 :: d4013_l5
private theorem d4013_l4_ok : checkDesubChildren certSigmaS1Tbl h4001_st (A0.setP 0 2) 1 T 4 d4013_l4 = true := checkDesubChildren_cons_of d4015_ok d4013_l5_ok
private def d4016 : DesubTree := (DG 0 0)
private theorem d4016_ok : checkDesubTree certSigmaS1Tbl h4001_st ((A0.setP 0 2).setS 1 3) d4016 = true := rfl
private def d4013_l3 : List DesubTree := d4016 :: d4013_l4
private theorem d4013_l3_ok : checkDesubChildren certSigmaS1Tbl h4001_st (A0.setP 0 2) 1 T 3 d4013_l3 = true := checkDesubChildren_cons_of d4016_ok d4013_l4_ok
private def d4017 : DesubTree := (DG 0 0)
private theorem d4017_ok : checkDesubTree certSigmaS1Tbl h4001_st ((A0.setP 0 2).setS 1 2) d4017 = true := rfl
private def d4013_l2 : List DesubTree := d4017 :: d4013_l3
private theorem d4013_l2_ok : checkDesubChildren certSigmaS1Tbl h4001_st (A0.setP 0 2) 1 T 2 d4013_l2 = true := checkDesubChildren_cons_of d4017_ok d4013_l3_ok
private def d4018 : DesubTree := (DG 0 0)
private theorem d4018_ok : checkDesubTree certSigmaS1Tbl h4001_st ((A0.setP 0 2).setS 1 1) d4018 = true := rfl
private def d4013_l1 : List DesubTree := d4018 :: d4013_l2
private theorem d4013_l1_ok : checkDesubChildren certSigmaS1Tbl h4001_st (A0.setP 0 2) 1 T 1 d4013_l1 = true := checkDesubChildren_cons_of d4018_ok d4013_l2_ok
private def d4019 : DesubTree := (DG 0 0)
private theorem d4019_ok : checkDesubTree certSigmaS1Tbl h4001_st ((A0.setP 0 2).setS 1 0) d4019 = true := rfl
private def d4013_l0 : List DesubTree := d4019 :: d4013_l1
private theorem d4013_l0_ok : checkDesubChildren certSigmaS1Tbl h4001_st (A0.setP 0 2) 1 T 0 d4013_l0 = true := checkDesubChildren_cons_of d4019_ok d4013_l1_ok
private def d4013 : DesubTree := BS 1 d4013_l0
private theorem d4013_ok : checkDesubTree certSigmaS1Tbl h4001_st (A0.setP 0 2) d4013 = true := checkDesubTree_branchS_of rfl d4013_l0_ok
private def d4002_l2 : List DesubTree := d4013 :: d4002_l3
private theorem d4002_l2_ok : checkDesubChildren certSigmaS1Tbl h4001_st A0 0 F 2 d4002_l2 = true := checkDesubChildren_cons_of d4013_ok d4002_l3_ok
private def d4020_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d4020_tl_ok : checkDesubChildren certSigmaS1Tbl h4001_st (A0.setP 0 1) 1 T 4 d4020_tl = true := rfl
private def d4021 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d4021_ok : checkDesubTree certSigmaS1Tbl h4001_st ((A0.setP 0 1).setS 1 3) d4021 = true := rfl
private def d4020_l3 : List DesubTree := d4021 :: d4020_tl
private theorem d4020_l3_ok : checkDesubChildren certSigmaS1Tbl h4001_st (A0.setP 0 1) 1 T 3 d4020_l3 = true := checkDesubChildren_cons_of d4021_ok d4020_tl_ok
private def d4022 : DesubTree := (DG 0 0)
private theorem d4022_ok : checkDesubTree certSigmaS1Tbl h4001_st ((A0.setP 0 1).setS 1 2) d4022 = true := rfl
private def d4020_l2 : List DesubTree := d4022 :: d4020_l3
private theorem d4020_l2_ok : checkDesubChildren certSigmaS1Tbl h4001_st (A0.setP 0 1) 1 T 2 d4020_l2 = true := checkDesubChildren_cons_of d4022_ok d4020_l3_ok
private def d4023 : DesubTree := (DG 0 0)
private theorem d4023_ok : checkDesubTree certSigmaS1Tbl h4001_st ((A0.setP 0 1).setS 1 1) d4023 = true := rfl
private def d4020_l1 : List DesubTree := d4023 :: d4020_l2
private theorem d4020_l1_ok : checkDesubChildren certSigmaS1Tbl h4001_st (A0.setP 0 1) 1 T 1 d4020_l1 = true := checkDesubChildren_cons_of d4023_ok d4020_l2_ok
private def d4024 : DesubTree := (DG 0 0)
private theorem d4024_ok : checkDesubTree certSigmaS1Tbl h4001_st ((A0.setP 0 1).setS 1 0) d4024 = true := rfl
private def d4020_l0 : List DesubTree := d4024 :: d4020_l1
private theorem d4020_l0_ok : checkDesubChildren certSigmaS1Tbl h4001_st (A0.setP 0 1) 1 T 0 d4020_l0 = true := checkDesubChildren_cons_of d4024_ok d4020_l1_ok
private def d4020 : DesubTree := BS 1 d4020_l0
private theorem d4020_ok : checkDesubTree certSigmaS1Tbl h4001_st (A0.setP 0 1) d4020 = true := checkDesubTree_branchS_of rfl d4020_l0_ok
private def d4002_l1 : List DesubTree := d4020 :: d4002_l2
private theorem d4002_l1_ok : checkDesubChildren certSigmaS1Tbl h4001_st A0 0 F 1 d4002_l1 = true := checkDesubChildren_cons_of d4020_ok d4002_l2_ok
private def d4025 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d4025_ok : checkDesubTree certSigmaS1Tbl h4001_st (A0.setP 0 0) d4025 = true := rfl
private def d4002_l0 : List DesubTree := d4025 :: d4002_l1
private theorem d4002_l0_ok : checkDesubChildren certSigmaS1Tbl h4001_st A0 0 F 0 d4002_l0 = true := checkDesubChildren_cons_of d4025_ok d4002_l1_ok
private def d4002 : DesubTree := BP 0 d4002_l0
private theorem d4002_ok : checkDesubTree certSigmaS1Tbl h4001_st A0 d4002 = true := checkDesubTree_branchP_of rfl d4002_l0_ok
private def h4001 : HereWit := HD d4002
private theorem h4001_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,T,F,F,T,T,F,F] h4001 = true := checkHereWit_deadDesub_of (st' := h4001_st) rfl d4002_ok
private def t4026 : ShortTree := PF
private theorem t4026_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,T,F,F,T,T,F,F,F] t4026 = true := rfl
private def h4028_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,T,F,F,T,T,F,F,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,T,F,F,T]] [] [])] 7)
private def d4029_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d4029_tl_ok : checkDesubChildren certSigmaS1Tbl h4028_st A0 0 F 8 d4029_tl = true := rfl
private def d4030 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d4030_ok : checkDesubTree certSigmaS1Tbl h4028_st (A0.setP 0 7) d4030 = true := rfl
private def d4029_l7 : List DesubTree := d4030 :: d4029_tl
private theorem d4029_l7_ok : checkDesubChildren certSigmaS1Tbl h4028_st A0 0 F 7 d4029_l7 = true := checkDesubChildren_cons_of d4030_ok d4029_tl_ok
private def d4031 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d4031_ok : checkDesubTree certSigmaS1Tbl h4028_st (A0.setP 0 6) d4031 = true := rfl
private def d4029_l6 : List DesubTree := d4031 :: d4029_l7
private theorem d4029_l6_ok : checkDesubChildren certSigmaS1Tbl h4028_st A0 0 F 6 d4029_l6 = true := checkDesubChildren_cons_of d4031_ok d4029_l7_ok
private def d4032 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d4032_ok : checkDesubTree certSigmaS1Tbl h4028_st (A0.setP 0 5) d4032 = true := rfl
private def d4029_l5 : List DesubTree := d4032 :: d4029_l6
private theorem d4029_l5_ok : checkDesubChildren certSigmaS1Tbl h4028_st A0 0 F 5 d4029_l5 = true := checkDesubChildren_cons_of d4032_ok d4029_l6_ok
private def d4033 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d4033_ok : checkDesubTree certSigmaS1Tbl h4028_st (A0.setP 0 4) d4033 = true := rfl
private def d4029_l4 : List DesubTree := d4033 :: d4029_l5
private theorem d4029_l4_ok : checkDesubChildren certSigmaS1Tbl h4028_st A0 0 F 4 d4029_l4 = true := checkDesubChildren_cons_of d4033_ok d4029_l5_ok
private def d4034_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d4034_tl_ok : checkDesubChildren certSigmaS1Tbl h4028_st (A0.setP 0 3) 1 T 5 d4034_tl = true := rfl
private def d4035 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d4035_ok : checkDesubTree certSigmaS1Tbl h4028_st ((A0.setP 0 3).setS 1 4) d4035 = true := rfl
private def d4034_l4 : List DesubTree := d4035 :: d4034_tl
private theorem d4034_l4_ok : checkDesubChildren certSigmaS1Tbl h4028_st (A0.setP 0 3) 1 T 4 d4034_l4 = true := checkDesubChildren_cons_of d4035_ok d4034_tl_ok
private def d4036 : DesubTree := (DG 0 0)
private theorem d4036_ok : checkDesubTree certSigmaS1Tbl h4028_st ((A0.setP 0 3).setS 1 3) d4036 = true := rfl
private def d4034_l3 : List DesubTree := d4036 :: d4034_l4
private theorem d4034_l3_ok : checkDesubChildren certSigmaS1Tbl h4028_st (A0.setP 0 3) 1 T 3 d4034_l3 = true := checkDesubChildren_cons_of d4036_ok d4034_l4_ok
private def d4037 : DesubTree := (DG 0 0)
private theorem d4037_ok : checkDesubTree certSigmaS1Tbl h4028_st ((A0.setP 0 3).setS 1 2) d4037 = true := rfl
private def d4034_l2 : List DesubTree := d4037 :: d4034_l3
private theorem d4034_l2_ok : checkDesubChildren certSigmaS1Tbl h4028_st (A0.setP 0 3) 1 T 2 d4034_l2 = true := checkDesubChildren_cons_of d4037_ok d4034_l3_ok
private def d4038 : DesubTree := (DG 0 0)
private theorem d4038_ok : checkDesubTree certSigmaS1Tbl h4028_st ((A0.setP 0 3).setS 1 1) d4038 = true := rfl
private def d4034_l1 : List DesubTree := d4038 :: d4034_l2
private theorem d4034_l1_ok : checkDesubChildren certSigmaS1Tbl h4028_st (A0.setP 0 3) 1 T 1 d4034_l1 = true := checkDesubChildren_cons_of d4038_ok d4034_l2_ok
private def d4039 : DesubTree := (DG 0 0)
private theorem d4039_ok : checkDesubTree certSigmaS1Tbl h4028_st ((A0.setP 0 3).setS 1 0) d4039 = true := rfl
private def d4034_l0 : List DesubTree := d4039 :: d4034_l1
private theorem d4034_l0_ok : checkDesubChildren certSigmaS1Tbl h4028_st (A0.setP 0 3) 1 T 0 d4034_l0 = true := checkDesubChildren_cons_of d4039_ok d4034_l1_ok
private def d4034 : DesubTree := BS 1 d4034_l0
private theorem d4034_ok : checkDesubTree certSigmaS1Tbl h4028_st (A0.setP 0 3) d4034 = true := checkDesubTree_branchS_of rfl d4034_l0_ok
private def d4029_l3 : List DesubTree := d4034 :: d4029_l4
private theorem d4029_l3_ok : checkDesubChildren certSigmaS1Tbl h4028_st A0 0 F 3 d4029_l3 = true := checkDesubChildren_cons_of d4034_ok d4029_l4_ok
private def d4040_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d4040_tl_ok : checkDesubChildren certSigmaS1Tbl h4028_st (A0.setP 0 2) 1 T 6 d4040_tl = true := rfl
private def d4041 : DesubTree := (DG 0 0)
private theorem d4041_ok : checkDesubTree certSigmaS1Tbl h4028_st ((A0.setP 0 2).setS 1 5) d4041 = true := rfl
private def d4040_l5 : List DesubTree := d4041 :: d4040_tl
private theorem d4040_l5_ok : checkDesubChildren certSigmaS1Tbl h4028_st (A0.setP 0 2) 1 T 5 d4040_l5 = true := checkDesubChildren_cons_of d4041_ok d4040_tl_ok
private def d4042 : DesubTree := (DG 0 0)
private theorem d4042_ok : checkDesubTree certSigmaS1Tbl h4028_st ((A0.setP 0 2).setS 1 4) d4042 = true := rfl
private def d4040_l4 : List DesubTree := d4042 :: d4040_l5
private theorem d4040_l4_ok : checkDesubChildren certSigmaS1Tbl h4028_st (A0.setP 0 2) 1 T 4 d4040_l4 = true := checkDesubChildren_cons_of d4042_ok d4040_l5_ok
private def d4043 : DesubTree := (DG 0 0)
private theorem d4043_ok : checkDesubTree certSigmaS1Tbl h4028_st ((A0.setP 0 2).setS 1 3) d4043 = true := rfl
private def d4040_l3 : List DesubTree := d4043 :: d4040_l4
private theorem d4040_l3_ok : checkDesubChildren certSigmaS1Tbl h4028_st (A0.setP 0 2) 1 T 3 d4040_l3 = true := checkDesubChildren_cons_of d4043_ok d4040_l4_ok
private def d4044 : DesubTree := (DG 0 0)
private theorem d4044_ok : checkDesubTree certSigmaS1Tbl h4028_st ((A0.setP 0 2).setS 1 2) d4044 = true := rfl
private def d4040_l2 : List DesubTree := d4044 :: d4040_l3
private theorem d4040_l2_ok : checkDesubChildren certSigmaS1Tbl h4028_st (A0.setP 0 2) 1 T 2 d4040_l2 = true := checkDesubChildren_cons_of d4044_ok d4040_l3_ok
private def d4045 : DesubTree := (DG 0 0)
private theorem d4045_ok : checkDesubTree certSigmaS1Tbl h4028_st ((A0.setP 0 2).setS 1 1) d4045 = true := rfl
private def d4040_l1 : List DesubTree := d4045 :: d4040_l2
private theorem d4040_l1_ok : checkDesubChildren certSigmaS1Tbl h4028_st (A0.setP 0 2) 1 T 1 d4040_l1 = true := checkDesubChildren_cons_of d4045_ok d4040_l2_ok
private def d4046 : DesubTree := (DG 0 0)
private theorem d4046_ok : checkDesubTree certSigmaS1Tbl h4028_st ((A0.setP 0 2).setS 1 0) d4046 = true := rfl
private def d4040_l0 : List DesubTree := d4046 :: d4040_l1
private theorem d4040_l0_ok : checkDesubChildren certSigmaS1Tbl h4028_st (A0.setP 0 2) 1 T 0 d4040_l0 = true := checkDesubChildren_cons_of d4046_ok d4040_l1_ok
private def d4040 : DesubTree := BS 1 d4040_l0
private theorem d4040_ok : checkDesubTree certSigmaS1Tbl h4028_st (A0.setP 0 2) d4040 = true := checkDesubTree_branchS_of rfl d4040_l0_ok
private def d4029_l2 : List DesubTree := d4040 :: d4029_l3
private theorem d4029_l2_ok : checkDesubChildren certSigmaS1Tbl h4028_st A0 0 F 2 d4029_l2 = true := checkDesubChildren_cons_of d4040_ok d4029_l3_ok
private def d4047_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d4047_tl_ok : checkDesubChildren certSigmaS1Tbl h4028_st (A0.setP 0 1) 1 T 4 d4047_tl = true := rfl
private def d4048 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d4048_ok : checkDesubTree certSigmaS1Tbl h4028_st ((A0.setP 0 1).setS 1 3) d4048 = true := rfl
private def d4047_l3 : List DesubTree := d4048 :: d4047_tl
private theorem d4047_l3_ok : checkDesubChildren certSigmaS1Tbl h4028_st (A0.setP 0 1) 1 T 3 d4047_l3 = true := checkDesubChildren_cons_of d4048_ok d4047_tl_ok
private def d4049 : DesubTree := (DG 0 0)
private theorem d4049_ok : checkDesubTree certSigmaS1Tbl h4028_st ((A0.setP 0 1).setS 1 2) d4049 = true := rfl
private def d4047_l2 : List DesubTree := d4049 :: d4047_l3
private theorem d4047_l2_ok : checkDesubChildren certSigmaS1Tbl h4028_st (A0.setP 0 1) 1 T 2 d4047_l2 = true := checkDesubChildren_cons_of d4049_ok d4047_l3_ok
private def d4050 : DesubTree := (DG 0 0)
private theorem d4050_ok : checkDesubTree certSigmaS1Tbl h4028_st ((A0.setP 0 1).setS 1 1) d4050 = true := rfl
private def d4047_l1 : List DesubTree := d4050 :: d4047_l2
private theorem d4047_l1_ok : checkDesubChildren certSigmaS1Tbl h4028_st (A0.setP 0 1) 1 T 1 d4047_l1 = true := checkDesubChildren_cons_of d4050_ok d4047_l2_ok
private def d4051 : DesubTree := (DG 0 0)
private theorem d4051_ok : checkDesubTree certSigmaS1Tbl h4028_st ((A0.setP 0 1).setS 1 0) d4051 = true := rfl
private def d4047_l0 : List DesubTree := d4051 :: d4047_l1
private theorem d4047_l0_ok : checkDesubChildren certSigmaS1Tbl h4028_st (A0.setP 0 1) 1 T 0 d4047_l0 = true := checkDesubChildren_cons_of d4051_ok d4047_l1_ok
private def d4047 : DesubTree := BS 1 d4047_l0
private theorem d4047_ok : checkDesubTree certSigmaS1Tbl h4028_st (A0.setP 0 1) d4047 = true := checkDesubTree_branchS_of rfl d4047_l0_ok
private def d4029_l1 : List DesubTree := d4047 :: d4029_l2
private theorem d4029_l1_ok : checkDesubChildren certSigmaS1Tbl h4028_st A0 0 F 1 d4029_l1 = true := checkDesubChildren_cons_of d4047_ok d4029_l2_ok
private def d4052 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d4052_ok : checkDesubTree certSigmaS1Tbl h4028_st (A0.setP 0 0) d4052 = true := rfl
private def d4029_l0 : List DesubTree := d4052 :: d4029_l1
private theorem d4029_l0_ok : checkDesubChildren certSigmaS1Tbl h4028_st A0 0 F 0 d4029_l0 = true := checkDesubChildren_cons_of d4052_ok d4029_l1_ok
private def d4029 : DesubTree := BP 0 d4029_l0
private theorem d4029_ok : checkDesubTree certSigmaS1Tbl h4028_st A0 d4029 = true := checkDesubTree_branchP_of rfl d4029_l0_ok
private def h4028 : HereWit := HD d4029
private theorem h4028_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,T,F,F,T,T,F,F,T] h4028 = true := checkHereWit_deadDesub_of (st' := h4028_st) rfl d4029_ok
private def h4054_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F]] [] [])] 7)
private def d4055_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d4055_tl_ok : checkDesubChildren certSigmaS1Tbl h4054_st A0 0 F 8 d4055_tl = true := rfl
private def d4056 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d4056_ok : checkDesubTree certSigmaS1Tbl h4054_st (A0.setP 0 7) d4056 = true := rfl
private def d4055_l7 : List DesubTree := d4056 :: d4055_tl
private theorem d4055_l7_ok : checkDesubChildren certSigmaS1Tbl h4054_st A0 0 F 7 d4055_l7 = true := checkDesubChildren_cons_of d4056_ok d4055_tl_ok
private def d4057 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d4057_ok : checkDesubTree certSigmaS1Tbl h4054_st (A0.setP 0 6) d4057 = true := rfl
private def d4055_l6 : List DesubTree := d4057 :: d4055_l7
private theorem d4055_l6_ok : checkDesubChildren certSigmaS1Tbl h4054_st A0 0 F 6 d4055_l6 = true := checkDesubChildren_cons_of d4057_ok d4055_l7_ok
private def d4058 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d4058_ok : checkDesubTree certSigmaS1Tbl h4054_st (A0.setP 0 5) d4058 = true := rfl
private def d4055_l5 : List DesubTree := d4058 :: d4055_l6
private theorem d4055_l5_ok : checkDesubChildren certSigmaS1Tbl h4054_st A0 0 F 5 d4055_l5 = true := checkDesubChildren_cons_of d4058_ok d4055_l6_ok
private def d4059 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d4059_ok : checkDesubTree certSigmaS1Tbl h4054_st (A0.setP 0 4) d4059 = true := rfl
private def d4055_l4 : List DesubTree := d4059 :: d4055_l5
private theorem d4055_l4_ok : checkDesubChildren certSigmaS1Tbl h4054_st A0 0 F 4 d4055_l4 = true := checkDesubChildren_cons_of d4059_ok d4055_l5_ok
private def d4060_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d4060_tl_ok : checkDesubChildren certSigmaS1Tbl h4054_st (A0.setP 0 3) 1 T 5 d4060_tl = true := rfl
private def d4061 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d4061_ok : checkDesubTree certSigmaS1Tbl h4054_st ((A0.setP 0 3).setS 1 4) d4061 = true := rfl
private def d4060_l4 : List DesubTree := d4061 :: d4060_tl
private theorem d4060_l4_ok : checkDesubChildren certSigmaS1Tbl h4054_st (A0.setP 0 3) 1 T 4 d4060_l4 = true := checkDesubChildren_cons_of d4061_ok d4060_tl_ok
private def d4062 : DesubTree := (DG 0 0)
private theorem d4062_ok : checkDesubTree certSigmaS1Tbl h4054_st ((A0.setP 0 3).setS 1 3) d4062 = true := rfl
private def d4060_l3 : List DesubTree := d4062 :: d4060_l4
private theorem d4060_l3_ok : checkDesubChildren certSigmaS1Tbl h4054_st (A0.setP 0 3) 1 T 3 d4060_l3 = true := checkDesubChildren_cons_of d4062_ok d4060_l4_ok
private def d4063 : DesubTree := (DG 0 0)
private theorem d4063_ok : checkDesubTree certSigmaS1Tbl h4054_st ((A0.setP 0 3).setS 1 2) d4063 = true := rfl
private def d4060_l2 : List DesubTree := d4063 :: d4060_l3
private theorem d4060_l2_ok : checkDesubChildren certSigmaS1Tbl h4054_st (A0.setP 0 3) 1 T 2 d4060_l2 = true := checkDesubChildren_cons_of d4063_ok d4060_l3_ok
private def d4064 : DesubTree := (DG 0 0)
private theorem d4064_ok : checkDesubTree certSigmaS1Tbl h4054_st ((A0.setP 0 3).setS 1 1) d4064 = true := rfl
private def d4060_l1 : List DesubTree := d4064 :: d4060_l2
private theorem d4060_l1_ok : checkDesubChildren certSigmaS1Tbl h4054_st (A0.setP 0 3) 1 T 1 d4060_l1 = true := checkDesubChildren_cons_of d4064_ok d4060_l2_ok
private def d4065 : DesubTree := (DG 0 0)
private theorem d4065_ok : checkDesubTree certSigmaS1Tbl h4054_st ((A0.setP 0 3).setS 1 0) d4065 = true := rfl
private def d4060_l0 : List DesubTree := d4065 :: d4060_l1
private theorem d4060_l0_ok : checkDesubChildren certSigmaS1Tbl h4054_st (A0.setP 0 3) 1 T 0 d4060_l0 = true := checkDesubChildren_cons_of d4065_ok d4060_l1_ok
private def d4060 : DesubTree := BS 1 d4060_l0
private theorem d4060_ok : checkDesubTree certSigmaS1Tbl h4054_st (A0.setP 0 3) d4060 = true := checkDesubTree_branchS_of rfl d4060_l0_ok
private def d4055_l3 : List DesubTree := d4060 :: d4055_l4
private theorem d4055_l3_ok : checkDesubChildren certSigmaS1Tbl h4054_st A0 0 F 3 d4055_l3 = true := checkDesubChildren_cons_of d4060_ok d4055_l4_ok
private def d4066_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d4066_tl_ok : checkDesubChildren certSigmaS1Tbl h4054_st (A0.setP 0 2) 1 T 6 d4066_tl = true := rfl
private def d4067 : DesubTree := (DG 0 0)
private theorem d4067_ok : checkDesubTree certSigmaS1Tbl h4054_st ((A0.setP 0 2).setS 1 5) d4067 = true := rfl
private def d4066_l5 : List DesubTree := d4067 :: d4066_tl
private theorem d4066_l5_ok : checkDesubChildren certSigmaS1Tbl h4054_st (A0.setP 0 2) 1 T 5 d4066_l5 = true := checkDesubChildren_cons_of d4067_ok d4066_tl_ok
private def d4068 : DesubTree := (DG 0 0)
private theorem d4068_ok : checkDesubTree certSigmaS1Tbl h4054_st ((A0.setP 0 2).setS 1 4) d4068 = true := rfl
private def d4066_l4 : List DesubTree := d4068 :: d4066_l5
private theorem d4066_l4_ok : checkDesubChildren certSigmaS1Tbl h4054_st (A0.setP 0 2) 1 T 4 d4066_l4 = true := checkDesubChildren_cons_of d4068_ok d4066_l5_ok
private def d4069 : DesubTree := (DG 0 0)
private theorem d4069_ok : checkDesubTree certSigmaS1Tbl h4054_st ((A0.setP 0 2).setS 1 3) d4069 = true := rfl
private def d4066_l3 : List DesubTree := d4069 :: d4066_l4
private theorem d4066_l3_ok : checkDesubChildren certSigmaS1Tbl h4054_st (A0.setP 0 2) 1 T 3 d4066_l3 = true := checkDesubChildren_cons_of d4069_ok d4066_l4_ok
private def d4070 : DesubTree := (DG 0 0)
private theorem d4070_ok : checkDesubTree certSigmaS1Tbl h4054_st ((A0.setP 0 2).setS 1 2) d4070 = true := rfl
private def d4066_l2 : List DesubTree := d4070 :: d4066_l3
private theorem d4066_l2_ok : checkDesubChildren certSigmaS1Tbl h4054_st (A0.setP 0 2) 1 T 2 d4066_l2 = true := checkDesubChildren_cons_of d4070_ok d4066_l3_ok
private def d4071 : DesubTree := (DG 0 0)
private theorem d4071_ok : checkDesubTree certSigmaS1Tbl h4054_st ((A0.setP 0 2).setS 1 1) d4071 = true := rfl
private def d4066_l1 : List DesubTree := d4071 :: d4066_l2
private theorem d4066_l1_ok : checkDesubChildren certSigmaS1Tbl h4054_st (A0.setP 0 2) 1 T 1 d4066_l1 = true := checkDesubChildren_cons_of d4071_ok d4066_l2_ok
private def d4072 : DesubTree := (DG 0 0)
private theorem d4072_ok : checkDesubTree certSigmaS1Tbl h4054_st ((A0.setP 0 2).setS 1 0) d4072 = true := rfl
private def d4066_l0 : List DesubTree := d4072 :: d4066_l1
private theorem d4066_l0_ok : checkDesubChildren certSigmaS1Tbl h4054_st (A0.setP 0 2) 1 T 0 d4066_l0 = true := checkDesubChildren_cons_of d4072_ok d4066_l1_ok
private def d4066 : DesubTree := BS 1 d4066_l0
private theorem d4066_ok : checkDesubTree certSigmaS1Tbl h4054_st (A0.setP 0 2) d4066 = true := checkDesubTree_branchS_of rfl d4066_l0_ok
private def d4055_l2 : List DesubTree := d4066 :: d4055_l3
private theorem d4055_l2_ok : checkDesubChildren certSigmaS1Tbl h4054_st A0 0 F 2 d4055_l2 = true := checkDesubChildren_cons_of d4066_ok d4055_l3_ok
private def d4073_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d4073_tl_ok : checkDesubChildren certSigmaS1Tbl h4054_st (A0.setP 0 1) 1 T 4 d4073_tl = true := rfl
private def d4074 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d4074_ok : checkDesubTree certSigmaS1Tbl h4054_st ((A0.setP 0 1).setS 1 3) d4074 = true := rfl
private def d4073_l3 : List DesubTree := d4074 :: d4073_tl
private theorem d4073_l3_ok : checkDesubChildren certSigmaS1Tbl h4054_st (A0.setP 0 1) 1 T 3 d4073_l3 = true := checkDesubChildren_cons_of d4074_ok d4073_tl_ok
private def d4075 : DesubTree := (DG 0 0)
private theorem d4075_ok : checkDesubTree certSigmaS1Tbl h4054_st ((A0.setP 0 1).setS 1 2) d4075 = true := rfl
private def d4073_l2 : List DesubTree := d4075 :: d4073_l3
private theorem d4073_l2_ok : checkDesubChildren certSigmaS1Tbl h4054_st (A0.setP 0 1) 1 T 2 d4073_l2 = true := checkDesubChildren_cons_of d4075_ok d4073_l3_ok
private def d4076 : DesubTree := (DG 0 0)
private theorem d4076_ok : checkDesubTree certSigmaS1Tbl h4054_st ((A0.setP 0 1).setS 1 1) d4076 = true := rfl
private def d4073_l1 : List DesubTree := d4076 :: d4073_l2
private theorem d4073_l1_ok : checkDesubChildren certSigmaS1Tbl h4054_st (A0.setP 0 1) 1 T 1 d4073_l1 = true := checkDesubChildren_cons_of d4076_ok d4073_l2_ok
private def d4077 : DesubTree := (DG 0 0)
private theorem d4077_ok : checkDesubTree certSigmaS1Tbl h4054_st ((A0.setP 0 1).setS 1 0) d4077 = true := rfl
private def d4073_l0 : List DesubTree := d4077 :: d4073_l1
private theorem d4073_l0_ok : checkDesubChildren certSigmaS1Tbl h4054_st (A0.setP 0 1) 1 T 0 d4073_l0 = true := checkDesubChildren_cons_of d4077_ok d4073_l1_ok
private def d4073 : DesubTree := BS 1 d4073_l0
private theorem d4073_ok : checkDesubTree certSigmaS1Tbl h4054_st (A0.setP 0 1) d4073 = true := checkDesubTree_branchS_of rfl d4073_l0_ok
private def d4055_l1 : List DesubTree := d4073 :: d4055_l2
private theorem d4055_l1_ok : checkDesubChildren certSigmaS1Tbl h4054_st A0 0 F 1 d4055_l1 = true := checkDesubChildren_cons_of d4073_ok d4055_l2_ok
private def d4078 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d4078_ok : checkDesubTree certSigmaS1Tbl h4054_st (A0.setP 0 0) d4078 = true := rfl
private def d4055_l0 : List DesubTree := d4078 :: d4055_l1
private theorem d4055_l0_ok : checkDesubChildren certSigmaS1Tbl h4054_st A0 0 F 0 d4055_l0 = true := checkDesubChildren_cons_of d4078_ok d4055_l1_ok
private def d4055 : DesubTree := BP 0 d4055_l0
private theorem d4055_ok : checkDesubTree certSigmaS1Tbl h4054_st A0 d4055 = true := checkDesubTree_branchP_of rfl d4055_l0_ok
private def h4054 : HereWit := HD d4055
private theorem h4054_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,T,F,F,T,T,F,F,T,F] h4054 = true := checkHereWit_deadDesub_of (st' := h4054_st) rfl d4055_ok
private def h4080_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F]] [] [])] 7)
private def d4081_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d4081_tl_ok : checkDesubChildren certSigmaS1Tbl h4080_st A0 0 F 8 d4081_tl = true := rfl
private def d4082 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d4082_ok : checkDesubTree certSigmaS1Tbl h4080_st (A0.setP 0 7) d4082 = true := rfl
private def d4081_l7 : List DesubTree := d4082 :: d4081_tl
private theorem d4081_l7_ok : checkDesubChildren certSigmaS1Tbl h4080_st A0 0 F 7 d4081_l7 = true := checkDesubChildren_cons_of d4082_ok d4081_tl_ok
private def d4083 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d4083_ok : checkDesubTree certSigmaS1Tbl h4080_st (A0.setP 0 6) d4083 = true := rfl
private def d4081_l6 : List DesubTree := d4083 :: d4081_l7
private theorem d4081_l6_ok : checkDesubChildren certSigmaS1Tbl h4080_st A0 0 F 6 d4081_l6 = true := checkDesubChildren_cons_of d4083_ok d4081_l7_ok
private def d4084 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d4084_ok : checkDesubTree certSigmaS1Tbl h4080_st (A0.setP 0 5) d4084 = true := rfl
private def d4081_l5 : List DesubTree := d4084 :: d4081_l6
private theorem d4081_l5_ok : checkDesubChildren certSigmaS1Tbl h4080_st A0 0 F 5 d4081_l5 = true := checkDesubChildren_cons_of d4084_ok d4081_l6_ok
private def d4085 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d4085_ok : checkDesubTree certSigmaS1Tbl h4080_st (A0.setP 0 4) d4085 = true := rfl
private def d4081_l4 : List DesubTree := d4085 :: d4081_l5
private theorem d4081_l4_ok : checkDesubChildren certSigmaS1Tbl h4080_st A0 0 F 4 d4081_l4 = true := checkDesubChildren_cons_of d4085_ok d4081_l5_ok
private def d4086_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d4086_tl_ok : checkDesubChildren certSigmaS1Tbl h4080_st (A0.setP 0 3) 1 T 5 d4086_tl = true := rfl
private def d4087 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d4087_ok : checkDesubTree certSigmaS1Tbl h4080_st ((A0.setP 0 3).setS 1 4) d4087 = true := rfl
private def d4086_l4 : List DesubTree := d4087 :: d4086_tl
private theorem d4086_l4_ok : checkDesubChildren certSigmaS1Tbl h4080_st (A0.setP 0 3) 1 T 4 d4086_l4 = true := checkDesubChildren_cons_of d4087_ok d4086_tl_ok
private def d4088 : DesubTree := (DG 0 0)
private theorem d4088_ok : checkDesubTree certSigmaS1Tbl h4080_st ((A0.setP 0 3).setS 1 3) d4088 = true := rfl
private def d4086_l3 : List DesubTree := d4088 :: d4086_l4
private theorem d4086_l3_ok : checkDesubChildren certSigmaS1Tbl h4080_st (A0.setP 0 3) 1 T 3 d4086_l3 = true := checkDesubChildren_cons_of d4088_ok d4086_l4_ok
private def d4089 : DesubTree := (DG 0 0)
private theorem d4089_ok : checkDesubTree certSigmaS1Tbl h4080_st ((A0.setP 0 3).setS 1 2) d4089 = true := rfl
private def d4086_l2 : List DesubTree := d4089 :: d4086_l3
private theorem d4086_l2_ok : checkDesubChildren certSigmaS1Tbl h4080_st (A0.setP 0 3) 1 T 2 d4086_l2 = true := checkDesubChildren_cons_of d4089_ok d4086_l3_ok
private def d4090 : DesubTree := (DG 0 0)
private theorem d4090_ok : checkDesubTree certSigmaS1Tbl h4080_st ((A0.setP 0 3).setS 1 1) d4090 = true := rfl
private def d4086_l1 : List DesubTree := d4090 :: d4086_l2
private theorem d4086_l1_ok : checkDesubChildren certSigmaS1Tbl h4080_st (A0.setP 0 3) 1 T 1 d4086_l1 = true := checkDesubChildren_cons_of d4090_ok d4086_l2_ok
private def d4091 : DesubTree := (DG 0 0)
private theorem d4091_ok : checkDesubTree certSigmaS1Tbl h4080_st ((A0.setP 0 3).setS 1 0) d4091 = true := rfl
private def d4086_l0 : List DesubTree := d4091 :: d4086_l1
private theorem d4086_l0_ok : checkDesubChildren certSigmaS1Tbl h4080_st (A0.setP 0 3) 1 T 0 d4086_l0 = true := checkDesubChildren_cons_of d4091_ok d4086_l1_ok
private def d4086 : DesubTree := BS 1 d4086_l0
private theorem d4086_ok : checkDesubTree certSigmaS1Tbl h4080_st (A0.setP 0 3) d4086 = true := checkDesubTree_branchS_of rfl d4086_l0_ok
private def d4081_l3 : List DesubTree := d4086 :: d4081_l4
private theorem d4081_l3_ok : checkDesubChildren certSigmaS1Tbl h4080_st A0 0 F 3 d4081_l3 = true := checkDesubChildren_cons_of d4086_ok d4081_l4_ok
private def d4092_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d4092_tl_ok : checkDesubChildren certSigmaS1Tbl h4080_st (A0.setP 0 2) 1 T 6 d4092_tl = true := rfl
private def d4093 : DesubTree := (DG 0 0)
private theorem d4093_ok : checkDesubTree certSigmaS1Tbl h4080_st ((A0.setP 0 2).setS 1 5) d4093 = true := rfl
private def d4092_l5 : List DesubTree := d4093 :: d4092_tl
private theorem d4092_l5_ok : checkDesubChildren certSigmaS1Tbl h4080_st (A0.setP 0 2) 1 T 5 d4092_l5 = true := checkDesubChildren_cons_of d4093_ok d4092_tl_ok
private def d4094 : DesubTree := (DG 0 0)
private theorem d4094_ok : checkDesubTree certSigmaS1Tbl h4080_st ((A0.setP 0 2).setS 1 4) d4094 = true := rfl
private def d4092_l4 : List DesubTree := d4094 :: d4092_l5
private theorem d4092_l4_ok : checkDesubChildren certSigmaS1Tbl h4080_st (A0.setP 0 2) 1 T 4 d4092_l4 = true := checkDesubChildren_cons_of d4094_ok d4092_l5_ok
private def d4095 : DesubTree := (DG 0 0)
private theorem d4095_ok : checkDesubTree certSigmaS1Tbl h4080_st ((A0.setP 0 2).setS 1 3) d4095 = true := rfl
private def d4092_l3 : List DesubTree := d4095 :: d4092_l4
private theorem d4092_l3_ok : checkDesubChildren certSigmaS1Tbl h4080_st (A0.setP 0 2) 1 T 3 d4092_l3 = true := checkDesubChildren_cons_of d4095_ok d4092_l4_ok
private def d4096 : DesubTree := (DG 0 0)
private theorem d4096_ok : checkDesubTree certSigmaS1Tbl h4080_st ((A0.setP 0 2).setS 1 2) d4096 = true := rfl
private def d4092_l2 : List DesubTree := d4096 :: d4092_l3
private theorem d4092_l2_ok : checkDesubChildren certSigmaS1Tbl h4080_st (A0.setP 0 2) 1 T 2 d4092_l2 = true := checkDesubChildren_cons_of d4096_ok d4092_l3_ok
private def d4097 : DesubTree := (DG 0 0)
private theorem d4097_ok : checkDesubTree certSigmaS1Tbl h4080_st ((A0.setP 0 2).setS 1 1) d4097 = true := rfl
private def d4092_l1 : List DesubTree := d4097 :: d4092_l2
private theorem d4092_l1_ok : checkDesubChildren certSigmaS1Tbl h4080_st (A0.setP 0 2) 1 T 1 d4092_l1 = true := checkDesubChildren_cons_of d4097_ok d4092_l2_ok
private def d4098 : DesubTree := (DG 0 0)
private theorem d4098_ok : checkDesubTree certSigmaS1Tbl h4080_st ((A0.setP 0 2).setS 1 0) d4098 = true := rfl
private def d4092_l0 : List DesubTree := d4098 :: d4092_l1
private theorem d4092_l0_ok : checkDesubChildren certSigmaS1Tbl h4080_st (A0.setP 0 2) 1 T 0 d4092_l0 = true := checkDesubChildren_cons_of d4098_ok d4092_l1_ok
private def d4092 : DesubTree := BS 1 d4092_l0
private theorem d4092_ok : checkDesubTree certSigmaS1Tbl h4080_st (A0.setP 0 2) d4092 = true := checkDesubTree_branchS_of rfl d4092_l0_ok
private def d4081_l2 : List DesubTree := d4092 :: d4081_l3
private theorem d4081_l2_ok : checkDesubChildren certSigmaS1Tbl h4080_st A0 0 F 2 d4081_l2 = true := checkDesubChildren_cons_of d4092_ok d4081_l3_ok
private def d4099_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d4099_tl_ok : checkDesubChildren certSigmaS1Tbl h4080_st (A0.setP 0 1) 1 T 4 d4099_tl = true := rfl
private def d4100 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d4100_ok : checkDesubTree certSigmaS1Tbl h4080_st ((A0.setP 0 1).setS 1 3) d4100 = true := rfl
private def d4099_l3 : List DesubTree := d4100 :: d4099_tl
private theorem d4099_l3_ok : checkDesubChildren certSigmaS1Tbl h4080_st (A0.setP 0 1) 1 T 3 d4099_l3 = true := checkDesubChildren_cons_of d4100_ok d4099_tl_ok
private def d4101 : DesubTree := (DG 0 0)
private theorem d4101_ok : checkDesubTree certSigmaS1Tbl h4080_st ((A0.setP 0 1).setS 1 2) d4101 = true := rfl
private def d4099_l2 : List DesubTree := d4101 :: d4099_l3
private theorem d4099_l2_ok : checkDesubChildren certSigmaS1Tbl h4080_st (A0.setP 0 1) 1 T 2 d4099_l2 = true := checkDesubChildren_cons_of d4101_ok d4099_l3_ok
private def d4102 : DesubTree := (DG 0 0)
private theorem d4102_ok : checkDesubTree certSigmaS1Tbl h4080_st ((A0.setP 0 1).setS 1 1) d4102 = true := rfl
private def d4099_l1 : List DesubTree := d4102 :: d4099_l2
private theorem d4099_l1_ok : checkDesubChildren certSigmaS1Tbl h4080_st (A0.setP 0 1) 1 T 1 d4099_l1 = true := checkDesubChildren_cons_of d4102_ok d4099_l2_ok
private def d4103 : DesubTree := (DG 0 0)
private theorem d4103_ok : checkDesubTree certSigmaS1Tbl h4080_st ((A0.setP 0 1).setS 1 0) d4103 = true := rfl
private def d4099_l0 : List DesubTree := d4103 :: d4099_l1
private theorem d4099_l0_ok : checkDesubChildren certSigmaS1Tbl h4080_st (A0.setP 0 1) 1 T 0 d4099_l0 = true := checkDesubChildren_cons_of d4103_ok d4099_l1_ok
private def d4099 : DesubTree := BS 1 d4099_l0
private theorem d4099_ok : checkDesubTree certSigmaS1Tbl h4080_st (A0.setP 0 1) d4099 = true := checkDesubTree_branchS_of rfl d4099_l0_ok
private def d4081_l1 : List DesubTree := d4099 :: d4081_l2
private theorem d4081_l1_ok : checkDesubChildren certSigmaS1Tbl h4080_st A0 0 F 1 d4081_l1 = true := checkDesubChildren_cons_of d4099_ok d4081_l2_ok
private def d4104 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d4104_ok : checkDesubTree certSigmaS1Tbl h4080_st (A0.setP 0 0) d4104 = true := rfl
private def d4081_l0 : List DesubTree := d4104 :: d4081_l1
private theorem d4081_l0_ok : checkDesubChildren certSigmaS1Tbl h4080_st A0 0 F 0 d4081_l0 = true := checkDesubChildren_cons_of d4104_ok d4081_l1_ok
private def d4081 : DesubTree := BP 0 d4081_l0
private theorem d4081_ok : checkDesubTree certSigmaS1Tbl h4080_st A0 d4081 = true := checkDesubTree_branchP_of rfl d4081_l0_ok
private def h4080 : HereWit := HD d4081
private theorem h4080_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,T,F,F,T,T,F,F,T,F,F] h4080 = true := checkHereWit_deadDesub_of (st' := h4080_st) rfl d4081_ok
private def t4105 : ShortTree := PF
private theorem t4105_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,T,F,F,T,T,F,F,T,F,F,F] t4105 = true := rfl
private def h4107_st : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] [])] 7)
private def d4108_tl : List DesubTree := [(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])]
private theorem d4108_tl_ok : checkDesubChildren certSigmaS1Tbl h4107_st A0 0 F 8 d4108_tl = true := rfl
private def d4109 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d4109_ok : checkDesubTree certSigmaS1Tbl h4107_st (A0.setP 0 7) d4109 = true := rfl
private def d4108_l7 : List DesubTree := d4109 :: d4108_tl
private theorem d4108_l7_ok : checkDesubChildren certSigmaS1Tbl h4107_st A0 0 F 7 d4108_l7 = true := checkDesubChildren_cons_of d4109_ok d4108_tl_ok
private def d4110 : DesubTree := (BS 1 [(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d4110_ok : checkDesubTree certSigmaS1Tbl h4107_st (A0.setP 0 6) d4110 = true := rfl
private def d4108_l6 : List DesubTree := d4110 :: d4108_l7
private theorem d4108_l6_ok : checkDesubChildren certSigmaS1Tbl h4107_st A0 0 F 6 d4108_l6 = true := checkDesubChildren_cons_of d4110_ok d4108_l7_ok
private def d4111 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)])]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d4111_ok : checkDesubTree certSigmaS1Tbl h4107_st (A0.setP 0 5) d4111 = true := rfl
private def d4108_l5 : List DesubTree := d4111 :: d4108_l6
private theorem d4108_l5_ok : checkDesubChildren certSigmaS1Tbl h4107_st A0 0 F 5 d4108_l5 = true := checkDesubChildren_cons_of d4111_ok d4108_l6_ok
private def d4112 : DesubTree := (BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0)])
private theorem d4112_ok : checkDesubTree certSigmaS1Tbl h4107_st (A0.setP 0 4) d4112 = true := rfl
private def d4108_l4 : List DesubTree := d4112 :: d4108_l5
private theorem d4108_l4_ok : checkDesubChildren certSigmaS1Tbl h4107_st A0 0 F 4 d4108_l4 = true := checkDesubChildren_cons_of d4112_ok d4108_l5_ok
private def d4113_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d4113_tl_ok : checkDesubChildren certSigmaS1Tbl h4107_st (A0.setP 0 3) 1 T 5 d4113_tl = true := rfl
private def d4114 : DesubTree := (BP 2 [(DG 4 1),(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d4114_ok : checkDesubTree certSigmaS1Tbl h4107_st ((A0.setP 0 3).setS 1 4) d4114 = true := rfl
private def d4113_l4 : List DesubTree := d4114 :: d4113_tl
private theorem d4113_l4_ok : checkDesubChildren certSigmaS1Tbl h4107_st (A0.setP 0 3) 1 T 4 d4113_l4 = true := checkDesubChildren_cons_of d4114_ok d4113_tl_ok
private def d4115 : DesubTree := (DG 0 0)
private theorem d4115_ok : checkDesubTree certSigmaS1Tbl h4107_st ((A0.setP 0 3).setS 1 3) d4115 = true := rfl
private def d4113_l3 : List DesubTree := d4115 :: d4113_l4
private theorem d4113_l3_ok : checkDesubChildren certSigmaS1Tbl h4107_st (A0.setP 0 3) 1 T 3 d4113_l3 = true := checkDesubChildren_cons_of d4115_ok d4113_l4_ok
private def d4116 : DesubTree := (DG 0 0)
private theorem d4116_ok : checkDesubTree certSigmaS1Tbl h4107_st ((A0.setP 0 3).setS 1 2) d4116 = true := rfl
private def d4113_l2 : List DesubTree := d4116 :: d4113_l3
private theorem d4113_l2_ok : checkDesubChildren certSigmaS1Tbl h4107_st (A0.setP 0 3) 1 T 2 d4113_l2 = true := checkDesubChildren_cons_of d4116_ok d4113_l3_ok
private def d4117 : DesubTree := (DG 0 0)
private theorem d4117_ok : checkDesubTree certSigmaS1Tbl h4107_st ((A0.setP 0 3).setS 1 1) d4117 = true := rfl
private def d4113_l1 : List DesubTree := d4117 :: d4113_l2
private theorem d4113_l1_ok : checkDesubChildren certSigmaS1Tbl h4107_st (A0.setP 0 3) 1 T 1 d4113_l1 = true := checkDesubChildren_cons_of d4117_ok d4113_l2_ok
private def d4118 : DesubTree := (DG 0 0)
private theorem d4118_ok : checkDesubTree certSigmaS1Tbl h4107_st ((A0.setP 0 3).setS 1 0) d4118 = true := rfl
private def d4113_l0 : List DesubTree := d4118 :: d4113_l1
private theorem d4113_l0_ok : checkDesubChildren certSigmaS1Tbl h4107_st (A0.setP 0 3) 1 T 0 d4113_l0 = true := checkDesubChildren_cons_of d4118_ok d4113_l1_ok
private def d4113 : DesubTree := BS 1 d4113_l0
private theorem d4113_ok : checkDesubTree certSigmaS1Tbl h4107_st (A0.setP 0 3) d4113 = true := checkDesubTree_branchS_of rfl d4113_l0_ok
private def d4108_l3 : List DesubTree := d4113 :: d4108_l4
private theorem d4108_l3_ok : checkDesubChildren certSigmaS1Tbl h4107_st A0 0 F 3 d4108_l3 = true := checkDesubChildren_cons_of d4113_ok d4108_l4_ok
private def d4119_tl : List DesubTree := [(DG 0 0),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(BP 2 [(DG 4 1),(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])]
private theorem d4119_tl_ok : checkDesubChildren certSigmaS1Tbl h4107_st (A0.setP 0 2) 1 T 6 d4119_tl = true := rfl
private def d4120 : DesubTree := (DG 0 0)
private theorem d4120_ok : checkDesubTree certSigmaS1Tbl h4107_st ((A0.setP 0 2).setS 1 5) d4120 = true := rfl
private def d4119_l5 : List DesubTree := d4120 :: d4119_tl
private theorem d4119_l5_ok : checkDesubChildren certSigmaS1Tbl h4107_st (A0.setP 0 2) 1 T 5 d4119_l5 = true := checkDesubChildren_cons_of d4120_ok d4119_tl_ok
private def d4121 : DesubTree := (DG 0 0)
private theorem d4121_ok : checkDesubTree certSigmaS1Tbl h4107_st ((A0.setP 0 2).setS 1 4) d4121 = true := rfl
private def d4119_l4 : List DesubTree := d4121 :: d4119_l5
private theorem d4119_l4_ok : checkDesubChildren certSigmaS1Tbl h4107_st (A0.setP 0 2) 1 T 4 d4119_l4 = true := checkDesubChildren_cons_of d4121_ok d4119_l5_ok
private def d4122 : DesubTree := (DG 0 0)
private theorem d4122_ok : checkDesubTree certSigmaS1Tbl h4107_st ((A0.setP 0 2).setS 1 3) d4122 = true := rfl
private def d4119_l3 : List DesubTree := d4122 :: d4119_l4
private theorem d4119_l3_ok : checkDesubChildren certSigmaS1Tbl h4107_st (A0.setP 0 2) 1 T 3 d4119_l3 = true := checkDesubChildren_cons_of d4122_ok d4119_l4_ok
private def d4123 : DesubTree := (DG 0 0)
private theorem d4123_ok : checkDesubTree certSigmaS1Tbl h4107_st ((A0.setP 0 2).setS 1 2) d4123 = true := rfl
private def d4119_l2 : List DesubTree := d4123 :: d4119_l3
private theorem d4119_l2_ok : checkDesubChildren certSigmaS1Tbl h4107_st (A0.setP 0 2) 1 T 2 d4119_l2 = true := checkDesubChildren_cons_of d4123_ok d4119_l3_ok
private def d4124 : DesubTree := (DG 0 0)
private theorem d4124_ok : checkDesubTree certSigmaS1Tbl h4107_st ((A0.setP 0 2).setS 1 1) d4124 = true := rfl
private def d4119_l1 : List DesubTree := d4124 :: d4119_l2
private theorem d4119_l1_ok : checkDesubChildren certSigmaS1Tbl h4107_st (A0.setP 0 2) 1 T 1 d4119_l1 = true := checkDesubChildren_cons_of d4124_ok d4119_l2_ok
private def d4125 : DesubTree := (DG 0 0)
private theorem d4125_ok : checkDesubTree certSigmaS1Tbl h4107_st ((A0.setP 0 2).setS 1 0) d4125 = true := rfl
private def d4119_l0 : List DesubTree := d4125 :: d4119_l1
private theorem d4119_l0_ok : checkDesubChildren certSigmaS1Tbl h4107_st (A0.setP 0 2) 1 T 0 d4119_l0 = true := checkDesubChildren_cons_of d4125_ok d4119_l1_ok
private def d4119 : DesubTree := BS 1 d4119_l0
private theorem d4119_ok : checkDesubTree certSigmaS1Tbl h4107_st (A0.setP 0 2) d4119 = true := checkDesubTree_branchS_of rfl d4119_l0_ok
private def d4108_l2 : List DesubTree := d4119 :: d4108_l3
private theorem d4108_l2_ok : checkDesubChildren certSigmaS1Tbl h4107_st A0 0 F 2 d4108_l2 = true := checkDesubChildren_cons_of d4119_ok d4108_l3_ok
private def d4126_tl : List DesubTree := [(DG 0 0),(BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]
private theorem d4126_tl_ok : checkDesubChildren certSigmaS1Tbl h4107_st (A0.setP 0 1) 1 T 4 d4126_tl = true := rfl
private def d4127 : DesubTree := (BP 2 [(DG 4 1),(BS 0 [(DG 1 1),(DG 1 1),(DG 1 1),(DG 2 0),(DG 1 1),(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)])
private theorem d4127_ok : checkDesubTree certSigmaS1Tbl h4107_st ((A0.setP 0 1).setS 1 3) d4127 = true := rfl
private def d4126_l3 : List DesubTree := d4127 :: d4126_tl
private theorem d4126_l3_ok : checkDesubChildren certSigmaS1Tbl h4107_st (A0.setP 0 1) 1 T 3 d4126_l3 = true := checkDesubChildren_cons_of d4127_ok d4126_tl_ok
private def d4128 : DesubTree := (DG 0 0)
private theorem d4128_ok : checkDesubTree certSigmaS1Tbl h4107_st ((A0.setP 0 1).setS 1 2) d4128 = true := rfl
private def d4126_l2 : List DesubTree := d4128 :: d4126_l3
private theorem d4126_l2_ok : checkDesubChildren certSigmaS1Tbl h4107_st (A0.setP 0 1) 1 T 2 d4126_l2 = true := checkDesubChildren_cons_of d4128_ok d4126_l3_ok
private def d4129 : DesubTree := (DG 0 0)
private theorem d4129_ok : checkDesubTree certSigmaS1Tbl h4107_st ((A0.setP 0 1).setS 1 1) d4129 = true := rfl
private def d4126_l1 : List DesubTree := d4129 :: d4126_l2
private theorem d4126_l1_ok : checkDesubChildren certSigmaS1Tbl h4107_st (A0.setP 0 1) 1 T 1 d4126_l1 = true := checkDesubChildren_cons_of d4129_ok d4126_l2_ok
private def d4130 : DesubTree := (DG 0 0)
private theorem d4130_ok : checkDesubTree certSigmaS1Tbl h4107_st ((A0.setP 0 1).setS 1 0) d4130 = true := rfl
private def d4126_l0 : List DesubTree := d4130 :: d4126_l1
private theorem d4126_l0_ok : checkDesubChildren certSigmaS1Tbl h4107_st (A0.setP 0 1) 1 T 0 d4126_l0 = true := checkDesubChildren_cons_of d4130_ok d4126_l1_ok
private def d4126 : DesubTree := BS 1 d4126_l0
private theorem d4126_ok : checkDesubTree certSigmaS1Tbl h4107_st (A0.setP 0 1) d4126 = true := checkDesubTree_branchS_of rfl d4126_l0_ok
private def d4108_l1 : List DesubTree := d4126 :: d4108_l2
private theorem d4108_l1_ok : checkDesubChildren certSigmaS1Tbl h4107_st A0 0 F 1 d4108_l1 = true := checkDesubChildren_cons_of d4126_ok d4108_l2_ok
private def d4131 : DesubTree := (BS 1 [(BP 2 [(BS 0 [(DG 2 0),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1),(DG 1 1)]),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1),(DG 4 1)]),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)])
private theorem d4131_ok : checkDesubTree certSigmaS1Tbl h4107_st (A0.setP 0 0) d4131 = true := rfl
private def d4108_l0 : List DesubTree := d4131 :: d4108_l1
private theorem d4108_l0_ok : checkDesubChildren certSigmaS1Tbl h4107_st A0 0 F 0 d4108_l0 = true := checkDesubChildren_cons_of d4131_ok d4108_l1_ok
private def d4108 : DesubTree := BP 0 d4108_l0
private theorem d4108_ok : checkDesubTree certSigmaS1Tbl h4107_st A0 d4108 = true := checkDesubTree_branchP_of rfl d4108_l0_ok
private def h4107 : HereWit := HD d4108
private theorem h4107_ok : checkHereWit certSigmaS1Tbl st_503 3 [T,T,F,F,T,T,F,F,T,F,F,T] h4107 = true := checkHereWit_deadDesub_of (st' := h4107_st) rfl d4108_ok
private def t4106 : ShortTree := SL h4107
private theorem t4106_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,T,F,F,T,T,F,F,T,F,F,T] t4106 = true := checkShortTree_leaf_of rfl h4107_ok
private def t4079 : ShortTree := SN (some h4080) t4105 t4106
private theorem t4079_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,T,F,F,T,T,F,F,T,F,F] t4079 = true := checkShortTree_node_of h4080_ok t4105_ok t4106_ok
private def t4132 : ShortTree := PF
private theorem t4132_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,T,F,F,T,T,F,F,T,F,T] t4132 = true := rfl
private def t4053 : ShortTree := SN (some h4054) t4079 t4132
private theorem t4053_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,T,F,F,T,T,F,F,T,F] t4053 = true := checkShortTree_node_of h4054_ok t4079_ok t4132_ok
private def t4133 : ShortTree := PF
private theorem t4133_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,T,F,F,T,T,F,F,T,T] t4133 = true := rfl
private def t4027 : ShortTree := SN (some h4028) t4053 t4133
private theorem t4027_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,T,F,F,T,T,F,F,T] t4027 = true := checkShortTree_node_of h4028_ok t4053_ok t4133_ok
private def t4000 : ShortTree := SN (some h4001) t4026 t4027
private theorem t4000_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,T,F,F,T,T,F,F] t4000 = true := checkShortTree_node_of h4001_ok t4026_ok t4027_ok
private def t4134 : ShortTree := PF
private theorem t4134_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,T,F,F,T,T,F,T] t4134 = true := rfl
private def t3974 : ShortTree := SN (some h3975) t4000 t4134
private theorem t3974_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,T,F,F,T,T,F] t3974 = true := checkShortTree_node_of h3975_ok t4000_ok t4134_ok
private def t4135 : ShortTree := PF
private theorem t4135_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,T,F,F,T,T,T] t4135 = true := rfl
private def t3948 : ShortTree := SN (some h3949) t3974 t4135
private theorem t3948_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,T,F,F,T,T] t3948 = true := checkShortTree_node_of h3949_ok t3974_ok t4135_ok
private def t3516 : ShortTree := SN (some h3517) t3542 t3948
private theorem t3516_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,T,F,F,T] t3516 = true := checkShortTree_node_of h3517_ok t3542_ok t3948_ok
private def t3489 : ShortTree := SN (some h3490) t3515 t3516
private theorem t3489_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,T,F,F] t3489 = true := checkShortTree_node_of h3490_ok t3515_ok t3516_ok
private def t4136 : ShortTree := PF
private theorem t4136_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,T,F,T] t4136 = true := rfl
private def t3463 : ShortTree := SN (some h3464) t3489 t4136
private theorem t3463_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,T,F] t3463 = true := checkShortTree_node_of h3464_ok t3489_ok t4136_ok
private def t4137 : ShortTree := PF
private theorem t4137_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,T,T] t4137 = true := rfl
private def t3437 : ShortTree := SN (some h3438) t3463 t4137
private theorem t3437_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T,T] t3437 = true := checkShortTree_node_of h3438_ok t3463_ok t4137_ok
private def t2273 : ShortTree := SN (some h2274) t2275 t3437
private theorem t2273_ok : checkShortTree certSigmaS1Tbl st_503 3 T [T] t2273 = true := checkShortTree_node_of h2274_ok t2275_ok t3437_ok
private theorem st_503_ok : ∃ st mv, certSigmaS1Tbl.get 503 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true := by
  rcases sigmaS1P5_t1_exists with ⟨t1, t1_ok⟩
  have t0_ok : checkShortTree certSigmaS1Tbl st_503 3 T [] (SN none t1 t2273) = true :=
    checkShortTree_node_of rfl t1_ok t2273_ok
  exact sigma_state_of_get_move (st := st_503) (mv := MF 3 T (LS (SW 533 0 1 2 3 [0,1,2,3,4,5,6,7,8])) (SN none t1 t2273)) rfl (checkSigmaMove_freeze_of rfl rfl t0_ok)

theorem sigmaS1P5_ok :
    ∀ i, 503 ≤ i → i < 504 →
      ∃ st mv, certSigmaS1Tbl.get i = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true := by
  intro i hlo hhi
  exact (by omega : 503 = i) ▸ st_503_ok

end SigmaS1P5

end XYXAvoid
