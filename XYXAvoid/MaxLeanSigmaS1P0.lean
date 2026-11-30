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
# Pure-Kernel `W_sigma` Verification Part 0 for `S1` (states 0..95)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS1P0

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

private def st_0 : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,3,2] [[],[]] [] [])] 0)
private def h2 : HereWit := (HS (SW 2 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h2_ok : checkHereWit certSigmaS1Tbl st_0 0 [F] h2 = true := rfl
private def h4 : HereWit := (HS (SW 3 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h4_ok : checkHereWit certSigmaS1Tbl st_0 0 [F,F] h4 = true := rfl
private def t5 : ShortTree := PF
private theorem t5_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,F,F] t5 = true := rfl
private def h7 : HereWit := (HS (SW 4 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h7_ok : checkHereWit certSigmaS1Tbl st_0 0 [F,F,T] h7 = true := rfl
private def h9 : HereWit := (HS (SW 5 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h9_ok : checkHereWit certSigmaS1Tbl st_0 0 [F,F,T,F] h9 = true := rfl
private def h11 : HereWit := (HS (SW 6 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h11_ok : checkHereWit certSigmaS1Tbl st_0 0 [F,F,T,F,F] h11 = true := rfl
private def t12 : ShortTree := PF
private theorem t12_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,F,T,F,F,F] t12 = true := rfl
private def h14 : HereWit := (HS (SW 7 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h14_ok : checkHereWit certSigmaS1Tbl st_0 0 [F,F,T,F,F,T] h14 = true := rfl
private def t15 : ShortTree := (SN (some (HS (SW 8 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (HS (SW 9 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (HS (SW 10 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 11 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 12 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SL (HS (SW 13 1 2 3 0 [0,3,4,5,1,7,6,8,2])))) PF) PF)))
private theorem t15_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,F,T,F,F,T,F] t15 = true := rfl
private def t16 : ShortTree := (SN (some (HS (SW 14 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 15 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 16 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (HS (SW 17 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 18 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SL (HS (SW 19 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF) PF)) PF) PF)
private theorem t16_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,F,T,F,F,T,T] t16 = true := rfl
private def t13 : ShortTree := SN (some h14) t15 t16
private theorem t13_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,F,T,F,F,T] t13 = true := checkShortTree_node_of h14_ok t15_ok t16_ok
private def t10 : ShortTree := SN (some h11) t12 t13
private theorem t10_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,F,T,F,F] t10 = true := checkShortTree_node_of h11_ok t12_ok t13_ok
private def h18 : HereWit := (HS (SW 20 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h18_ok : checkHereWit certSigmaS1Tbl st_0 0 [F,F,T,F,T] h18 = true := rfl
private def t19 : ShortTree := PF
private theorem t19_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,F,T,F,T,F] t19 = true := rfl
private def h21 : HereWit := (HS (SW 21 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h21_ok : checkHereWit certSigmaS1Tbl st_0 0 [F,F,T,F,T,T] h21 = true := rfl
private def h23 : HereWit := (HS (SW 22 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h23_ok : checkHereWit certSigmaS1Tbl st_0 0 [F,F,T,F,T,T,F] h23 = true := rfl
private def t24 : ShortTree := (SN (some (HS (SW 23 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (HS (SW 24 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 25 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (HS (SW 26 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SL (HS (SW 27 1 2 3 0 [0,3,4,5,1,7,6,8,2]))))) (SN (some (HS (SW 28 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 29 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SL (HS (SW 30 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF) PF)))
private theorem t24_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,F,T,F,T,T,F,F] t24 = true := rfl
private def t25 : ShortTree := PF
private theorem t25_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,F,T,F,T,T,F,T] t25 = true := rfl
private def t22 : ShortTree := SN (some h23) t24 t25
private theorem t22_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,F,T,F,T,T,F] t22 = true := checkShortTree_node_of h23_ok t24_ok t25_ok
private def t26 : ShortTree := PF
private theorem t26_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,F,T,F,T,T,T] t26 = true := rfl
private def t20 : ShortTree := SN (some h21) t22 t26
private theorem t20_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,F,T,F,T,T] t20 = true := checkShortTree_node_of h21_ok t22_ok t26_ok
private def t17 : ShortTree := SN (some h18) t19 t20
private theorem t17_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,F,T,F,T] t17 = true := checkShortTree_node_of h18_ok t19_ok t20_ok
private def t8 : ShortTree := SN (some h9) t10 t17
private theorem t8_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,F,T,F] t8 = true := checkShortTree_node_of h9_ok t10_ok t17_ok
private def h28 : HereWit := (HS (SW 31 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h28_ok : checkHereWit certSigmaS1Tbl st_0 0 [F,F,T,T] h28 = true := rfl
private def h30 : HereWit := (HS (SW 32 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h30_ok : checkHereWit certSigmaS1Tbl st_0 0 [F,F,T,T,F] h30 = true := rfl
private def h32 : HereWit := (HS (SW 33 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h32_ok : checkHereWit certSigmaS1Tbl st_0 0 [F,F,T,T,F,F] h32 = true := rfl
private def t33 : ShortTree := PF
private theorem t33_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,F,T,T,F,F,F] t33 = true := rfl
private def t34 : ShortTree := (SN (some (HS (SW 34 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 35 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 36 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (HS (SW 37 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 38 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SL (HS (SW 39 1 2 3 0 [0,3,4,5,1,7,6,8,2])))) (SN (some (HS (SW 40 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SL (HS (SW 41 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF))) PF) PF)
private theorem t34_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,F,T,T,F,F,T] t34 = true := rfl
private def t31 : ShortTree := SN (some h32) t33 t34
private theorem t31_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,F,T,T,F,F] t31 = true := checkShortTree_node_of h32_ok t33_ok t34_ok
private def t35 : ShortTree := PF
private theorem t35_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,F,T,T,F,T] t35 = true := rfl
private def t29 : ShortTree := SN (some h30) t31 t35
private theorem t29_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,F,T,T,F] t29 = true := checkShortTree_node_of h30_ok t31_ok t35_ok
private def t36 : ShortTree := PF
private theorem t36_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,F,T,T,T] t36 = true := rfl
private def t27 : ShortTree := SN (some h28) t29 t36
private theorem t27_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,F,T,T] t27 = true := checkShortTree_node_of h28_ok t29_ok t36_ok
private def t6 : ShortTree := SN (some h7) t8 t27
private theorem t6_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,F,T] t6 = true := checkShortTree_node_of h7_ok t8_ok t27_ok
private def t3 : ShortTree := SN (some h4) t5 t6
private theorem t3_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,F] t3 = true := checkShortTree_node_of h4_ok t5_ok t6_ok
private def h38 : HereWit := (HS (SW 42 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h38_ok : checkHereWit certSigmaS1Tbl st_0 0 [F,T] h38 = true := rfl
private def h40 : HereWit := (HS (SW 43 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h40_ok : checkHereWit certSigmaS1Tbl st_0 0 [F,T,F] h40 = true := rfl
private def h42 : HereWit := (HS (SW 44 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h42_ok : checkHereWit certSigmaS1Tbl st_0 0 [F,T,F,F] h42 = true := rfl
private def t43 : ShortTree := PF
private theorem t43_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,T,F,F,F] t43 = true := rfl
private def h45 : HereWit := (HS (SW 45 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h45_ok : checkHereWit certSigmaS1Tbl st_0 0 [F,T,F,F,T] h45 = true := rfl
private def t46 : ShortTree := (SN (some (HS (SW 46 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (HS (SW 47 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (HS (SW 48 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 49 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 50 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (HS (SW 51 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SL (HS (SW 52 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SL (HS (SW 53 1 2 3 0 [0,3,4,5,1,7,6,8,2]))))) PF) PF)))
private theorem t46_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,T,F,F,T,F] t46 = true := rfl
private def t47 : ShortTree := (SN (some (HS (SW 54 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 55 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 56 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (HS (SW 57 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 58 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 59 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SL (HS (SW 60 1 2 3 0 [0,3,4,5,1,7,6,8,2])))) PF) PF)) PF) PF)
private theorem t47_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,T,F,F,T,T] t47 = true := rfl
private def t44 : ShortTree := SN (some h45) t46 t47
private theorem t44_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,T,F,F,T] t44 = true := checkShortTree_node_of h45_ok t46_ok t47_ok
private def t41 : ShortTree := SN (some h42) t43 t44
private theorem t41_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,T,F,F] t41 = true := checkShortTree_node_of h42_ok t43_ok t44_ok
private def h49 : HereWit := (HS (SW 61 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h49_ok : checkHereWit certSigmaS1Tbl st_0 0 [F,T,F,T] h49 = true := rfl
private def t50 : ShortTree := PF
private theorem t50_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,T,F,T,F] t50 = true := rfl
private def h52 : HereWit := (HS (SW 62 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h52_ok : checkHereWit certSigmaS1Tbl st_0 0 [F,T,F,T,T] h52 = true := rfl
private def h54 : HereWit := (HS (SW 63 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h54_ok : checkHereWit certSigmaS1Tbl st_0 0 [F,T,F,T,T,F] h54 = true := rfl
private def h56 : HereWit := (HS (SW 64 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h56_ok : checkHereWit certSigmaS1Tbl st_0 0 [F,T,F,T,T,F,F] h56 = true := rfl
private def t57 : ShortTree := PF
private theorem t57_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,T,F,T,T,F,F,F] t57 = true := rfl
private def h59 : HereWit := (HS (SW 65 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h59_ok : checkHereWit certSigmaS1Tbl st_0 0 [F,T,F,T,T,F,F,T] h59 = true := rfl
private def t60 : ShortTree := (SN (some (HS (SW 66 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (HS (SW 67 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (HS (SW 68 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SL (HS (SW 69 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF)))
private theorem t60_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,T,F,T,T,F,F,T,F] t60 = true := rfl
private def t61 : ShortTree := (SN (some (HS (SW 70 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 71 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 72 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SL (HS (SW 73 1 2 3 0 [0,3,4,5,1,7,6,8,2])))) PF) PF)
private theorem t61_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,T,F,T,T,F,F,T,T] t61 = true := rfl
private def t58 : ShortTree := SN (some h59) t60 t61
private theorem t58_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,T,F,T,T,F,F,T] t58 = true := checkShortTree_node_of h59_ok t60_ok t61_ok
private def t55 : ShortTree := SN (some h56) t57 t58
private theorem t55_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,T,F,T,T,F,F] t55 = true := checkShortTree_node_of h56_ok t57_ok t58_ok
private def t62 : ShortTree := PF
private theorem t62_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,T,F,T,T,F,T] t62 = true := rfl
private def t53 : ShortTree := SN (some h54) t55 t62
private theorem t53_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,T,F,T,T,F] t53 = true := checkShortTree_node_of h54_ok t55_ok t62_ok
private def t63 : ShortTree := PF
private theorem t63_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,T,F,T,T,T] t63 = true := rfl
private def t51 : ShortTree := SN (some h52) t53 t63
private theorem t51_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,T,F,T,T] t51 = true := checkShortTree_node_of h52_ok t53_ok t63_ok
private def t48 : ShortTree := SN (some h49) t50 t51
private theorem t48_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,T,F,T] t48 = true := checkShortTree_node_of h49_ok t50_ok t51_ok
private def t39 : ShortTree := SN (some h40) t41 t48
private theorem t39_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,T,F] t39 = true := checkShortTree_node_of h40_ok t41_ok t48_ok
private def h65 : HereWit := (HS (SW 74 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h65_ok : checkHereWit certSigmaS1Tbl st_0 0 [F,T,T] h65 = true := rfl
private def h67 : HereWit := (HS (SW 75 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h67_ok : checkHereWit certSigmaS1Tbl st_0 0 [F,T,T,F] h67 = true := rfl
private def h69 : HereWit := (HS (SW 76 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h69_ok : checkHereWit certSigmaS1Tbl st_0 0 [F,T,T,F,F] h69 = true := rfl
private def t70 : ShortTree := PF
private theorem t70_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,T,T,F,F,F] t70 = true := rfl
private def h72 : HereWit := (HS (SW 77 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h72_ok : checkHereWit certSigmaS1Tbl st_0 0 [F,T,T,F,F,T] h72 = true := rfl
private def h74 : HereWit := (HS (SW 78 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h74_ok : checkHereWit certSigmaS1Tbl st_0 0 [F,T,T,F,F,T,F] h74 = true := rfl
private def t75 : ShortTree := (SN (some (HS (SW 79 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (HS (SW 80 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 81 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (HS (SW 82 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SL (HS (SW 83 1 2 3 0 [0,3,4,5,1,7,6,8,2]))))) (SN (some (HS (SW 84 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 85 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SL (HS (SW 86 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF) PF)))
private theorem t75_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,T,T,F,F,T,F,F] t75 = true := rfl
private def t76 : ShortTree := (SN (some (HS (SW 87 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (HS (SW 88 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 89 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 90 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SL (HS (SW 91 1 2 3 0 [0,3,4,5,1,7,6,8,2])))) PF) PF))
private theorem t76_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,T,T,F,F,T,F,T] t76 = true := rfl
private def t73 : ShortTree := SN (some h74) t75 t76
private theorem t73_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,T,T,F,F,T,F] t73 = true := checkShortTree_node_of h74_ok t75_ok t76_ok
private def t77 : ShortTree := (SN (some (HS (SW 92 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 93 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 94 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (HS (SW 95 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 96 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SL (HS (SW 97 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF) PF)) PF) PF)
private theorem t77_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,T,T,F,F,T,T] t77 = true := rfl
private def t71 : ShortTree := SN (some h72) t73 t77
private theorem t71_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,T,T,F,F,T] t71 = true := checkShortTree_node_of h72_ok t73_ok t77_ok
private def t68 : ShortTree := SN (some h69) t70 t71
private theorem t68_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,T,T,F,F] t68 = true := checkShortTree_node_of h69_ok t70_ok t71_ok
private def t78 : ShortTree := PF
private theorem t78_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,T,T,F,T] t78 = true := rfl
private def t66 : ShortTree := SN (some h67) t68 t78
private theorem t66_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,T,T,F] t66 = true := checkShortTree_node_of h67_ok t68_ok t78_ok
private def t79 : ShortTree := PF
private theorem t79_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,T,T,T] t79 = true := rfl
private def t64 : ShortTree := SN (some h65) t66 t79
private theorem t64_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,T,T] t64 = true := checkShortTree_node_of h65_ok t66_ok t79_ok
private def t37 : ShortTree := SN (some h38) t39 t64
private theorem t37_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F,T] t37 = true := checkShortTree_node_of h38_ok t39_ok t64_ok
private def t1 : ShortTree := SN (some h2) t3 t37
private theorem t1_ok : checkShortTree certSigmaS1Tbl st_0 0 T [F] t1 = true := checkShortTree_node_of h2_ok t3_ok t37_ok
private def h81 : HereWit := (HS (SW 98 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h81_ok : checkHereWit certSigmaS1Tbl st_0 0 [T] h81 = true := rfl
private def h83 : HereWit := (HS (SW 99 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h83_ok : checkHereWit certSigmaS1Tbl st_0 0 [T,F] h83 = true := rfl
private def h85 : HereWit := (HS (SW 100 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h85_ok : checkHereWit certSigmaS1Tbl st_0 0 [T,F,F] h85 = true := rfl
private def t86 : ShortTree := PF
private theorem t86_ok : checkShortTree certSigmaS1Tbl st_0 0 T [T,F,F,F] t86 = true := rfl
private def h88 : HereWit := (HS (SW 101 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h88_ok : checkHereWit certSigmaS1Tbl st_0 0 [T,F,F,T] h88 = true := rfl
private def h90 : HereWit := (HS (SW 102 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h90_ok : checkHereWit certSigmaS1Tbl st_0 0 [T,F,F,T,F] h90 = true := rfl
private def h92 : HereWit := (HS (SW 103 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h92_ok : checkHereWit certSigmaS1Tbl st_0 0 [T,F,F,T,F,F] h92 = true := rfl
private def t93 : ShortTree := PF
private theorem t93_ok : checkShortTree certSigmaS1Tbl st_0 0 T [T,F,F,T,F,F,F] t93 = true := rfl
private def h95 : HereWit := (HS (SW 104 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h95_ok : checkHereWit certSigmaS1Tbl st_0 0 [T,F,F,T,F,F,T] h95 = true := rfl
private def t96 : ShortTree := (SN (some (HS (SW 105 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (HS (SW 106 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (HS (SW 107 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 108 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SL (HS (SW 109 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF) PF)))
private theorem t96_ok : checkShortTree certSigmaS1Tbl st_0 0 T [T,F,F,T,F,F,T,F] t96 = true := rfl
private def t97 : ShortTree := (SN (some (HS (SW 110 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 111 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 112 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (HS (SW 113 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SL (HS (SW 114 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF)) PF) PF)
private theorem t97_ok : checkShortTree certSigmaS1Tbl st_0 0 T [T,F,F,T,F,F,T,T] t97 = true := rfl
private def t94 : ShortTree := SN (some h95) t96 t97
private theorem t94_ok : checkShortTree certSigmaS1Tbl st_0 0 T [T,F,F,T,F,F,T] t94 = true := checkShortTree_node_of h95_ok t96_ok t97_ok
private def t91 : ShortTree := SN (some h92) t93 t94
private theorem t91_ok : checkShortTree certSigmaS1Tbl st_0 0 T [T,F,F,T,F,F] t91 = true := checkShortTree_node_of h92_ok t93_ok t94_ok
private def h99 : HereWit := (HS (SW 115 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h99_ok : checkHereWit certSigmaS1Tbl st_0 0 [T,F,F,T,F,T] h99 = true := rfl
private def t100 : ShortTree := PF
private theorem t100_ok : checkShortTree certSigmaS1Tbl st_0 0 T [T,F,F,T,F,T,F] t100 = true := rfl
private def t101 : ShortTree := (SN (some (HS (SW 116 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 117 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 118 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (HS (SW 119 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 120 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SL (HS (SW 121 1 2 3 0 [0,3,4,5,1,7,6,8,2])))) (SN (some (HS (SW 122 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SL (HS (SW 123 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF))) PF) PF)
private theorem t101_ok : checkShortTree certSigmaS1Tbl st_0 0 T [T,F,F,T,F,T,T] t101 = true := rfl
private def t98 : ShortTree := SN (some h99) t100 t101
private theorem t98_ok : checkShortTree certSigmaS1Tbl st_0 0 T [T,F,F,T,F,T] t98 = true := checkShortTree_node_of h99_ok t100_ok t101_ok
private def t89 : ShortTree := SN (some h90) t91 t98
private theorem t89_ok : checkShortTree certSigmaS1Tbl st_0 0 T [T,F,F,T,F] t89 = true := checkShortTree_node_of h90_ok t91_ok t98_ok
private def h103 : HereWit := (HS (SW 124 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h103_ok : checkHereWit certSigmaS1Tbl st_0 0 [T,F,F,T,T] h103 = true := rfl
private def t104 : ShortTree := (SN (some (HS (SW 125 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 126 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (HS (SW 127 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 128 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 129 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (HS (SW 130 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SL (HS (SW 131 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SL (HS (SW 132 1 2 3 0 [0,3,4,5,1,7,6,8,2]))))) PF) PF)) PF)
private theorem t104_ok : checkShortTree certSigmaS1Tbl st_0 0 T [T,F,F,T,T,F] t104 = true := rfl
private def t105 : ShortTree := PF
private theorem t105_ok : checkShortTree certSigmaS1Tbl st_0 0 T [T,F,F,T,T,T] t105 = true := rfl
private def t102 : ShortTree := SN (some h103) t104 t105
private theorem t102_ok : checkShortTree certSigmaS1Tbl st_0 0 T [T,F,F,T,T] t102 = true := checkShortTree_node_of h103_ok t104_ok t105_ok
private def t87 : ShortTree := SN (some h88) t89 t102
private theorem t87_ok : checkShortTree certSigmaS1Tbl st_0 0 T [T,F,F,T] t87 = true := checkShortTree_node_of h88_ok t89_ok t102_ok
private def t84 : ShortTree := SN (some h85) t86 t87
private theorem t84_ok : checkShortTree certSigmaS1Tbl st_0 0 T [T,F,F] t84 = true := checkShortTree_node_of h85_ok t86_ok t87_ok
private def h107 : HereWit := (HS (SW 133 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h107_ok : checkHereWit certSigmaS1Tbl st_0 0 [T,F,T] h107 = true := rfl
private def t108 : ShortTree := PF
private theorem t108_ok : checkShortTree certSigmaS1Tbl st_0 0 T [T,F,T,F] t108 = true := rfl
private def h110 : HereWit := (HS (SW 134 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h110_ok : checkHereWit certSigmaS1Tbl st_0 0 [T,F,T,T] h110 = true := rfl
private def h112 : HereWit := (HS (SW 135 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h112_ok : checkHereWit certSigmaS1Tbl st_0 0 [T,F,T,T,F] h112 = true := rfl
private def h114 : HereWit := (HS (SW 136 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h114_ok : checkHereWit certSigmaS1Tbl st_0 0 [T,F,T,T,F,F] h114 = true := rfl
private def t115 : ShortTree := PF
private theorem t115_ok : checkShortTree certSigmaS1Tbl st_0 0 T [T,F,T,T,F,F,F] t115 = true := rfl
private def h117 : HereWit := (HS (SW 137 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h117_ok : checkHereWit certSigmaS1Tbl st_0 0 [T,F,T,T,F,F,T] h117 = true := rfl
private def t118 : ShortTree := (SN (some (HS (SW 138 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (HS (SW 139 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (HS (SW 140 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 141 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SL (HS (SW 142 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF) PF)))
private theorem t118_ok : checkShortTree certSigmaS1Tbl st_0 0 T [T,F,T,T,F,F,T,F] t118 = true := rfl
private def t119 : ShortTree := (SN (some (HS (SW 143 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 144 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 145 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (HS (SW 146 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SL (HS (SW 147 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF)) PF) PF)
private theorem t119_ok : checkShortTree certSigmaS1Tbl st_0 0 T [T,F,T,T,F,F,T,T] t119 = true := rfl
private def t116 : ShortTree := SN (some h117) t118 t119
private theorem t116_ok : checkShortTree certSigmaS1Tbl st_0 0 T [T,F,T,T,F,F,T] t116 = true := checkShortTree_node_of h117_ok t118_ok t119_ok
private def t113 : ShortTree := SN (some h114) t115 t116
private theorem t113_ok : checkShortTree certSigmaS1Tbl st_0 0 T [T,F,T,T,F,F] t113 = true := checkShortTree_node_of h114_ok t115_ok t116_ok
private def t120 : ShortTree := PF
private theorem t120_ok : checkShortTree certSigmaS1Tbl st_0 0 T [T,F,T,T,F,T] t120 = true := rfl
private def t111 : ShortTree := SN (some h112) t113 t120
private theorem t111_ok : checkShortTree certSigmaS1Tbl st_0 0 T [T,F,T,T,F] t111 = true := checkShortTree_node_of h112_ok t113_ok t120_ok
private def t121 : ShortTree := PF
private theorem t121_ok : checkShortTree certSigmaS1Tbl st_0 0 T [T,F,T,T,T] t121 = true := rfl
private def t109 : ShortTree := SN (some h110) t111 t121
private theorem t109_ok : checkShortTree certSigmaS1Tbl st_0 0 T [T,F,T,T] t109 = true := checkShortTree_node_of h110_ok t111_ok t121_ok
private def t106 : ShortTree := SN (some h107) t108 t109
private theorem t106_ok : checkShortTree certSigmaS1Tbl st_0 0 T [T,F,T] t106 = true := checkShortTree_node_of h107_ok t108_ok t109_ok
private def t82 : ShortTree := SN (some h83) t84 t106
private theorem t82_ok : checkShortTree certSigmaS1Tbl st_0 0 T [T,F] t82 = true := checkShortTree_node_of h83_ok t84_ok t106_ok
private def h123 : HereWit := (HS (SW 148 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h123_ok : checkHereWit certSigmaS1Tbl st_0 0 [T,T] h123 = true := rfl
private def h125 : HereWit := (HS (SW 149 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h125_ok : checkHereWit certSigmaS1Tbl st_0 0 [T,T,F] h125 = true := rfl
private def h127 : HereWit := (HS (SW 150 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h127_ok : checkHereWit certSigmaS1Tbl st_0 0 [T,T,F,F] h127 = true := rfl
private def t128 : ShortTree := PF
private theorem t128_ok : checkShortTree certSigmaS1Tbl st_0 0 T [T,T,F,F,F] t128 = true := rfl
private def h130 : HereWit := (HS (SW 151 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h130_ok : checkHereWit certSigmaS1Tbl st_0 0 [T,T,F,F,T] h130 = true := rfl
private def h132 : HereWit := (HS (SW 152 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h132_ok : checkHereWit certSigmaS1Tbl st_0 0 [T,T,F,F,T,F] h132 = true := rfl
private def h134 : HereWit := (HS (SW 153 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h134_ok : checkHereWit certSigmaS1Tbl st_0 0 [T,T,F,F,T,F,F] h134 = true := rfl
private def t135 : ShortTree := PF
private theorem t135_ok : checkShortTree certSigmaS1Tbl st_0 0 T [T,T,F,F,T,F,F,F] t135 = true := rfl
private def h137 : HereWit := (HS (SW 154 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h137_ok : checkHereWit certSigmaS1Tbl st_0 0 [T,T,F,F,T,F,F,T] h137 = true := rfl
private def t138 : ShortTree := (SN (some (HS (SW 155 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (HS (SW 156 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (HS (SW 157 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SL (HS (SW 158 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF)))
private theorem t138_ok : checkShortTree certSigmaS1Tbl st_0 0 T [T,T,F,F,T,F,F,T,F] t138 = true := rfl
private def t139 : ShortTree := (SN (some (HS (SW 159 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 160 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 161 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SL (HS (SW 162 1 2 3 0 [0,3,4,5,1,7,6,8,2])))) PF) PF)
private theorem t139_ok : checkShortTree certSigmaS1Tbl st_0 0 T [T,T,F,F,T,F,F,T,T] t139 = true := rfl
private def t136 : ShortTree := SN (some h137) t138 t139
private theorem t136_ok : checkShortTree certSigmaS1Tbl st_0 0 T [T,T,F,F,T,F,F,T] t136 = true := checkShortTree_node_of h137_ok t138_ok t139_ok
private def t133 : ShortTree := SN (some h134) t135 t136
private theorem t133_ok : checkShortTree certSigmaS1Tbl st_0 0 T [T,T,F,F,T,F,F] t133 = true := checkShortTree_node_of h134_ok t135_ok t136_ok
private def t140 : ShortTree := (SN (some (HS (SW 163 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (HS (SW 164 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 165 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 166 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (HS (SW 167 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SL (HS (SW 168 1 2 3 0 [0,3,4,5,1,7,6,8,2]))))) PF) PF))
private theorem t140_ok : checkShortTree certSigmaS1Tbl st_0 0 T [T,T,F,F,T,F,T] t140 = true := rfl
private def t131 : ShortTree := SN (some h132) t133 t140
private theorem t131_ok : checkShortTree certSigmaS1Tbl st_0 0 T [T,T,F,F,T,F] t131 = true := checkShortTree_node_of h132_ok t133_ok t140_ok
private def t141 : ShortTree := (SN (some (HS (SW 169 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 170 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 171 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (HS (SW 172 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 173 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 174 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SL (HS (SW 175 1 2 3 0 [0,3,4,5,1,7,6,8,2])))) PF) PF)) PF) PF)
private theorem t141_ok : checkShortTree certSigmaS1Tbl st_0 0 T [T,T,F,F,T,T] t141 = true := rfl
private def t129 : ShortTree := SN (some h130) t131 t141
private theorem t129_ok : checkShortTree certSigmaS1Tbl st_0 0 T [T,T,F,F,T] t129 = true := checkShortTree_node_of h130_ok t131_ok t141_ok
private def t126 : ShortTree := SN (some h127) t128 t129
private theorem t126_ok : checkShortTree certSigmaS1Tbl st_0 0 T [T,T,F,F] t126 = true := checkShortTree_node_of h127_ok t128_ok t129_ok
private def t142 : ShortTree := PF
private theorem t142_ok : checkShortTree certSigmaS1Tbl st_0 0 T [T,T,F,T] t142 = true := rfl
private def t124 : ShortTree := SN (some h125) t126 t142
private theorem t124_ok : checkShortTree certSigmaS1Tbl st_0 0 T [T,T,F] t124 = true := checkShortTree_node_of h125_ok t126_ok t142_ok
private def t143 : ShortTree := PF
private theorem t143_ok : checkShortTree certSigmaS1Tbl st_0 0 T [T,T,T] t143 = true := rfl
private def t122 : ShortTree := SN (some h123) t124 t143
private theorem t122_ok : checkShortTree certSigmaS1Tbl st_0 0 T [T,T] t122 = true := checkShortTree_node_of h123_ok t124_ok t143_ok
private def t80 : ShortTree := SN (some h81) t82 t122
private theorem t80_ok : checkShortTree certSigmaS1Tbl st_0 0 T [T] t80 = true := checkShortTree_node_of h81_ok t82_ok t122_ok
private def t0 : ShortTree := SN none t1 t80
private theorem t0_ok : checkShortTree certSigmaS1Tbl st_0 0 T [] t0 = true := checkShortTree_node_of rfl t1_ok t80_ok
private theorem st_0_ok : ∃ st mv, certSigmaS1Tbl.get 0 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_0) (mv := MF 0 T (LS (SW 1 0 1 2 3 [0,1,2,3,4,5,6,7,8])) t0) rfl (checkSigmaMove_freeze_of rfl rfl t0_ok)

private def st_1 : SState := (SS [(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [0,3,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [1,3,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,3,2] [[],[]] [] [])] 1)
private def h146 : HereWit := (HS (SW 2 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h146_ok : checkHereWit certSigmaS1Tbl st_1 1 [F] h146 = true := rfl
private def h148 : HereWit := (HS (SW 3 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h148_ok : checkHereWit certSigmaS1Tbl st_1 1 [F,F] h148 = true := rfl
private def t149 : ShortTree := PF
private theorem t149_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,F,F] t149 = true := rfl
private def h151 : HereWit := (HS (SW 4 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h151_ok : checkHereWit certSigmaS1Tbl st_1 1 [F,F,T] h151 = true := rfl
private def h153 : HereWit := (HS (SW 5 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h153_ok : checkHereWit certSigmaS1Tbl st_1 1 [F,F,T,F] h153 = true := rfl
private def h155 : HereWit := (HS (SW 6 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h155_ok : checkHereWit certSigmaS1Tbl st_1 1 [F,F,T,F,F] h155 = true := rfl
private def t156 : ShortTree := PF
private theorem t156_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,F,T,F,F,F] t156 = true := rfl
private def h158 : HereWit := (HS (SW 7 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h158_ok : checkHereWit certSigmaS1Tbl st_1 1 [F,F,T,F,F,T] h158 = true := rfl
private def t159 : ShortTree := (SN (some (HS (SW 8 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (HS (SW 9 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (HS (SW 10 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 11 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 12 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SL (HS (SW 13 0 2 3 0 [3,0,1,2,4,6,7,8,5])))) PF) PF)))
private theorem t159_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,F,T,F,F,T,F] t159 = true := rfl
private def t160 : ShortTree := (SN (some (HS (SW 14 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 15 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 16 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (HS (SW 17 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 18 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SL (HS (SW 19 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF) PF)) PF) PF)
private theorem t160_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,F,T,F,F,T,T] t160 = true := rfl
private def t157 : ShortTree := SN (some h158) t159 t160
private theorem t157_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,F,T,F,F,T] t157 = true := checkShortTree_node_of h158_ok t159_ok t160_ok
private def t154 : ShortTree := SN (some h155) t156 t157
private theorem t154_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,F,T,F,F] t154 = true := checkShortTree_node_of h155_ok t156_ok t157_ok
private def h162 : HereWit := (HS (SW 20 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h162_ok : checkHereWit certSigmaS1Tbl st_1 1 [F,F,T,F,T] h162 = true := rfl
private def t163 : ShortTree := PF
private theorem t163_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,F,T,F,T,F] t163 = true := rfl
private def h165 : HereWit := (HS (SW 21 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h165_ok : checkHereWit certSigmaS1Tbl st_1 1 [F,F,T,F,T,T] h165 = true := rfl
private def h167 : HereWit := (HS (SW 22 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h167_ok : checkHereWit certSigmaS1Tbl st_1 1 [F,F,T,F,T,T,F] h167 = true := rfl
private def t168 : ShortTree := (SN (some (HS (SW 23 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (HS (SW 24 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 25 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (HS (SW 26 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SL (HS (SW 27 0 2 3 0 [3,0,1,2,4,6,7,8,5]))))) (SN (some (HS (SW 28 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 29 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SL (HS (SW 30 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF) PF)))
private theorem t168_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,F,T,F,T,T,F,F] t168 = true := rfl
private def t169 : ShortTree := PF
private theorem t169_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,F,T,F,T,T,F,T] t169 = true := rfl
private def t166 : ShortTree := SN (some h167) t168 t169
private theorem t166_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,F,T,F,T,T,F] t166 = true := checkShortTree_node_of h167_ok t168_ok t169_ok
private def t170 : ShortTree := PF
private theorem t170_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,F,T,F,T,T,T] t170 = true := rfl
private def t164 : ShortTree := SN (some h165) t166 t170
private theorem t164_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,F,T,F,T,T] t164 = true := checkShortTree_node_of h165_ok t166_ok t170_ok
private def t161 : ShortTree := SN (some h162) t163 t164
private theorem t161_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,F,T,F,T] t161 = true := checkShortTree_node_of h162_ok t163_ok t164_ok
private def t152 : ShortTree := SN (some h153) t154 t161
private theorem t152_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,F,T,F] t152 = true := checkShortTree_node_of h153_ok t154_ok t161_ok
private def h172 : HereWit := (HS (SW 31 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h172_ok : checkHereWit certSigmaS1Tbl st_1 1 [F,F,T,T] h172 = true := rfl
private def h174 : HereWit := (HS (SW 32 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h174_ok : checkHereWit certSigmaS1Tbl st_1 1 [F,F,T,T,F] h174 = true := rfl
private def h176 : HereWit := (HS (SW 33 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h176_ok : checkHereWit certSigmaS1Tbl st_1 1 [F,F,T,T,F,F] h176 = true := rfl
private def t177 : ShortTree := PF
private theorem t177_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,F,T,T,F,F,F] t177 = true := rfl
private def t178 : ShortTree := (SN (some (HS (SW 34 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 35 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 36 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (HS (SW 37 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 38 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SL (HS (SW 39 0 2 3 0 [3,0,1,2,4,6,7,8,5])))) (SN (some (HS (SW 40 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SL (HS (SW 41 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF))) PF) PF)
private theorem t178_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,F,T,T,F,F,T] t178 = true := rfl
private def t175 : ShortTree := SN (some h176) t177 t178
private theorem t175_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,F,T,T,F,F] t175 = true := checkShortTree_node_of h176_ok t177_ok t178_ok
private def t179 : ShortTree := PF
private theorem t179_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,F,T,T,F,T] t179 = true := rfl
private def t173 : ShortTree := SN (some h174) t175 t179
private theorem t173_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,F,T,T,F] t173 = true := checkShortTree_node_of h174_ok t175_ok t179_ok
private def t180 : ShortTree := PF
private theorem t180_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,F,T,T,T] t180 = true := rfl
private def t171 : ShortTree := SN (some h172) t173 t180
private theorem t171_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,F,T,T] t171 = true := checkShortTree_node_of h172_ok t173_ok t180_ok
private def t150 : ShortTree := SN (some h151) t152 t171
private theorem t150_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,F,T] t150 = true := checkShortTree_node_of h151_ok t152_ok t171_ok
private def t147 : ShortTree := SN (some h148) t149 t150
private theorem t147_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,F] t147 = true := checkShortTree_node_of h148_ok t149_ok t150_ok
private def h182 : HereWit := (HS (SW 42 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h182_ok : checkHereWit certSigmaS1Tbl st_1 1 [F,T] h182 = true := rfl
private def h184 : HereWit := (HS (SW 43 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h184_ok : checkHereWit certSigmaS1Tbl st_1 1 [F,T,F] h184 = true := rfl
private def h186 : HereWit := (HS (SW 44 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h186_ok : checkHereWit certSigmaS1Tbl st_1 1 [F,T,F,F] h186 = true := rfl
private def t187 : ShortTree := PF
private theorem t187_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,T,F,F,F] t187 = true := rfl
private def h189 : HereWit := (HS (SW 45 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h189_ok : checkHereWit certSigmaS1Tbl st_1 1 [F,T,F,F,T] h189 = true := rfl
private def t190 : ShortTree := (SN (some (HS (SW 46 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (HS (SW 47 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (HS (SW 48 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 49 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 50 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (HS (SW 51 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SL (HS (SW 52 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SL (HS (SW 53 0 2 3 0 [3,0,1,2,4,6,7,8,5]))))) PF) PF)))
private theorem t190_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,T,F,F,T,F] t190 = true := rfl
private def t191 : ShortTree := (SN (some (HS (SW 54 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 55 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 56 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (HS (SW 57 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 58 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 59 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SL (HS (SW 60 0 2 3 0 [3,0,1,2,4,6,7,8,5])))) PF) PF)) PF) PF)
private theorem t191_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,T,F,F,T,T] t191 = true := rfl
private def t188 : ShortTree := SN (some h189) t190 t191
private theorem t188_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,T,F,F,T] t188 = true := checkShortTree_node_of h189_ok t190_ok t191_ok
private def t185 : ShortTree := SN (some h186) t187 t188
private theorem t185_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,T,F,F] t185 = true := checkShortTree_node_of h186_ok t187_ok t188_ok
private def h193 : HereWit := (HS (SW 61 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h193_ok : checkHereWit certSigmaS1Tbl st_1 1 [F,T,F,T] h193 = true := rfl
private def t194 : ShortTree := PF
private theorem t194_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,T,F,T,F] t194 = true := rfl
private def h196 : HereWit := (HS (SW 62 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h196_ok : checkHereWit certSigmaS1Tbl st_1 1 [F,T,F,T,T] h196 = true := rfl
private def h198 : HereWit := (HS (SW 63 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h198_ok : checkHereWit certSigmaS1Tbl st_1 1 [F,T,F,T,T,F] h198 = true := rfl
private def h200 : HereWit := (HS (SW 64 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h200_ok : checkHereWit certSigmaS1Tbl st_1 1 [F,T,F,T,T,F,F] h200 = true := rfl
private def t201 : ShortTree := PF
private theorem t201_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,T,F,T,T,F,F,F] t201 = true := rfl
private def h203 : HereWit := (HS (SW 65 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h203_ok : checkHereWit certSigmaS1Tbl st_1 1 [F,T,F,T,T,F,F,T] h203 = true := rfl
private def t204 : ShortTree := (SN (some (HS (SW 66 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (HS (SW 67 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (HS (SW 68 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SL (HS (SW 69 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF)))
private theorem t204_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,T,F,T,T,F,F,T,F] t204 = true := rfl
private def t205 : ShortTree := (SN (some (HS (SW 70 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 71 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 72 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SL (HS (SW 73 0 2 3 0 [3,0,1,2,4,6,7,8,5])))) PF) PF)
private theorem t205_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,T,F,T,T,F,F,T,T] t205 = true := rfl
private def t202 : ShortTree := SN (some h203) t204 t205
private theorem t202_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,T,F,T,T,F,F,T] t202 = true := checkShortTree_node_of h203_ok t204_ok t205_ok
private def t199 : ShortTree := SN (some h200) t201 t202
private theorem t199_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,T,F,T,T,F,F] t199 = true := checkShortTree_node_of h200_ok t201_ok t202_ok
private def t206 : ShortTree := PF
private theorem t206_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,T,F,T,T,F,T] t206 = true := rfl
private def t197 : ShortTree := SN (some h198) t199 t206
private theorem t197_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,T,F,T,T,F] t197 = true := checkShortTree_node_of h198_ok t199_ok t206_ok
private def t207 : ShortTree := PF
private theorem t207_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,T,F,T,T,T] t207 = true := rfl
private def t195 : ShortTree := SN (some h196) t197 t207
private theorem t195_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,T,F,T,T] t195 = true := checkShortTree_node_of h196_ok t197_ok t207_ok
private def t192 : ShortTree := SN (some h193) t194 t195
private theorem t192_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,T,F,T] t192 = true := checkShortTree_node_of h193_ok t194_ok t195_ok
private def t183 : ShortTree := SN (some h184) t185 t192
private theorem t183_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,T,F] t183 = true := checkShortTree_node_of h184_ok t185_ok t192_ok
private def h209 : HereWit := (HS (SW 74 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h209_ok : checkHereWit certSigmaS1Tbl st_1 1 [F,T,T] h209 = true := rfl
private def h211 : HereWit := (HS (SW 75 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h211_ok : checkHereWit certSigmaS1Tbl st_1 1 [F,T,T,F] h211 = true := rfl
private def h213 : HereWit := (HS (SW 76 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h213_ok : checkHereWit certSigmaS1Tbl st_1 1 [F,T,T,F,F] h213 = true := rfl
private def t214 : ShortTree := PF
private theorem t214_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,T,T,F,F,F] t214 = true := rfl
private def h216 : HereWit := (HS (SW 77 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h216_ok : checkHereWit certSigmaS1Tbl st_1 1 [F,T,T,F,F,T] h216 = true := rfl
private def h218 : HereWit := (HS (SW 78 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h218_ok : checkHereWit certSigmaS1Tbl st_1 1 [F,T,T,F,F,T,F] h218 = true := rfl
private def t219 : ShortTree := (SN (some (HS (SW 79 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (HS (SW 80 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 81 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (HS (SW 82 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SL (HS (SW 83 0 2 3 0 [3,0,1,2,4,6,7,8,5]))))) (SN (some (HS (SW 84 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 85 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SL (HS (SW 86 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF) PF)))
private theorem t219_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,T,T,F,F,T,F,F] t219 = true := rfl
private def t220 : ShortTree := (SN (some (HS (SW 87 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (HS (SW 88 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 89 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 90 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SL (HS (SW 91 0 2 3 0 [3,0,1,2,4,6,7,8,5])))) PF) PF))
private theorem t220_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,T,T,F,F,T,F,T] t220 = true := rfl
private def t217 : ShortTree := SN (some h218) t219 t220
private theorem t217_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,T,T,F,F,T,F] t217 = true := checkShortTree_node_of h218_ok t219_ok t220_ok
private def t221 : ShortTree := (SN (some (HS (SW 92 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 93 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 94 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (HS (SW 95 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 96 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SL (HS (SW 97 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF) PF)) PF) PF)
private theorem t221_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,T,T,F,F,T,T] t221 = true := rfl
private def t215 : ShortTree := SN (some h216) t217 t221
private theorem t215_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,T,T,F,F,T] t215 = true := checkShortTree_node_of h216_ok t217_ok t221_ok
private def t212 : ShortTree := SN (some h213) t214 t215
private theorem t212_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,T,T,F,F] t212 = true := checkShortTree_node_of h213_ok t214_ok t215_ok
private def t222 : ShortTree := PF
private theorem t222_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,T,T,F,T] t222 = true := rfl
private def t210 : ShortTree := SN (some h211) t212 t222
private theorem t210_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,T,T,F] t210 = true := checkShortTree_node_of h211_ok t212_ok t222_ok
private def t223 : ShortTree := PF
private theorem t223_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,T,T,T] t223 = true := rfl
private def t208 : ShortTree := SN (some h209) t210 t223
private theorem t208_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,T,T] t208 = true := checkShortTree_node_of h209_ok t210_ok t223_ok
private def t181 : ShortTree := SN (some h182) t183 t208
private theorem t181_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F,T] t181 = true := checkShortTree_node_of h182_ok t183_ok t208_ok
private def t145 : ShortTree := SN (some h146) t147 t181
private theorem t145_ok : checkShortTree certSigmaS1Tbl st_1 1 T [F] t145 = true := checkShortTree_node_of h146_ok t147_ok t181_ok
private def h225 : HereWit := (HS (SW 98 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h225_ok : checkHereWit certSigmaS1Tbl st_1 1 [T] h225 = true := rfl
private def h227 : HereWit := (HS (SW 99 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h227_ok : checkHereWit certSigmaS1Tbl st_1 1 [T,F] h227 = true := rfl
private def h229 : HereWit := (HS (SW 100 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h229_ok : checkHereWit certSigmaS1Tbl st_1 1 [T,F,F] h229 = true := rfl
private def t230 : ShortTree := PF
private theorem t230_ok : checkShortTree certSigmaS1Tbl st_1 1 T [T,F,F,F] t230 = true := rfl
private def h232 : HereWit := (HS (SW 101 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h232_ok : checkHereWit certSigmaS1Tbl st_1 1 [T,F,F,T] h232 = true := rfl
private def h234 : HereWit := (HS (SW 102 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h234_ok : checkHereWit certSigmaS1Tbl st_1 1 [T,F,F,T,F] h234 = true := rfl
private def h236 : HereWit := (HS (SW 103 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h236_ok : checkHereWit certSigmaS1Tbl st_1 1 [T,F,F,T,F,F] h236 = true := rfl
private def t237 : ShortTree := PF
private theorem t237_ok : checkShortTree certSigmaS1Tbl st_1 1 T [T,F,F,T,F,F,F] t237 = true := rfl
private def h239 : HereWit := (HS (SW 104 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h239_ok : checkHereWit certSigmaS1Tbl st_1 1 [T,F,F,T,F,F,T] h239 = true := rfl
private def t240 : ShortTree := (SN (some (HS (SW 105 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (HS (SW 106 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (HS (SW 107 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 108 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SL (HS (SW 109 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF) PF)))
private theorem t240_ok : checkShortTree certSigmaS1Tbl st_1 1 T [T,F,F,T,F,F,T,F] t240 = true := rfl
private def t241 : ShortTree := (SN (some (HS (SW 110 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 111 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 112 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (HS (SW 113 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SL (HS (SW 114 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF)) PF) PF)
private theorem t241_ok : checkShortTree certSigmaS1Tbl st_1 1 T [T,F,F,T,F,F,T,T] t241 = true := rfl
private def t238 : ShortTree := SN (some h239) t240 t241
private theorem t238_ok : checkShortTree certSigmaS1Tbl st_1 1 T [T,F,F,T,F,F,T] t238 = true := checkShortTree_node_of h239_ok t240_ok t241_ok
private def t235 : ShortTree := SN (some h236) t237 t238
private theorem t235_ok : checkShortTree certSigmaS1Tbl st_1 1 T [T,F,F,T,F,F] t235 = true := checkShortTree_node_of h236_ok t237_ok t238_ok
private def h243 : HereWit := (HS (SW 115 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h243_ok : checkHereWit certSigmaS1Tbl st_1 1 [T,F,F,T,F,T] h243 = true := rfl
private def t244 : ShortTree := PF
private theorem t244_ok : checkShortTree certSigmaS1Tbl st_1 1 T [T,F,F,T,F,T,F] t244 = true := rfl
private def t245 : ShortTree := (SN (some (HS (SW 116 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 117 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 118 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (HS (SW 119 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 120 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SL (HS (SW 121 0 2 3 0 [3,0,1,2,4,6,7,8,5])))) (SN (some (HS (SW 122 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SL (HS (SW 123 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF))) PF) PF)
private theorem t245_ok : checkShortTree certSigmaS1Tbl st_1 1 T [T,F,F,T,F,T,T] t245 = true := rfl
private def t242 : ShortTree := SN (some h243) t244 t245
private theorem t242_ok : checkShortTree certSigmaS1Tbl st_1 1 T [T,F,F,T,F,T] t242 = true := checkShortTree_node_of h243_ok t244_ok t245_ok
private def t233 : ShortTree := SN (some h234) t235 t242
private theorem t233_ok : checkShortTree certSigmaS1Tbl st_1 1 T [T,F,F,T,F] t233 = true := checkShortTree_node_of h234_ok t235_ok t242_ok
private def h247 : HereWit := (HS (SW 124 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h247_ok : checkHereWit certSigmaS1Tbl st_1 1 [T,F,F,T,T] h247 = true := rfl
private def t248 : ShortTree := (SN (some (HS (SW 125 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 126 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (HS (SW 127 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 128 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 129 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (HS (SW 130 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SL (HS (SW 131 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SL (HS (SW 132 0 2 3 0 [3,0,1,2,4,6,7,8,5]))))) PF) PF)) PF)
private theorem t248_ok : checkShortTree certSigmaS1Tbl st_1 1 T [T,F,F,T,T,F] t248 = true := rfl
private def t249 : ShortTree := PF
private theorem t249_ok : checkShortTree certSigmaS1Tbl st_1 1 T [T,F,F,T,T,T] t249 = true := rfl
private def t246 : ShortTree := SN (some h247) t248 t249
private theorem t246_ok : checkShortTree certSigmaS1Tbl st_1 1 T [T,F,F,T,T] t246 = true := checkShortTree_node_of h247_ok t248_ok t249_ok
private def t231 : ShortTree := SN (some h232) t233 t246
private theorem t231_ok : checkShortTree certSigmaS1Tbl st_1 1 T [T,F,F,T] t231 = true := checkShortTree_node_of h232_ok t233_ok t246_ok
private def t228 : ShortTree := SN (some h229) t230 t231
private theorem t228_ok : checkShortTree certSigmaS1Tbl st_1 1 T [T,F,F] t228 = true := checkShortTree_node_of h229_ok t230_ok t231_ok
private def h251 : HereWit := (HS (SW 133 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h251_ok : checkHereWit certSigmaS1Tbl st_1 1 [T,F,T] h251 = true := rfl
private def t252 : ShortTree := PF
private theorem t252_ok : checkShortTree certSigmaS1Tbl st_1 1 T [T,F,T,F] t252 = true := rfl
private def h254 : HereWit := (HS (SW 134 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h254_ok : checkHereWit certSigmaS1Tbl st_1 1 [T,F,T,T] h254 = true := rfl
private def h256 : HereWit := (HS (SW 135 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h256_ok : checkHereWit certSigmaS1Tbl st_1 1 [T,F,T,T,F] h256 = true := rfl
private def h258 : HereWit := (HS (SW 136 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h258_ok : checkHereWit certSigmaS1Tbl st_1 1 [T,F,T,T,F,F] h258 = true := rfl
private def t259 : ShortTree := PF
private theorem t259_ok : checkShortTree certSigmaS1Tbl st_1 1 T [T,F,T,T,F,F,F] t259 = true := rfl
private def h261 : HereWit := (HS (SW 137 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h261_ok : checkHereWit certSigmaS1Tbl st_1 1 [T,F,T,T,F,F,T] h261 = true := rfl
private def t262 : ShortTree := (SN (some (HS (SW 138 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (HS (SW 139 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (HS (SW 140 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 141 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SL (HS (SW 142 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF) PF)))
private theorem t262_ok : checkShortTree certSigmaS1Tbl st_1 1 T [T,F,T,T,F,F,T,F] t262 = true := rfl
private def t263 : ShortTree := (SN (some (HS (SW 143 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 144 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 145 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (HS (SW 146 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SL (HS (SW 147 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF)) PF) PF)
private theorem t263_ok : checkShortTree certSigmaS1Tbl st_1 1 T [T,F,T,T,F,F,T,T] t263 = true := rfl
private def t260 : ShortTree := SN (some h261) t262 t263
private theorem t260_ok : checkShortTree certSigmaS1Tbl st_1 1 T [T,F,T,T,F,F,T] t260 = true := checkShortTree_node_of h261_ok t262_ok t263_ok
private def t257 : ShortTree := SN (some h258) t259 t260
private theorem t257_ok : checkShortTree certSigmaS1Tbl st_1 1 T [T,F,T,T,F,F] t257 = true := checkShortTree_node_of h258_ok t259_ok t260_ok
private def t264 : ShortTree := PF
private theorem t264_ok : checkShortTree certSigmaS1Tbl st_1 1 T [T,F,T,T,F,T] t264 = true := rfl
private def t255 : ShortTree := SN (some h256) t257 t264
private theorem t255_ok : checkShortTree certSigmaS1Tbl st_1 1 T [T,F,T,T,F] t255 = true := checkShortTree_node_of h256_ok t257_ok t264_ok
private def t265 : ShortTree := PF
private theorem t265_ok : checkShortTree certSigmaS1Tbl st_1 1 T [T,F,T,T,T] t265 = true := rfl
private def t253 : ShortTree := SN (some h254) t255 t265
private theorem t253_ok : checkShortTree certSigmaS1Tbl st_1 1 T [T,F,T,T] t253 = true := checkShortTree_node_of h254_ok t255_ok t265_ok
private def t250 : ShortTree := SN (some h251) t252 t253
private theorem t250_ok : checkShortTree certSigmaS1Tbl st_1 1 T [T,F,T] t250 = true := checkShortTree_node_of h251_ok t252_ok t253_ok
private def t226 : ShortTree := SN (some h227) t228 t250
private theorem t226_ok : checkShortTree certSigmaS1Tbl st_1 1 T [T,F] t226 = true := checkShortTree_node_of h227_ok t228_ok t250_ok
private def h267 : HereWit := (HS (SW 148 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h267_ok : checkHereWit certSigmaS1Tbl st_1 1 [T,T] h267 = true := rfl
private def h269 : HereWit := (HS (SW 149 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h269_ok : checkHereWit certSigmaS1Tbl st_1 1 [T,T,F] h269 = true := rfl
private def h271 : HereWit := (HS (SW 150 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h271_ok : checkHereWit certSigmaS1Tbl st_1 1 [T,T,F,F] h271 = true := rfl
private def t272 : ShortTree := PF
private theorem t272_ok : checkShortTree certSigmaS1Tbl st_1 1 T [T,T,F,F,F] t272 = true := rfl
private def h274 : HereWit := (HS (SW 151 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h274_ok : checkHereWit certSigmaS1Tbl st_1 1 [T,T,F,F,T] h274 = true := rfl
private def h276 : HereWit := (HS (SW 152 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h276_ok : checkHereWit certSigmaS1Tbl st_1 1 [T,T,F,F,T,F] h276 = true := rfl
private def h278 : HereWit := (HS (SW 153 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h278_ok : checkHereWit certSigmaS1Tbl st_1 1 [T,T,F,F,T,F,F] h278 = true := rfl
private def t279 : ShortTree := PF
private theorem t279_ok : checkShortTree certSigmaS1Tbl st_1 1 T [T,T,F,F,T,F,F,F] t279 = true := rfl
private def h281 : HereWit := (HS (SW 154 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h281_ok : checkHereWit certSigmaS1Tbl st_1 1 [T,T,F,F,T,F,F,T] h281 = true := rfl
private def t282 : ShortTree := (SN (some (HS (SW 155 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (HS (SW 156 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (HS (SW 157 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SL (HS (SW 158 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF)))
private theorem t282_ok : checkShortTree certSigmaS1Tbl st_1 1 T [T,T,F,F,T,F,F,T,F] t282 = true := rfl
private def t283 : ShortTree := (SN (some (HS (SW 159 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 160 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 161 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SL (HS (SW 162 0 2 3 0 [3,0,1,2,4,6,7,8,5])))) PF) PF)
private theorem t283_ok : checkShortTree certSigmaS1Tbl st_1 1 T [T,T,F,F,T,F,F,T,T] t283 = true := rfl
private def t280 : ShortTree := SN (some h281) t282 t283
private theorem t280_ok : checkShortTree certSigmaS1Tbl st_1 1 T [T,T,F,F,T,F,F,T] t280 = true := checkShortTree_node_of h281_ok t282_ok t283_ok
private def t277 : ShortTree := SN (some h278) t279 t280
private theorem t277_ok : checkShortTree certSigmaS1Tbl st_1 1 T [T,T,F,F,T,F,F] t277 = true := checkShortTree_node_of h278_ok t279_ok t280_ok
private def t284 : ShortTree := (SN (some (HS (SW 163 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (HS (SW 164 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 165 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 166 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (HS (SW 167 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SL (HS (SW 168 0 2 3 0 [3,0,1,2,4,6,7,8,5]))))) PF) PF))
private theorem t284_ok : checkShortTree certSigmaS1Tbl st_1 1 T [T,T,F,F,T,F,T] t284 = true := rfl
private def t275 : ShortTree := SN (some h276) t277 t284
private theorem t275_ok : checkShortTree certSigmaS1Tbl st_1 1 T [T,T,F,F,T,F] t275 = true := checkShortTree_node_of h276_ok t277_ok t284_ok
private def t285 : ShortTree := (SN (some (HS (SW 169 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 170 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 171 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (HS (SW 172 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 173 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 174 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SL (HS (SW 175 0 2 3 0 [3,0,1,2,4,6,7,8,5])))) PF) PF)) PF) PF)
private theorem t285_ok : checkShortTree certSigmaS1Tbl st_1 1 T [T,T,F,F,T,T] t285 = true := rfl
private def t273 : ShortTree := SN (some h274) t275 t285
private theorem t273_ok : checkShortTree certSigmaS1Tbl st_1 1 T [T,T,F,F,T] t273 = true := checkShortTree_node_of h274_ok t275_ok t285_ok
private def t270 : ShortTree := SN (some h271) t272 t273
private theorem t270_ok : checkShortTree certSigmaS1Tbl st_1 1 T [T,T,F,F] t270 = true := checkShortTree_node_of h271_ok t272_ok t273_ok
private def t286 : ShortTree := PF
private theorem t286_ok : checkShortTree certSigmaS1Tbl st_1 1 T [T,T,F,T] t286 = true := rfl
private def t268 : ShortTree := SN (some h269) t270 t286
private theorem t268_ok : checkShortTree certSigmaS1Tbl st_1 1 T [T,T,F] t268 = true := checkShortTree_node_of h269_ok t270_ok t286_ok
private def t287 : ShortTree := PF
private theorem t287_ok : checkShortTree certSigmaS1Tbl st_1 1 T [T,T,T] t287 = true := rfl
private def t266 : ShortTree := SN (some h267) t268 t287
private theorem t266_ok : checkShortTree certSigmaS1Tbl st_1 1 T [T,T] t266 = true := checkShortTree_node_of h267_ok t268_ok t287_ok
private def t224 : ShortTree := SN (some h225) t226 t266
private theorem t224_ok : checkShortTree certSigmaS1Tbl st_1 1 T [T] t224 = true := checkShortTree_node_of h225_ok t226_ok t266_ok
private def t144 : ShortTree := SN none t145 t224
private theorem t144_ok : checkShortTree certSigmaS1Tbl st_1 1 T [] t144 = true := checkShortTree_node_of rfl t145_ok t224_ok
private theorem st_1_ok : ∃ st mv, certSigmaS1Tbl.get 1 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1) (mv := MF 1 T (LS (SW 176 0 1 2 3 [0,1,2,3,4,5,6,7,8])) t144) rfl (checkSigmaMove_freeze_of rfl rfl t144_ok)

private def st_2 : SState := (SS [(SF [0] [] [F] [F]),(SF [0,0] [[F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F] [F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F] [F])] 0)
private def h290 : HereWit := (DF 0)
private theorem h290_ok : checkHereWit certSigmaS1Tbl st_2 0 [F] h290 = true := rfl
private def t291 : ShortTree := (PR 0 0)
private theorem t291_ok : checkShortTree certSigmaS1Tbl st_2 0 F [F,F] t291 = true := rfl
private def h293 : HereWit := (HS (SW 178 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h293_ok : checkHereWit certSigmaS1Tbl st_2 0 [T,F] h293 = true := rfl
private def t294 : ShortTree := (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (HS (SW 179 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SL (DF 0))) PF) (SN (some (DF 1)) (SN (some (DF 0)) PF (SL (HS (SW 180 1 2 0 0 [2,0,4,3,5,6,1])))) PF))) (PR 0 0)) PF))) PF)
private theorem t294_ok : checkShortTree certSigmaS1Tbl st_2 0 F [F,T,F] t294 = true := rfl
private def h296 : HereWit := (HS (SW 181 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h296_ok : checkHereWit certSigmaS1Tbl st_2 0 [T,T,F] h296 = true := rfl
private def h298 : HereWit := (DF 1)
private theorem h298_ok : checkHereWit certSigmaS1Tbl st_2 0 [F,T,T,F] h298 = true := rfl
private def t299 : ShortTree := (SN (some (DF 0)) PF (SN (some (HS (SW 182 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SL (DF 0)) PF) PF))) PF) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SL (HS (SW 183 1 2 0 0 [2,0,4,3,5,6,1])))) PF) PF)) PF)))
private theorem t299_ok : checkShortTree certSigmaS1Tbl st_2 0 F [F,F,T,T,F] t299 = true := rfl
private def t300 : ShortTree := (SN (some (HS (SW 184 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 1)))) PF) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SL (DF 1)) PF)) PF))) PF) PF)
private theorem t300_ok : checkShortTree certSigmaS1Tbl st_2 0 F [T,F,T,T,F] t300 = true := rfl
private def t297 : ShortTree := SN (some h298) t299 t300
private theorem t297_ok : checkShortTree certSigmaS1Tbl st_2 0 F [F,T,T,F] t297 = true := checkShortTree_node_of h298_ok t299_ok t300_ok
private def t301 : ShortTree := PF
private theorem t301_ok : checkShortTree certSigmaS1Tbl st_2 0 F [T,T,T,F] t301 = true := rfl
private def t295 : ShortTree := SN (some h296) t297 t301
private theorem t295_ok : checkShortTree certSigmaS1Tbl st_2 0 F [T,T,F] t295 = true := checkShortTree_node_of h296_ok t297_ok t301_ok
private def t292 : ShortTree := SN (some h293) t294 t295
private theorem t292_ok : checkShortTree certSigmaS1Tbl st_2 0 F [T,F] t292 = true := checkShortTree_node_of h293_ok t294_ok t295_ok
private def t289 : ShortTree := SN (some h290) t291 t292
private theorem t289_ok : checkShortTree certSigmaS1Tbl st_2 0 F [F] t289 = true := checkShortTree_node_of h290_ok t291_ok t292_ok
private def h303 : HereWit := (HS (SW 185 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h303_ok : checkHereWit certSigmaS1Tbl st_2 0 [T] h303 = true := rfl
private def h305 : HereWit := (HS (SW 186 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h305_ok : checkHereWit certSigmaS1Tbl st_2 0 [F,T] h305 = true := rfl
private def h307 : HereWit := (DF 0)
private theorem h307_ok : checkHereWit certSigmaS1Tbl st_2 0 [F,F,T] h307 = true := rfl
private def t308 : ShortTree := PF
private theorem t308_ok : checkShortTree certSigmaS1Tbl st_2 0 F [F,F,F,T] t308 = true := rfl
private def h310 : HereWit := (DF 1)
private theorem h310_ok : checkHereWit certSigmaS1Tbl st_2 0 [T,F,F,T] h310 = true := rfl
private def t311 : ShortTree := (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SL (DF 1)) (SL (HS (SW 187 1 2 0 0 [2,0,4,3,5,6,1]))))) PF) PF))) PF)
private theorem t311_ok : checkShortTree certSigmaS1Tbl st_2 0 F [F,T,F,F,T] t311 = true := rfl
private def h313 : HereWit := (HS (SW 188 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h313_ok : checkHereWit certSigmaS1Tbl st_2 0 [T,T,F,F,T] h313 = true := rfl
private def h315 : HereWit := (HS (SW 189 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h315_ok : checkHereWit certSigmaS1Tbl st_2 0 [F,T,T,F,F,T] h315 = true := rfl
private def t316 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 1)))) PF) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SL (HS (SW 190 1 2 0 0 [2,0,4,3,5,6,1]))) PF)) PF)))
private theorem t316_ok : checkShortTree certSigmaS1Tbl st_2 0 F [F,F,T,T,F,F,T] t316 = true := rfl
private def t317 : ShortTree := (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SL (DF 0)) PF) (PR 0 0))) PF) PF)
private theorem t317_ok : checkShortTree certSigmaS1Tbl st_2 0 F [T,F,T,T,F,F,T] t317 = true := rfl
private def t314 : ShortTree := SN (some h315) t316 t317
private theorem t314_ok : checkShortTree certSigmaS1Tbl st_2 0 F [F,T,T,F,F,T] t314 = true := checkShortTree_node_of h315_ok t316_ok t317_ok
private def t318 : ShortTree := PF
private theorem t318_ok : checkShortTree certSigmaS1Tbl st_2 0 F [T,T,T,F,F,T] t318 = true := rfl
private def t312 : ShortTree := SN (some h313) t314 t318
private theorem t312_ok : checkShortTree certSigmaS1Tbl st_2 0 F [T,T,F,F,T] t312 = true := checkShortTree_node_of h313_ok t314_ok t318_ok
private def t309 : ShortTree := SN (some h310) t311 t312
private theorem t309_ok : checkShortTree certSigmaS1Tbl st_2 0 F [T,F,F,T] t309 = true := checkShortTree_node_of h310_ok t311_ok t312_ok
private def t306 : ShortTree := SN (some h307) t308 t309
private theorem t306_ok : checkShortTree certSigmaS1Tbl st_2 0 F [F,F,T] t306 = true := checkShortTree_node_of h307_ok t308_ok t309_ok
private def t319 : ShortTree := (PR 0 0)
private theorem t319_ok : checkShortTree certSigmaS1Tbl st_2 0 F [T,F,T] t319 = true := rfl
private def t304 : ShortTree := SN (some h305) t306 t319
private theorem t304_ok : checkShortTree certSigmaS1Tbl st_2 0 F [F,T] t304 = true := checkShortTree_node_of h305_ok t306_ok t319_ok
private def h321 : HereWit := (DF 1)
private theorem h321_ok : checkHereWit certSigmaS1Tbl st_2 0 [T,T] h321 = true := rfl
private def h323 : HereWit := (HS (SW 191 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h323_ok : checkHereWit certSigmaS1Tbl st_2 0 [F,T,T] h323 = true := rfl
private def h325 : HereWit := (DF 0)
private theorem h325_ok : checkHereWit certSigmaS1Tbl st_2 0 [F,F,T,T] h325 = true := rfl
private def t326 : ShortTree := PF
private theorem t326_ok : checkShortTree certSigmaS1Tbl st_2 0 F [F,F,F,T,T] t326 = true := rfl
private def t327 : ShortTree := (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SL (DF 1)) (SL (DF 1)))) PF) PF)) PF))
private theorem t327_ok : checkShortTree certSigmaS1Tbl st_2 0 F [T,F,F,T,T] t327 = true := rfl
private def t324 : ShortTree := SN (some h325) t326 t327
private theorem t324_ok : checkShortTree certSigmaS1Tbl st_2 0 F [F,F,T,T] t324 = true := checkShortTree_node_of h325_ok t326_ok t327_ok
private def t328 : ShortTree := (SN (some (DF 1)) (SN (some (HS (SW 192 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 1)) (SL (DF 1)) PF))) PF) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SL (DF 0)) PF) PF)) PF))) PF) PF)
private theorem t328_ok : checkShortTree certSigmaS1Tbl st_2 0 F [T,F,T,T] t328 = true := rfl
private def t322 : ShortTree := SN (some h323) t324 t328
private theorem t322_ok : checkShortTree certSigmaS1Tbl st_2 0 F [F,T,T] t322 = true := checkShortTree_node_of h323_ok t324_ok t328_ok
private def t329 : ShortTree := PF
private theorem t329_ok : checkShortTree certSigmaS1Tbl st_2 0 F [T,T,T] t329 = true := rfl
private def t320 : ShortTree := SN (some h321) t322 t329
private theorem t320_ok : checkShortTree certSigmaS1Tbl st_2 0 F [T,T] t320 = true := checkShortTree_node_of h321_ok t322_ok t329_ok
private def t302 : ShortTree := SN (some h303) t304 t320
private theorem t302_ok : checkShortTree certSigmaS1Tbl st_2 0 F [T] t302 = true := checkShortTree_node_of h303_ok t304_ok t320_ok
private def t288 : ShortTree := SN none t289 t302
private theorem t288_ok : checkShortTree certSigmaS1Tbl st_2 0 F [] t288 = true := checkShortTree_node_of rfl t289_ok t302_ok
private theorem st_2_ok : ∃ st mv, certSigmaS1Tbl.get 2 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_2) (mv := MF 0 F (LS (SW 177 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t288) rfl (checkSigmaMove_freeze_of rfl rfl t288_ok)

private def st_3 : SState := (SS [(SF [0] [] [F,F] [F,F]),(SF [0,0] [[F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F] [F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F] [F,F])] 0)
private def t331 : ShortTree := (PR 0 0)
private theorem t331_ok : checkShortTree certSigmaS1Tbl st_3 0 F [F] t331 = true := rfl
private def h333 : HereWit := (HS (SW 194 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h333_ok : checkHereWit certSigmaS1Tbl st_3 0 [T] h333 = true := rfl
private def h335 : HereWit := (DF 0)
private theorem h335_ok : checkHereWit certSigmaS1Tbl st_3 0 [F,T] h335 = true := rfl
private def t336 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (HS (SW 195 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 1)))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 196 1 2 0 0 [2,0,4,3,5,6,1]))) (SL (DF 0)) PF)) PF))) (PR 0 0)) PF)))
private theorem t336_ok : checkShortTree certSigmaS1Tbl st_3 0 F [F,F,T] t336 = true := rfl
private def t337 : ShortTree := (PR 0 0)
private theorem t337_ok : checkShortTree certSigmaS1Tbl st_3 0 F [T,F,T] t337 = true := rfl
private def t334 : ShortTree := SN (some h335) t336 t337
private theorem t334_ok : checkShortTree certSigmaS1Tbl st_3 0 F [F,T] t334 = true := checkShortTree_node_of h335_ok t336_ok t337_ok
private def h339 : HereWit := (HS (SW 197 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h339_ok : checkHereWit certSigmaS1Tbl st_3 0 [T,T] h339 = true := rfl
private def h341 : HereWit := (DF 0)
private theorem h341_ok : checkHereWit certSigmaS1Tbl st_3 0 [F,T,T] h341 = true := rfl
private def h343 : HereWit := (DF 0)
private theorem h343_ok : checkHereWit certSigmaS1Tbl st_3 0 [F,F,T,T] h343 = true := rfl
private def t344 : ShortTree := PF
private theorem t344_ok : checkShortTree certSigmaS1Tbl st_3 0 F [F,F,F,T,T] t344 = true := rfl
private def h346 : HereWit := (HS (SW 198 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h346_ok : checkHereWit certSigmaS1Tbl st_3 0 [T,F,F,T,T] h346 = true := rfl
private def t347 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF)
private theorem t347_ok : checkShortTree certSigmaS1Tbl st_3 0 F [F,T,F,F,T,T] t347 = true := rfl
private def t348 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 199 1 2 0 0 [2,0,4,3,5,6,1]))) (SL (DF 0)) (SL (DF 0)))) PF) PF)) PF)
private theorem t348_ok : checkShortTree certSigmaS1Tbl st_3 0 F [T,T,F,F,T,T] t348 = true := rfl
private def t345 : ShortTree := SN (some h346) t347 t348
private theorem t345_ok : checkShortTree certSigmaS1Tbl st_3 0 F [T,F,F,T,T] t345 = true := checkShortTree_node_of h346_ok t347_ok t348_ok
private def t342 : ShortTree := SN (some h343) t344 t345
private theorem t342_ok : checkShortTree certSigmaS1Tbl st_3 0 F [F,F,T,T] t342 = true := checkShortTree_node_of h343_ok t344_ok t345_ok
private def t349 : ShortTree := (SN (some (HS (SW 200 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 1)) (SL (DF 0)) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF))) PF) PF)
private theorem t349_ok : checkShortTree certSigmaS1Tbl st_3 0 F [T,F,T,T] t349 = true := rfl
private def t340 : ShortTree := SN (some h341) t342 t349
private theorem t340_ok : checkShortTree certSigmaS1Tbl st_3 0 F [F,T,T] t340 = true := checkShortTree_node_of h341_ok t342_ok t349_ok
private def t350 : ShortTree := PF
private theorem t350_ok : checkShortTree certSigmaS1Tbl st_3 0 F [T,T,T] t350 = true := rfl
private def t338 : ShortTree := SN (some h339) t340 t350
private theorem t338_ok : checkShortTree certSigmaS1Tbl st_3 0 F [T,T] t338 = true := checkShortTree_node_of h339_ok t340_ok t350_ok
private def t332 : ShortTree := SN (some h333) t334 t338
private theorem t332_ok : checkShortTree certSigmaS1Tbl st_3 0 F [T] t332 = true := checkShortTree_node_of h333_ok t334_ok t338_ok
private def t330 : ShortTree := SN none t331 t332
private theorem t330_ok : checkShortTree certSigmaS1Tbl st_3 0 F [] t330 = true := checkShortTree_node_of rfl t331_ok t332_ok
private theorem st_3_ok : ∃ st mv, certSigmaS1Tbl.get 3 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_3) (mv := MF 0 F (LS (SW 193 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t330) rfl (checkSigmaMove_freeze_of rfl rfl t330_ok)

private def st_4 : SState := (SS [(SF [0] [] [F,F,T] [F,F,T]),(SF [0,0] [[F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T] [F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T] [F,F,T])] 0)
private def t352 : ShortTree := (PR 0 0)
private theorem t352_ok : checkShortTree certSigmaS1Tbl st_4 0 F [F] t352 = true := rfl
private def h354 : HereWit := (HS (SW 202 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h354_ok : checkHereWit certSigmaS1Tbl st_4 0 [T] h354 = true := rfl
private def h356 : HereWit := (DF 0)
private theorem h356_ok : checkHereWit certSigmaS1Tbl st_4 0 [F,T] h356 = true := rfl
private def t357 : ShortTree := (SN (some (DF 0)) PF (SN (some (HS (SW 203 1 2 0 0 [2,0,4,3,5,6,1]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SL (DF 0)))) PF) (SN (some (DF 0)) (SN (some (HS (SW 204 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF))) (PR 0 0)) PF)))
private theorem t357_ok : checkShortTree certSigmaS1Tbl st_4 0 F [F,F,T] t357 = true := rfl
private def t358 : ShortTree := (PR 0 0)
private theorem t358_ok : checkShortTree certSigmaS1Tbl st_4 0 F [T,F,T] t358 = true := rfl
private def t355 : ShortTree := SN (some h356) t357 t358
private theorem t355_ok : checkShortTree certSigmaS1Tbl st_4 0 F [F,T] t355 = true := checkShortTree_node_of h356_ok t357_ok t358_ok
private def h360 : HereWit := (DF 0)
private theorem h360_ok : checkHereWit certSigmaS1Tbl st_4 0 [T,T] h360 = true := rfl
private def h362 : HereWit := (HS (SW 205 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h362_ok : checkHereWit certSigmaS1Tbl st_4 0 [F,T,T] h362 = true := rfl
private def h364 : HereWit := (HS (SW 206 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h364_ok : checkHereWit certSigmaS1Tbl st_4 0 [F,F,T,T] h364 = true := rfl
private def t365 : ShortTree := PF
private theorem t365_ok : checkShortTree certSigmaS1Tbl st_4 0 F [F,F,F,T,T] t365 = true := rfl
private def h367 : HereWit := (DF 0)
private theorem h367_ok : checkHereWit certSigmaS1Tbl st_4 0 [T,F,F,T,T] h367 = true := rfl
private def t368 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF)
private theorem t368_ok : checkShortTree certSigmaS1Tbl st_4 0 F [F,T,F,F,T,T] t368 = true := rfl
private def t369 : ShortTree := (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 207 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF)) PF)
private theorem t369_ok : checkShortTree certSigmaS1Tbl st_4 0 F [T,T,F,F,T,T] t369 = true := rfl
private def t366 : ShortTree := SN (some h367) t368 t369
private theorem t366_ok : checkShortTree certSigmaS1Tbl st_4 0 F [T,F,F,T,T] t366 = true := checkShortTree_node_of h367_ok t368_ok t369_ok
private def t363 : ShortTree := SN (some h364) t365 t366
private theorem t363_ok : checkShortTree certSigmaS1Tbl st_4 0 F [F,F,T,T] t363 = true := checkShortTree_node_of h364_ok t365_ok t366_ok
private def t370 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SL (DF 0)) PF))) PF) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 1)) PF) PF)) PF))) PF) PF)
private theorem t370_ok : checkShortTree certSigmaS1Tbl st_4 0 F [T,F,T,T] t370 = true := rfl
private def t361 : ShortTree := SN (some h362) t363 t370
private theorem t361_ok : checkShortTree certSigmaS1Tbl st_4 0 F [F,T,T] t361 = true := checkShortTree_node_of h362_ok t363_ok t370_ok
private def t371 : ShortTree := PF
private theorem t371_ok : checkShortTree certSigmaS1Tbl st_4 0 F [T,T,T] t371 = true := rfl
private def t359 : ShortTree := SN (some h360) t361 t371
private theorem t359_ok : checkShortTree certSigmaS1Tbl st_4 0 F [T,T] t359 = true := checkShortTree_node_of h360_ok t361_ok t371_ok
private def t353 : ShortTree := SN (some h354) t355 t359
private theorem t353_ok : checkShortTree certSigmaS1Tbl st_4 0 F [T] t353 = true := checkShortTree_node_of h354_ok t355_ok t359_ok
private def t351 : ShortTree := SN none t352 t353
private theorem t351_ok : checkShortTree certSigmaS1Tbl st_4 0 F [] t351 = true := checkShortTree_node_of rfl t352_ok t353_ok
private theorem st_4_ok : ∃ st mv, certSigmaS1Tbl.get 4 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_4) (mv := MF 0 F (LS (SW 201 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t351) rfl (checkSigmaMove_freeze_of rfl rfl t351_ok)

private def st_5 : SState := (SS [(SF [0] [] [F,F,T,F] [F,F,T,F]),(SF [0,0] [[F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F] [F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F] [F,F,T,F])] 0)
private def t373 : ShortTree := (PR 0 0)
private theorem t373_ok : checkShortTree certSigmaS1Tbl st_5 0 F [F] t373 = true := rfl
private def h375 : HereWit := (DF 0)
private theorem h375_ok : checkHereWit certSigmaS1Tbl st_5 0 [T] h375 = true := rfl
private def t376 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) PF) (SN (some (HS (SW 209 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF))) (PR 0 0)) PF))) (PR 0 0))
private theorem t376_ok : checkShortTree certSigmaS1Tbl st_5 0 F [F,T] t376 = true := rfl
private def h378 : HereWit := (HS (SW 210 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h378_ok : checkHereWit certSigmaS1Tbl st_5 0 [T,T] h378 = true := rfl
private def h380 : HereWit := (HS (SW 211 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h380_ok : checkHereWit certSigmaS1Tbl st_5 0 [F,T,T] h380 = true := rfl
private def h382 : HereWit := (DF 0)
private theorem h382_ok : checkHereWit certSigmaS1Tbl st_5 0 [F,F,T,T] h382 = true := rfl
private def t383 : ShortTree := PF
private theorem t383_ok : checkShortTree certSigmaS1Tbl st_5 0 F [F,F,F,T,T] t383 = true := rfl
private def h385 : HereWit := (DF 0)
private theorem h385_ok : checkHereWit certSigmaS1Tbl st_5 0 [T,F,F,T,T] h385 = true := rfl
private def t386 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF)
private theorem t386_ok : checkShortTree certSigmaS1Tbl st_5 0 F [F,T,F,F,T,T] t386 = true := rfl
private def t387 : ShortTree := (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 212 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 1)))) PF) PF)) PF)
private theorem t387_ok : checkShortTree certSigmaS1Tbl st_5 0 F [T,T,F,F,T,T] t387 = true := rfl
private def t384 : ShortTree := SN (some h385) t386 t387
private theorem t384_ok : checkShortTree certSigmaS1Tbl st_5 0 F [T,F,F,T,T] t384 = true := checkShortTree_node_of h385_ok t386_ok t387_ok
private def t381 : ShortTree := SN (some h382) t383 t384
private theorem t381_ok : checkShortTree certSigmaS1Tbl st_5 0 F [F,F,T,T] t381 = true := checkShortTree_node_of h382_ok t383_ok t384_ok
private def t388 : ShortTree := (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 1)) PF))) PF) (PR 0 0))) PF) PF)
private theorem t388_ok : checkShortTree certSigmaS1Tbl st_5 0 F [T,F,T,T] t388 = true := rfl
private def t379 : ShortTree := SN (some h380) t381 t388
private theorem t379_ok : checkShortTree certSigmaS1Tbl st_5 0 F [F,T,T] t379 = true := checkShortTree_node_of h380_ok t381_ok t388_ok
private def t389 : ShortTree := PF
private theorem t389_ok : checkShortTree certSigmaS1Tbl st_5 0 F [T,T,T] t389 = true := rfl
private def t377 : ShortTree := SN (some h378) t379 t389
private theorem t377_ok : checkShortTree certSigmaS1Tbl st_5 0 F [T,T] t377 = true := checkShortTree_node_of h378_ok t379_ok t389_ok
private def t374 : ShortTree := SN (some h375) t376 t377
private theorem t374_ok : checkShortTree certSigmaS1Tbl st_5 0 F [T] t374 = true := checkShortTree_node_of h375_ok t376_ok t377_ok
private def t372 : ShortTree := SN none t373 t374
private theorem t372_ok : checkShortTree certSigmaS1Tbl st_5 0 F [] t372 = true := checkShortTree_node_of rfl t373_ok t374_ok
private theorem st_5_ok : ∃ st mv, certSigmaS1Tbl.get 5 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_5) (mv := MF 0 F (LS (SW 208 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t372) rfl (checkSigmaMove_freeze_of rfl rfl t372_ok)

private def st_6 : SState := (SS [(SF [0] [] [F,F,T,F,F] [F,F,T,F,F]),(SF [0,0] [[F,F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,F] [F,F,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,F] [F,F,T,F,F])] 0)
private def t391 : ShortTree := (PR 0 0)
private theorem t391_ok : checkShortTree certSigmaS1Tbl st_6 0 F [F] t391 = true := rfl
private def h393 : HereWit := (DF 0)
private theorem h393_ok : checkHereWit certSigmaS1Tbl st_6 0 [T] h393 = true := rfl
private def t394 : ShortTree := (PR 0 0)
private theorem t394_ok : checkShortTree certSigmaS1Tbl st_6 0 F [F,T] t394 = true := rfl
private def h396 : HereWit := (HS (SW 214 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h396_ok : checkHereWit certSigmaS1Tbl st_6 0 [T,T] h396 = true := rfl
private def h398 : HereWit := (DF 0)
private theorem h398_ok : checkHereWit certSigmaS1Tbl st_6 0 [F,T,T] h398 = true := rfl
private def h400 : HereWit := (DF 0)
private theorem h400_ok : checkHereWit certSigmaS1Tbl st_6 0 [F,F,T,T] h400 = true := rfl
private def t401 : ShortTree := PF
private theorem t401_ok : checkShortTree certSigmaS1Tbl st_6 0 F [F,F,F,T,T] t401 = true := rfl
private def h403 : HereWit := (DF 0)
private theorem h403_ok : checkHereWit certSigmaS1Tbl st_6 0 [T,F,F,T,T] h403 = true := rfl
private def t404 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF)
private theorem t404_ok : checkShortTree certSigmaS1Tbl st_6 0 F [F,T,F,F,T,T] t404 = true := rfl
private def t405 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 215 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF)) PF)
private theorem t405_ok : checkShortTree certSigmaS1Tbl st_6 0 F [T,T,F,F,T,T] t405 = true := rfl
private def t402 : ShortTree := SN (some h403) t404 t405
private theorem t402_ok : checkShortTree certSigmaS1Tbl st_6 0 F [T,F,F,T,T] t402 = true := checkShortTree_node_of h403_ok t404_ok t405_ok
private def t399 : ShortTree := SN (some h400) t401 t402
private theorem t399_ok : checkShortTree certSigmaS1Tbl st_6 0 F [F,F,T,T] t399 = true := checkShortTree_node_of h400_ok t401_ok t402_ok
private def t406 : ShortTree := (PR 0 0)
private theorem t406_ok : checkShortTree certSigmaS1Tbl st_6 0 F [T,F,T,T] t406 = true := rfl
private def t397 : ShortTree := SN (some h398) t399 t406
private theorem t397_ok : checkShortTree certSigmaS1Tbl st_6 0 F [F,T,T] t397 = true := checkShortTree_node_of h398_ok t399_ok t406_ok
private def t407 : ShortTree := PF
private theorem t407_ok : checkShortTree certSigmaS1Tbl st_6 0 F [T,T,T] t407 = true := rfl
private def t395 : ShortTree := SN (some h396) t397 t407
private theorem t395_ok : checkShortTree certSigmaS1Tbl st_6 0 F [T,T] t395 = true := checkShortTree_node_of h396_ok t397_ok t407_ok
private def t392 : ShortTree := SN (some h393) t394 t395
private theorem t392_ok : checkShortTree certSigmaS1Tbl st_6 0 F [T] t392 = true := checkShortTree_node_of h393_ok t394_ok t395_ok
private def t390 : ShortTree := SN none t391 t392
private theorem t390_ok : checkShortTree certSigmaS1Tbl st_6 0 F [] t390 = true := checkShortTree_node_of rfl t391_ok t392_ok
private theorem st_6_ok : ∃ st mv, certSigmaS1Tbl.get 6 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_6) (mv := MF 0 F (LS (SW 213 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t390) rfl (checkSigmaMove_freeze_of rfl rfl t390_ok)

private def st_7 : SState := (SS [(SF [0] [] [F,F,T,F,F,T] [F,F,T,F,F,T]),(SF [0,0] [[F,F,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,F,T] [F,F,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,F,T] [F,F,T,F,F,T])] 0)
private def t409 : ShortTree := (PR 0 0)
private theorem t409_ok : checkShortTree certSigmaS1Tbl st_7 0 F [F] t409 = true := rfl
private def h411 : HereWit := (HS (SW 217 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h411_ok : checkHereWit certSigmaS1Tbl st_7 0 [T] h411 = true := rfl
private def t412 : ShortTree := (PR 0 0)
private theorem t412_ok : checkShortTree certSigmaS1Tbl st_7 0 F [F,T] t412 = true := rfl
private def h414 : HereWit := (DF 0)
private theorem h414_ok : checkHereWit certSigmaS1Tbl st_7 0 [T,T] h414 = true := rfl
private def h416 : HereWit := (DF 0)
private theorem h416_ok : checkHereWit certSigmaS1Tbl st_7 0 [F,T,T] h416 = true := rfl
private def h418 : HereWit := (DF 0)
private theorem h418_ok : checkHereWit certSigmaS1Tbl st_7 0 [F,F,T,T] h418 = true := rfl
private def t419 : ShortTree := PF
private theorem t419_ok : checkShortTree certSigmaS1Tbl st_7 0 F [F,F,F,T,T] t419 = true := rfl
private def h421 : HereWit := (DF 0)
private theorem h421_ok : checkHereWit certSigmaS1Tbl st_7 0 [T,F,F,T,T] h421 = true := rfl
private def t422 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF)
private theorem t422_ok : checkShortTree certSigmaS1Tbl st_7 0 F [F,T,F,F,T,T] t422 = true := rfl
private def t423 : ShortTree := (SN (some (DF 0)) (SN (some (HS (SW 218 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF)) PF)
private theorem t423_ok : checkShortTree certSigmaS1Tbl st_7 0 F [T,T,F,F,T,T] t423 = true := rfl
private def t420 : ShortTree := SN (some h421) t422 t423
private theorem t420_ok : checkShortTree certSigmaS1Tbl st_7 0 F [T,F,F,T,T] t420 = true := checkShortTree_node_of h421_ok t422_ok t423_ok
private def t417 : ShortTree := SN (some h418) t419 t420
private theorem t417_ok : checkShortTree certSigmaS1Tbl st_7 0 F [F,F,T,T] t417 = true := checkShortTree_node_of h418_ok t419_ok t420_ok
private def t424 : ShortTree := (PR 0 0)
private theorem t424_ok : checkShortTree certSigmaS1Tbl st_7 0 F [T,F,T,T] t424 = true := rfl
private def t415 : ShortTree := SN (some h416) t417 t424
private theorem t415_ok : checkShortTree certSigmaS1Tbl st_7 0 F [F,T,T] t415 = true := checkShortTree_node_of h416_ok t417_ok t424_ok
private def t425 : ShortTree := PF
private theorem t425_ok : checkShortTree certSigmaS1Tbl st_7 0 F [T,T,T] t425 = true := rfl
private def t413 : ShortTree := SN (some h414) t415 t425
private theorem t413_ok : checkShortTree certSigmaS1Tbl st_7 0 F [T,T] t413 = true := checkShortTree_node_of h414_ok t415_ok t425_ok
private def t410 : ShortTree := SN (some h411) t412 t413
private theorem t410_ok : checkShortTree certSigmaS1Tbl st_7 0 F [T] t410 = true := checkShortTree_node_of h411_ok t412_ok t413_ok
private def t408 : ShortTree := SN none t409 t410
private theorem t408_ok : checkShortTree certSigmaS1Tbl st_7 0 F [] t408 = true := checkShortTree_node_of rfl t409_ok t410_ok
private theorem st_7_ok : ∃ st mv, certSigmaS1Tbl.get 7 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_7) (mv := MF 0 F (LS (SW 216 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t408) rfl (checkSigmaMove_freeze_of rfl rfl t408_ok)

private def st_8 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F] [F,F,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,F,T,F] [F,F,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,F,T,F] [F,F,T,F,F,T,F])] 0)
private def t427 : ShortTree := (PL 0 0)
private theorem t427_ok : checkShortTree certSigmaS1Tbl st_8 0 T [F] t427 = true := rfl
private def h429 : HereWit := (DF 0)
private theorem h429_ok : checkHereWit certSigmaS1Tbl st_8 0 [T] h429 = true := rfl
private def t430 : ShortTree := (PL 0 0)
private theorem t430_ok : checkShortTree certSigmaS1Tbl st_8 0 T [T,F] t430 = true := rfl
private def h432 : HereWit := (DF 0)
private theorem h432_ok : checkHereWit certSigmaS1Tbl st_8 0 [T,T] h432 = true := rfl
private def h434 : HereWit := (DF 0)
private theorem h434_ok : checkHereWit certSigmaS1Tbl st_8 0 [T,T,F] h434 = true := rfl
private def h436 : HereWit := (DF 0)
private theorem h436_ok : checkHereWit certSigmaS1Tbl st_8 0 [T,T,F,F] h436 = true := rfl
private def t437 : ShortTree := PF
private theorem t437_ok : checkShortTree certSigmaS1Tbl st_8 0 T [T,T,F,F,F] t437 = true := rfl
private def t438 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (HS (SW 220 1 2 0 0 [2,0,4,3,5,6,1]))))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF))
private theorem t438_ok : checkShortTree certSigmaS1Tbl st_8 0 T [T,T,F,F,T] t438 = true := rfl
private def t435 : ShortTree := SN (some h436) t437 t438
private theorem t435_ok : checkShortTree certSigmaS1Tbl st_8 0 T [T,T,F,F] t435 = true := checkShortTree_node_of h436_ok t437_ok t438_ok
private def t439 : ShortTree := PF
private theorem t439_ok : checkShortTree certSigmaS1Tbl st_8 0 T [T,T,F,T] t439 = true := rfl
private def t433 : ShortTree := SN (some h434) t435 t439
private theorem t433_ok : checkShortTree certSigmaS1Tbl st_8 0 T [T,T,F] t433 = true := checkShortTree_node_of h434_ok t435_ok t439_ok
private def t440 : ShortTree := PF
private theorem t440_ok : checkShortTree certSigmaS1Tbl st_8 0 T [T,T,T] t440 = true := rfl
private def t431 : ShortTree := SN (some h432) t433 t440
private theorem t431_ok : checkShortTree certSigmaS1Tbl st_8 0 T [T,T] t431 = true := checkShortTree_node_of h432_ok t433_ok t440_ok
private def t428 : ShortTree := SN (some h429) t430 t431
private theorem t428_ok : checkShortTree certSigmaS1Tbl st_8 0 T [T] t428 = true := checkShortTree_node_of h429_ok t430_ok t431_ok
private def t426 : ShortTree := SN none t427 t428
private theorem t426_ok : checkShortTree certSigmaS1Tbl st_8 0 T [] t426 = true := checkShortTree_node_of rfl t427_ok t428_ok
private theorem st_8_ok : ∃ st mv, certSigmaS1Tbl.get 8 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_8) (mv := MF 0 T (LS (SW 219 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t426) rfl (checkSigmaMove_freeze_of rfl rfl t426_ok)

private def st_9 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F,T] [F,F,T,F,F,T,F,T]),(SF [0,0] [[F,F,T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,F,T,F,T] [F,F,T,F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,F,T,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,F,T,F,T] [F,F,T,F,F,T,F,T])] 0)
private def t442 : ShortTree := (PR 0 0)
private theorem t442_ok : checkShortTree certSigmaS1Tbl st_9 0 F [F] t442 = true := rfl
private def h444 : HereWit := (DF 0)
private theorem h444_ok : checkHereWit certSigmaS1Tbl st_9 0 [T] h444 = true := rfl
private def t445 : ShortTree := (PR 0 0)
private theorem t445_ok : checkShortTree certSigmaS1Tbl st_9 0 F [F,T] t445 = true := rfl
private def h447 : HereWit := (DF 0)
private theorem h447_ok : checkHereWit certSigmaS1Tbl st_9 0 [T,T] h447 = true := rfl
private def h449 : HereWit := (DF 0)
private theorem h449_ok : checkHereWit certSigmaS1Tbl st_9 0 [F,T,T] h449 = true := rfl
private def h451 : HereWit := (DF 0)
private theorem h451_ok : checkHereWit certSigmaS1Tbl st_9 0 [F,F,T,T] h451 = true := rfl
private def t452 : ShortTree := PF
private theorem t452_ok : checkShortTree certSigmaS1Tbl st_9 0 F [F,F,F,T,T] t452 = true := rfl
private def t453 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 222 1 2 0 0 [2,0,4,3,5,6,1]))) (PR 0 0) (SL (DF 0)))) PF) PF)) PF))
private theorem t453_ok : checkShortTree certSigmaS1Tbl st_9 0 F [T,F,F,T,T] t453 = true := rfl
private def t450 : ShortTree := SN (some h451) t452 t453
private theorem t450_ok : checkShortTree certSigmaS1Tbl st_9 0 F [F,F,T,T] t450 = true := checkShortTree_node_of h451_ok t452_ok t453_ok
private def t454 : ShortTree := (PR 0 0)
private theorem t454_ok : checkShortTree certSigmaS1Tbl st_9 0 F [T,F,T,T] t454 = true := rfl
private def t448 : ShortTree := SN (some h449) t450 t454
private theorem t448_ok : checkShortTree certSigmaS1Tbl st_9 0 F [F,T,T] t448 = true := checkShortTree_node_of h449_ok t450_ok t454_ok
private def t455 : ShortTree := PF
private theorem t455_ok : checkShortTree certSigmaS1Tbl st_9 0 F [T,T,T] t455 = true := rfl
private def t446 : ShortTree := SN (some h447) t448 t455
private theorem t446_ok : checkShortTree certSigmaS1Tbl st_9 0 F [T,T] t446 = true := checkShortTree_node_of h447_ok t448_ok t455_ok
private def t443 : ShortTree := SN (some h444) t445 t446
private theorem t443_ok : checkShortTree certSigmaS1Tbl st_9 0 F [T] t443 = true := checkShortTree_node_of h444_ok t445_ok t446_ok
private def t441 : ShortTree := SN none t442 t443
private theorem t441_ok : checkShortTree certSigmaS1Tbl st_9 0 F [] t441 = true := checkShortTree_node_of rfl t442_ok t443_ok
private theorem st_9_ok : ∃ st mv, certSigmaS1Tbl.get 9 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_9) (mv := MF 0 F (LS (SW 221 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t441) rfl (checkSigmaMove_freeze_of rfl rfl t441_ok)

private def st_10 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F,T,T] [F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,F,T,F,T,T] [F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,F,T,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,F,T,F,T,T] [F,F,T,F,F,T,F,T,T])] 0)
private def t457 : ShortTree := (PR 0 0)
private theorem t457_ok : checkShortTree certSigmaS1Tbl st_10 0 F [F] t457 = true := rfl
private def h459 : HereWit := (DF 0)
private theorem h459_ok : checkHereWit certSigmaS1Tbl st_10 0 [T] h459 = true := rfl
private def t460 : ShortTree := (PR 0 0)
private theorem t460_ok : checkShortTree certSigmaS1Tbl st_10 0 F [F,T] t460 = true := rfl
private def h462 : HereWit := (DF 0)
private theorem h462_ok : checkHereWit certSigmaS1Tbl st_10 0 [T,T] h462 = true := rfl
private def h464 : HereWit := (DF 0)
private theorem h464_ok : checkHereWit certSigmaS1Tbl st_10 0 [F,T,T] h464 = true := rfl
private def h466 : HereWit := (DF 0)
private theorem h466_ok : checkHereWit certSigmaS1Tbl st_10 0 [F,F,T,T] h466 = true := rfl
private def t467 : ShortTree := PF
private theorem t467_ok : checkShortTree certSigmaS1Tbl st_10 0 F [F,F,F,T,T] t467 = true := rfl
private def t468 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SL (DF 0))) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 224 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF)) PF))
private theorem t468_ok : checkShortTree certSigmaS1Tbl st_10 0 F [T,F,F,T,T] t468 = true := rfl
private def t465 : ShortTree := SN (some h466) t467 t468
private theorem t465_ok : checkShortTree certSigmaS1Tbl st_10 0 F [F,F,T,T] t465 = true := checkShortTree_node_of h466_ok t467_ok t468_ok
private def t469 : ShortTree := (PR 0 0)
private theorem t469_ok : checkShortTree certSigmaS1Tbl st_10 0 F [T,F,T,T] t469 = true := rfl
private def t463 : ShortTree := SN (some h464) t465 t469
private theorem t463_ok : checkShortTree certSigmaS1Tbl st_10 0 F [F,T,T] t463 = true := checkShortTree_node_of h464_ok t465_ok t469_ok
private def t470 : ShortTree := PF
private theorem t470_ok : checkShortTree certSigmaS1Tbl st_10 0 F [T,T,T] t470 = true := rfl
private def t461 : ShortTree := SN (some h462) t463 t470
private theorem t461_ok : checkShortTree certSigmaS1Tbl st_10 0 F [T,T] t461 = true := checkShortTree_node_of h462_ok t463_ok t470_ok
private def t458 : ShortTree := SN (some h459) t460 t461
private theorem t458_ok : checkShortTree certSigmaS1Tbl st_10 0 F [T] t458 = true := checkShortTree_node_of h459_ok t460_ok t461_ok
private def t456 : ShortTree := SN none t457 t458
private theorem t456_ok : checkShortTree certSigmaS1Tbl st_10 0 F [] t456 = true := checkShortTree_node_of rfl t457_ok t458_ok
private theorem st_10_ok : ∃ st mv, certSigmaS1Tbl.get 10 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_10) (mv := MF 0 F (LS (SW 223 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t456) rfl (checkSigmaMove_freeze_of rfl rfl t456_ok)

private def st_11 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F,T,T,F] [F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,F,T,F,T,T,F] [F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,F,T,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,F,T,F,T,T,F] [F,F,T,F,F,T,F,T,T,F])] 0)
private def t472 : ShortTree := (PR 0 0)
private theorem t472_ok : checkShortTree certSigmaS1Tbl st_11 0 F [F] t472 = true := rfl
private def h474 : HereWit := (DF 0)
private theorem h474_ok : checkHereWit certSigmaS1Tbl st_11 0 [T] h474 = true := rfl
private def t475 : ShortTree := (PR 0 0)
private theorem t475_ok : checkShortTree certSigmaS1Tbl st_11 0 F [F,T] t475 = true := rfl
private def h477 : HereWit := (DF 0)
private theorem h477_ok : checkHereWit certSigmaS1Tbl st_11 0 [T,T] h477 = true := rfl
private def h479 : HereWit := (DF 0)
private theorem h479_ok : checkHereWit certSigmaS1Tbl st_11 0 [F,T,T] h479 = true := rfl
private def h481 : HereWit := (DF 0)
private theorem h481_ok : checkHereWit certSigmaS1Tbl st_11 0 [F,F,T,T] h481 = true := rfl
private def t482 : ShortTree := PF
private theorem t482_ok : checkShortTree certSigmaS1Tbl st_11 0 F [F,F,F,T,T] t482 = true := rfl
private def t483 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 226 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF)) PF))
private theorem t483_ok : checkShortTree certSigmaS1Tbl st_11 0 F [T,F,F,T,T] t483 = true := rfl
private def t480 : ShortTree := SN (some h481) t482 t483
private theorem t480_ok : checkShortTree certSigmaS1Tbl st_11 0 F [F,F,T,T] t480 = true := checkShortTree_node_of h481_ok t482_ok t483_ok
private def t484 : ShortTree := (PR 0 0)
private theorem t484_ok : checkShortTree certSigmaS1Tbl st_11 0 F [T,F,T,T] t484 = true := rfl
private def t478 : ShortTree := SN (some h479) t480 t484
private theorem t478_ok : checkShortTree certSigmaS1Tbl st_11 0 F [F,T,T] t478 = true := checkShortTree_node_of h479_ok t480_ok t484_ok
private def t485 : ShortTree := PF
private theorem t485_ok : checkShortTree certSigmaS1Tbl st_11 0 F [T,T,T] t485 = true := rfl
private def t476 : ShortTree := SN (some h477) t478 t485
private theorem t476_ok : checkShortTree certSigmaS1Tbl st_11 0 F [T,T] t476 = true := checkShortTree_node_of h477_ok t478_ok t485_ok
private def t473 : ShortTree := SN (some h474) t475 t476
private theorem t473_ok : checkShortTree certSigmaS1Tbl st_11 0 F [T] t473 = true := checkShortTree_node_of h474_ok t475_ok t476_ok
private def t471 : ShortTree := SN none t472 t473
private theorem t471_ok : checkShortTree certSigmaS1Tbl st_11 0 F [] t471 = true := checkShortTree_node_of rfl t472_ok t473_ok
private theorem st_11_ok : ∃ st mv, certSigmaS1Tbl.get 11 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_11) (mv := MF 0 F (LS (SW 225 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t471) rfl (checkSigmaMove_freeze_of rfl rfl t471_ok)

private def st_12 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F,T,T,F,F] [F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,F,T,F,T,T,F,F] [F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,F,T,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,F,T,F,T,T,F,F] [F,F,T,F,F,T,F,T,T,F,F])] 0)
private def t487 : ShortTree := (PR 0 0)
private theorem t487_ok : checkShortTree certSigmaS1Tbl st_12 0 F [F] t487 = true := rfl
private def h489 : HereWit := (DF 0)
private theorem h489_ok : checkHereWit certSigmaS1Tbl st_12 0 [T] h489 = true := rfl
private def t490 : ShortTree := (PR 0 0)
private theorem t490_ok : checkShortTree certSigmaS1Tbl st_12 0 F [F,T] t490 = true := rfl
private def h492 : HereWit := (DF 0)
private theorem h492_ok : checkHereWit certSigmaS1Tbl st_12 0 [T,T] h492 = true := rfl
private def h494 : HereWit := (DF 0)
private theorem h494_ok : checkHereWit certSigmaS1Tbl st_12 0 [F,T,T] h494 = true := rfl
private def h496 : HereWit := (DF 0)
private theorem h496_ok : checkHereWit certSigmaS1Tbl st_12 0 [F,F,T,T] h496 = true := rfl
private def t497 : ShortTree := PF
private theorem t497_ok : checkShortTree certSigmaS1Tbl st_12 0 F [F,F,F,T,T] t497 = true := rfl
private def t498 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 228 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF)) PF))
private theorem t498_ok : checkShortTree certSigmaS1Tbl st_12 0 F [T,F,F,T,T] t498 = true := rfl
private def t495 : ShortTree := SN (some h496) t497 t498
private theorem t495_ok : checkShortTree certSigmaS1Tbl st_12 0 F [F,F,T,T] t495 = true := checkShortTree_node_of h496_ok t497_ok t498_ok
private def t499 : ShortTree := (PR 0 0)
private theorem t499_ok : checkShortTree certSigmaS1Tbl st_12 0 F [T,F,T,T] t499 = true := rfl
private def t493 : ShortTree := SN (some h494) t495 t499
private theorem t493_ok : checkShortTree certSigmaS1Tbl st_12 0 F [F,T,T] t493 = true := checkShortTree_node_of h494_ok t495_ok t499_ok
private def t500 : ShortTree := PF
private theorem t500_ok : checkShortTree certSigmaS1Tbl st_12 0 F [T,T,T] t500 = true := rfl
private def t491 : ShortTree := SN (some h492) t493 t500
private theorem t491_ok : checkShortTree certSigmaS1Tbl st_12 0 F [T,T] t491 = true := checkShortTree_node_of h492_ok t493_ok t500_ok
private def t488 : ShortTree := SN (some h489) t490 t491
private theorem t488_ok : checkShortTree certSigmaS1Tbl st_12 0 F [T] t488 = true := checkShortTree_node_of h489_ok t490_ok t491_ok
private def t486 : ShortTree := SN none t487 t488
private theorem t486_ok : checkShortTree certSigmaS1Tbl st_12 0 F [] t486 = true := checkShortTree_node_of rfl t487_ok t488_ok
private theorem st_12_ok : ∃ st mv, certSigmaS1Tbl.get 12 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_12) (mv := MF 0 F (LS (SW 227 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t486) rfl (checkSigmaMove_freeze_of rfl rfl t486_ok)

private def st_13 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F,T,T,F,F,T] [F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,F,T,F,T,T,F,F,T] [F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,F,T,F,T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,F,T,F,T,T,F,F,T] [F,F,T,F,F,T,F,T,T,F,F,T])] 0)
private def t502 : ShortTree := (PR 0 0)
private theorem t502_ok : checkShortTree certSigmaS1Tbl st_13 0 F [F] t502 = true := rfl
private def h504 : HereWit := (DF 0)
private theorem h504_ok : checkHereWit certSigmaS1Tbl st_13 0 [T] h504 = true := rfl
private def t505 : ShortTree := (PR 0 0)
private theorem t505_ok : checkShortTree certSigmaS1Tbl st_13 0 F [F,T] t505 = true := rfl
private def h507 : HereWit := (DF 0)
private theorem h507_ok : checkHereWit certSigmaS1Tbl st_13 0 [T,T] h507 = true := rfl
private def h509 : HereWit := (DF 0)
private theorem h509_ok : checkHereWit certSigmaS1Tbl st_13 0 [F,T,T] h509 = true := rfl
private def h511 : HereWit := (DF 0)
private theorem h511_ok : checkHereWit certSigmaS1Tbl st_13 0 [F,F,T,T] h511 = true := rfl
private def t512 : ShortTree := PF
private theorem t512_ok : checkShortTree certSigmaS1Tbl st_13 0 F [F,F,F,T,T] t512 = true := rfl
private def t513 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) (SN (some (DF 0)) (SN (some (HS (SW 230 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF)) PF))
private theorem t513_ok : checkShortTree certSigmaS1Tbl st_13 0 F [T,F,F,T,T] t513 = true := rfl
private def t510 : ShortTree := SN (some h511) t512 t513
private theorem t510_ok : checkShortTree certSigmaS1Tbl st_13 0 F [F,F,T,T] t510 = true := checkShortTree_node_of h511_ok t512_ok t513_ok
private def t514 : ShortTree := (PR 0 0)
private theorem t514_ok : checkShortTree certSigmaS1Tbl st_13 0 F [T,F,T,T] t514 = true := rfl
private def t508 : ShortTree := SN (some h509) t510 t514
private theorem t508_ok : checkShortTree certSigmaS1Tbl st_13 0 F [F,T,T] t508 = true := checkShortTree_node_of h509_ok t510_ok t514_ok
private def t515 : ShortTree := PF
private theorem t515_ok : checkShortTree certSigmaS1Tbl st_13 0 F [T,T,T] t515 = true := rfl
private def t506 : ShortTree := SN (some h507) t508 t515
private theorem t506_ok : checkShortTree certSigmaS1Tbl st_13 0 F [T,T] t506 = true := checkShortTree_node_of h507_ok t508_ok t515_ok
private def t503 : ShortTree := SN (some h504) t505 t506
private theorem t503_ok : checkShortTree certSigmaS1Tbl st_13 0 F [T] t503 = true := checkShortTree_node_of h504_ok t505_ok t506_ok
private def t501 : ShortTree := SN none t502 t503
private theorem t501_ok : checkShortTree certSigmaS1Tbl st_13 0 F [] t501 = true := checkShortTree_node_of rfl t502_ok t503_ok
private theorem st_13_ok : ∃ st mv, certSigmaS1Tbl.get 13 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_13) (mv := MF 0 F (LS (SW 229 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t501) rfl (checkSigmaMove_freeze_of rfl rfl t501_ok)

private def sl0 : List SigmaMove := [
  (MF 0 T (LS (SW 231 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)) (PL 0 0)))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS1Tbl 14 sl0 = true := rfl

private def sl1 : List SigmaMove := [
  (MF 0 T (LS (SW 232 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS1Tbl 15 sl1 = true := rfl

private def sl2 : List SigmaMove := [
  (MF 0 T (LS (SW 233 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS1Tbl 16 sl2 = true := rfl

private def sl3 : List SigmaMove := [
  (MF 0 T (LS (SW 234 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0)))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS1Tbl 17 sl3 = true := rfl

private def sl4 : List SigmaMove := [
  (MF 0 T (LS (SW 235 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF))) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS1Tbl 18 sl4 = true := rfl

private def sl5 : List SigmaMove := [
  (MF 0 T (LS (SW 236 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 0 0))) PF) PF))) (PL 0 0))))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS1Tbl 19 sl5 = true := rfl

private def st_20 : SState := (SS [(SF [0] [] [F,F,T,F,T] [F,F,T,F,T]),(SF [0,0] [[F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T] [F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,T] [F,F,T,F,T])] 0)
private def t517 : ShortTree := (PL 0 0)
private theorem t517_ok : checkShortTree certSigmaS1Tbl st_20 0 T [F] t517 = true := rfl
private def h519 : HereWit := (HS (SW 238 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h519_ok : checkHereWit certSigmaS1Tbl st_20 0 [T] h519 = true := rfl
private def h521 : HereWit := (DF 0)
private theorem h521_ok : checkHereWit certSigmaS1Tbl st_20 0 [T,F] h521 = true := rfl
private def h523 : HereWit := (DF 0)
private theorem h523_ok : checkHereWit certSigmaS1Tbl st_20 0 [T,F,F] h523 = true := rfl
private def t524 : ShortTree := PF
private theorem t524_ok : checkShortTree certSigmaS1Tbl st_20 0 T [T,F,F,F] t524 = true := rfl
private def h526 : HereWit := (DF 0)
private theorem h526_ok : checkHereWit certSigmaS1Tbl st_20 0 [T,F,F,T] h526 = true := rfl
private def t527 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t527_ok : checkShortTree certSigmaS1Tbl st_20 0 T [T,F,F,T,F] t527 = true := rfl
private def t528 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 239 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF)) PF) PF)
private theorem t528_ok : checkShortTree certSigmaS1Tbl st_20 0 T [T,F,F,T,T] t528 = true := rfl
private def t525 : ShortTree := SN (some h526) t527 t528
private theorem t525_ok : checkShortTree certSigmaS1Tbl st_20 0 T [T,F,F,T] t525 = true := checkShortTree_node_of h526_ok t527_ok t528_ok
private def t522 : ShortTree := SN (some h523) t524 t525
private theorem t522_ok : checkShortTree certSigmaS1Tbl st_20 0 T [T,F,F] t522 = true := checkShortTree_node_of h523_ok t524_ok t525_ok
private def t529 : ShortTree := (PL 0 0)
private theorem t529_ok : checkShortTree certSigmaS1Tbl st_20 0 T [T,F,T] t529 = true := rfl
private def t520 : ShortTree := SN (some h521) t522 t529
private theorem t520_ok : checkShortTree certSigmaS1Tbl st_20 0 T [T,F] t520 = true := checkShortTree_node_of h521_ok t522_ok t529_ok
private def t530 : ShortTree := (PL 0 0)
private theorem t530_ok : checkShortTree certSigmaS1Tbl st_20 0 T [T,T] t530 = true := rfl
private def t518 : ShortTree := SN (some h519) t520 t530
private theorem t518_ok : checkShortTree certSigmaS1Tbl st_20 0 T [T] t518 = true := checkShortTree_node_of h519_ok t520_ok t530_ok
private def t516 : ShortTree := SN none t517 t518
private theorem t516_ok : checkShortTree certSigmaS1Tbl st_20 0 T [] t516 = true := checkShortTree_node_of rfl t517_ok t518_ok
private theorem st_20_ok : ∃ st mv, certSigmaS1Tbl.get 20 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_20) (mv := MF 0 T (LS (SW 237 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t516) rfl (checkSigmaMove_freeze_of rfl rfl t516_ok)

private def st_21 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T] [F,F,T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,T,T] [F,F,T,F,T,T])] 0)
private def h533 : HereWit := (DF 0)
private theorem h533_ok : checkHereWit certSigmaS1Tbl st_21 0 [F] h533 = true := rfl
private def h535 : HereWit := (DF 0)
private theorem h535_ok : checkHereWit certSigmaS1Tbl st_21 0 [F,F] h535 = true := rfl
private def t536 : ShortTree := PF
private theorem t536_ok : checkShortTree certSigmaS1Tbl st_21 0 T [F,F,F] t536 = true := rfl
private def h538 : HereWit := (DF 0)
private theorem h538_ok : checkHereWit certSigmaS1Tbl st_21 0 [F,F,T] h538 = true := rfl
private def t539 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) PF)))
private theorem t539_ok : checkShortTree certSigmaS1Tbl st_21 0 T [F,F,T,F] t539 = true := rfl
private def t540 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 241 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF)
private theorem t540_ok : checkShortTree certSigmaS1Tbl st_21 0 T [F,F,T,T] t540 = true := rfl
private def t537 : ShortTree := SN (some h538) t539 t540
private theorem t537_ok : checkShortTree certSigmaS1Tbl st_21 0 T [F,F,T] t537 = true := checkShortTree_node_of h538_ok t539_ok t540_ok
private def t534 : ShortTree := SN (some h535) t536 t537
private theorem t534_ok : checkShortTree certSigmaS1Tbl st_21 0 T [F,F] t534 = true := checkShortTree_node_of h535_ok t536_ok t537_ok
private def t541 : ShortTree := (PL 0 0)
private theorem t541_ok : checkShortTree certSigmaS1Tbl st_21 0 T [F,T] t541 = true := rfl
private def t532 : ShortTree := SN (some h533) t534 t541
private theorem t532_ok : checkShortTree certSigmaS1Tbl st_21 0 T [F] t532 = true := checkShortTree_node_of h533_ok t534_ok t541_ok
private def t542 : ShortTree := (PL 0 0)
private theorem t542_ok : checkShortTree certSigmaS1Tbl st_21 0 T [T] t542 = true := rfl
private def t531 : ShortTree := SN none t532 t542
private theorem t531_ok : checkShortTree certSigmaS1Tbl st_21 0 T [] t531 = true := checkShortTree_node_of rfl t532_ok t542_ok
private theorem st_21_ok : ∃ st mv, certSigmaS1Tbl.get 21 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_21) (mv := MF 0 T (LS (SW 240 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t531) rfl (checkSigmaMove_freeze_of rfl rfl t531_ok)

private def st_22 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T,F])] 0)
private def h545 : HereWit := (DF 0)
private theorem h545_ok : checkHereWit certSigmaS1Tbl st_22 0 [F] h545 = true := rfl
private def t546 : ShortTree := (PL 0 0)
private theorem t546_ok : checkShortTree certSigmaS1Tbl st_22 0 T [F,F] t546 = true := rfl
private def h548 : HereWit := (DF 0)
private theorem h548_ok : checkHereWit certSigmaS1Tbl st_22 0 [F,T] h548 = true := rfl
private def t549 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 243 1 2 0 0 [2,0,4,3,5,6,1])))) PF) PF))) PF) PF)))
private theorem t549_ok : checkShortTree certSigmaS1Tbl st_22 0 T [F,T,F] t549 = true := rfl
private def t550 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 244 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (HS (SW 245 1 2 0 0 [2,0,4,3,5,6,1]))))) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t550_ok : checkShortTree certSigmaS1Tbl st_22 0 T [F,T,T] t550 = true := rfl
private def t547 : ShortTree := SN (some h548) t549 t550
private theorem t547_ok : checkShortTree certSigmaS1Tbl st_22 0 T [F,T] t547 = true := checkShortTree_node_of h548_ok t549_ok t550_ok
private def t544 : ShortTree := SN (some h545) t546 t547
private theorem t544_ok : checkShortTree certSigmaS1Tbl st_22 0 T [F] t544 = true := checkShortTree_node_of h545_ok t546_ok t547_ok
private def t551 : ShortTree := (PL 0 0)
private theorem t551_ok : checkShortTree certSigmaS1Tbl st_22 0 T [T] t551 = true := rfl
private def t543 : ShortTree := SN none t544 t551
private theorem t543_ok : checkShortTree certSigmaS1Tbl st_22 0 T [] t543 = true := checkShortTree_node_of rfl t544_ok t551_ok
private theorem st_22_ok : ∃ st mv, certSigmaS1Tbl.get 22 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_22) (mv := MF 0 T (LS (SW 242 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t543) rfl (checkSigmaMove_freeze_of rfl rfl t543_ok)

private def st_23 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F] [F,F,T,F,T,T,F,F]),(SF [0,0] [[F,F,T,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T,F,F] [F,F,T,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,T,T,F,F] [F,F,T,F,T,T,F,F])] 0)
private def t553 : ShortTree := (PL 0 0)
private theorem t553_ok : checkShortTree certSigmaS1Tbl st_23 0 T [F] t553 = true := rfl
private def h555 : HereWit := (DF 0)
private theorem h555_ok : checkHereWit certSigmaS1Tbl st_23 0 [T] h555 = true := rfl
private def t556 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 247 1 2 0 0 [2,0,4,3,5,6,1]))) (SL (DF 0)) PF)) PF) PF))) PF) PF)))
private theorem t556_ok : checkShortTree certSigmaS1Tbl st_23 0 T [T,F] t556 = true := rfl
private def h558 : HereWit := (DF 0)
private theorem h558_ok : checkHereWit certSigmaS1Tbl st_23 0 [T,T] h558 = true := rfl
private def t559 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 248 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 249 1 2 0 0 [2,0,4,3,5,6,1]))) (SL (DF 0)) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF) PF))) (PL 0 0)) (PL 0 0))) PF)
private theorem t559_ok : checkShortTree certSigmaS1Tbl st_23 0 T [T,T,F] t559 = true := rfl
private def t560 : ShortTree := PF
private theorem t560_ok : checkShortTree certSigmaS1Tbl st_23 0 T [T,T,T] t560 = true := rfl
private def t557 : ShortTree := SN (some h558) t559 t560
private theorem t557_ok : checkShortTree certSigmaS1Tbl st_23 0 T [T,T] t557 = true := checkShortTree_node_of h558_ok t559_ok t560_ok
private def t554 : ShortTree := SN (some h555) t556 t557
private theorem t554_ok : checkShortTree certSigmaS1Tbl st_23 0 T [T] t554 = true := checkShortTree_node_of h555_ok t556_ok t557_ok
private def t552 : ShortTree := SN none t553 t554
private theorem t552_ok : checkShortTree certSigmaS1Tbl st_23 0 T [] t552 = true := checkShortTree_node_of rfl t553_ok t554_ok
private theorem st_23_ok : ∃ st mv, certSigmaS1Tbl.get 23 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_23) (mv := MF 0 T (LS (SW 246 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t552) rfl (checkSigmaMove_freeze_of rfl rfl t552_ok)

private def st_24 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T] [F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T,F,F,T] [F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,T,T,F,F,T] [F,F,T,F,T,T,F,F,T])] 0)
private def t562 : ShortTree := (PR 0 0)
private theorem t562_ok : checkShortTree certSigmaS1Tbl st_24 0 F [F] t562 = true := rfl
private def h564 : HereWit := (DF 0)
private theorem h564_ok : checkHereWit certSigmaS1Tbl st_24 0 [T] h564 = true := rfl
private def h566 : HereWit := (DF 0)
private theorem h566_ok : checkHereWit certSigmaS1Tbl st_24 0 [F,T] h566 = true := rfl
private def t567 : ShortTree := (SN (some (DF 0)) PF (SN (some (HS (SW 251 1 2 0 0 [2,0,4,3,5,6,1]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SL (DF 0)))) PF) (SN (some (DF 0)) (SN (some (HS (SW 252 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF))) (PR 0 0)) PF)))
private theorem t567_ok : checkShortTree certSigmaS1Tbl st_24 0 F [F,F,T] t567 = true := rfl
private def t568 : ShortTree := (PR 0 0)
private theorem t568_ok : checkShortTree certSigmaS1Tbl st_24 0 F [T,F,T] t568 = true := rfl
private def t565 : ShortTree := SN (some h566) t567 t568
private theorem t565_ok : checkShortTree certSigmaS1Tbl st_24 0 F [F,T] t565 = true := checkShortTree_node_of h566_ok t567_ok t568_ok
private def t569 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 253 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (SL (DF 0)) PF))) PF) (PR 0 0))) PF) PF)) PF)
private theorem t569_ok : checkShortTree certSigmaS1Tbl st_24 0 F [T,T] t569 = true := rfl
private def t563 : ShortTree := SN (some h564) t565 t569
private theorem t563_ok : checkShortTree certSigmaS1Tbl st_24 0 F [T] t563 = true := checkShortTree_node_of h564_ok t565_ok t569_ok
private def t561 : ShortTree := SN none t562 t563
private theorem t561_ok : checkShortTree certSigmaS1Tbl st_24 0 F [] t561 = true := checkShortTree_node_of rfl t562_ok t563_ok
private theorem st_24_ok : ∃ st mv, certSigmaS1Tbl.get 24 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_24) (mv := MF 0 F (LS (SW 250 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t561) rfl (checkSigmaMove_freeze_of rfl rfl t561_ok)

private def st_25 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,F])] 0)
private def t570 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 255 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF))) PF) PF)))
private theorem t570_ok : checkShortTree certSigmaS1Tbl st_25 0 T [] t570 = true := rfl
private theorem st_25_ok : ∃ st mv, certSigmaS1Tbl.get 25 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_25) (mv := MF 0 T (LS (SW 254 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t570) rfl (checkSigmaMove_freeze_of rfl rfl t570_ok)

private def st_26 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T] [F,F,T,F,T,T,F,F,T,F,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T] [F,F,T,F,T,T,F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,F,T] [F,F,T,F,T,T,F,F,T,F,T])] 0)
private def t571 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 257 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0)))
private theorem t571_ok : checkShortTree certSigmaS1Tbl st_26 0 T [] t571 = true := rfl
private theorem st_26_ok : ∃ st mv, certSigmaS1Tbl.get 26 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_26) (mv := MF 0 T (LS (SW 256 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t571) rfl (checkSigmaMove_freeze_of rfl rfl t571_ok)

private def st_27 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T,T] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,F,T,T] [F,F,T,F,T,T,F,F,T,F,T,T])] 0)
private def t572 : ShortTree := (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 259 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0))
private theorem t572_ok : checkShortTree certSigmaS1Tbl st_27 0 T [] t572 = true := rfl
private theorem st_27_ok : ∃ st mv, certSigmaS1Tbl.get 27 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_27) (mv := MF 0 T (LS (SW 258 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t572) rfl (checkSigmaMove_freeze_of rfl rfl t572_ok)

private def st_28 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T] [F,F,T,F,T,T,F,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,T] [F,F,T,F,T,T,F,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,T] [F,F,T,F,T,T,F,F,T,T])] 0)
private def h575 : HereWit := (DF 0)
private theorem h575_ok : checkHereWit certSigmaS1Tbl st_28 0 [F] h575 = true := rfl
private def h577 : HereWit := (DF 0)
private theorem h577_ok : checkHereWit certSigmaS1Tbl st_28 0 [F,F] h577 = true := rfl
private def t578 : ShortTree := PF
private theorem t578_ok : checkShortTree certSigmaS1Tbl st_28 0 T [F,F,F] t578 = true := rfl
private def h580 : HereWit := (HS (SW 207 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h580_ok : checkHereWit certSigmaS1Tbl st_28 0 [F,F,T] h580 = true := rfl
private def t581 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 224 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF) PF))) (PL 0 0))
private theorem t581_ok : checkShortTree certSigmaS1Tbl st_28 0 T [F,F,T,F] t581 = true := rfl
private def t582 : ShortTree := (PL 0 0)
private theorem t582_ok : checkShortTree certSigmaS1Tbl st_28 0 T [F,F,T,T] t582 = true := rfl
private def t579 : ShortTree := SN (some h580) t581 t582
private theorem t579_ok : checkShortTree certSigmaS1Tbl st_28 0 T [F,F,T] t579 = true := checkShortTree_node_of h580_ok t581_ok t582_ok
private def t576 : ShortTree := SN (some h577) t578 t579
private theorem t576_ok : checkShortTree certSigmaS1Tbl st_28 0 T [F,F] t576 = true := checkShortTree_node_of h577_ok t578_ok t579_ok
private def t583 : ShortTree := (PL 0 0)
private theorem t583_ok : checkShortTree certSigmaS1Tbl st_28 0 T [F,T] t583 = true := rfl
private def t574 : ShortTree := SN (some h575) t576 t583
private theorem t574_ok : checkShortTree certSigmaS1Tbl st_28 0 T [F] t574 = true := checkShortTree_node_of h575_ok t576_ok t583_ok
private def t584 : ShortTree := (PL 0 0)
private theorem t584_ok : checkShortTree certSigmaS1Tbl st_28 0 T [T] t584 = true := rfl
private def t573 : ShortTree := SN none t574 t584
private theorem t573_ok : checkShortTree certSigmaS1Tbl st_28 0 T [] t573 = true := checkShortTree_node_of rfl t574_ok t584_ok
private theorem st_28_ok : ∃ st mv, certSigmaS1Tbl.get 28 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_28) (mv := MF 0 T (LS (SW 260 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t573) rfl (checkSigmaMove_freeze_of rfl rfl t573_ok)

private def st_29 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F] [F,F,T,F,T,T,F,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F] [F,F,T,F,T,T,F,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,T,F] [F,F,T,F,T,T,F,F,T,T,F])] 0)
private def h587 : HereWit := (DF 0)
private theorem h587_ok : checkHereWit certSigmaS1Tbl st_29 0 [F] h587 = true := rfl
private def t588 : ShortTree := (PL 0 0)
private theorem t588_ok : checkShortTree certSigmaS1Tbl st_29 0 T [F,F] t588 = true := rfl
private def h590 : HereWit := (HS (SW 262 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h590_ok : checkHereWit certSigmaS1Tbl st_29 0 [F,T] h590 = true := rfl
private def h592 : HereWit := (DF 0)
private theorem h592_ok : checkHereWit certSigmaS1Tbl st_29 0 [F,T,F] h592 = true := rfl
private def h594 : HereWit := (DF 0)
private theorem h594_ok : checkHereWit certSigmaS1Tbl st_29 0 [F,T,F,F] h594 = true := rfl
private def t595 : ShortTree := PF
private theorem t595_ok : checkShortTree certSigmaS1Tbl st_29 0 T [F,T,F,F,F] t595 = true := rfl
private def h597 : HereWit := (DF 0)
private theorem h597_ok : checkHereWit certSigmaS1Tbl st_29 0 [F,T,F,F,T] h597 = true := rfl
private def t598 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 263 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF)))
private theorem t598_ok : checkShortTree certSigmaS1Tbl st_29 0 T [F,T,F,F,T,F] t598 = true := rfl
private def t599 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF)
private theorem t599_ok : checkShortTree certSigmaS1Tbl st_29 0 T [F,T,F,F,T,T] t599 = true := rfl
private def t596 : ShortTree := SN (some h597) t598 t599
private theorem t596_ok : checkShortTree certSigmaS1Tbl st_29 0 T [F,T,F,F,T] t596 = true := checkShortTree_node_of h597_ok t598_ok t599_ok
private def t593 : ShortTree := SN (some h594) t595 t596
private theorem t593_ok : checkShortTree certSigmaS1Tbl st_29 0 T [F,T,F,F] t593 = true := checkShortTree_node_of h594_ok t595_ok t596_ok
private def t600 : ShortTree := (PL 0 0)
private theorem t600_ok : checkShortTree certSigmaS1Tbl st_29 0 T [F,T,F,T] t600 = true := rfl
private def t591 : ShortTree := SN (some h592) t593 t600
private theorem t591_ok : checkShortTree certSigmaS1Tbl st_29 0 T [F,T,F] t591 = true := checkShortTree_node_of h592_ok t593_ok t600_ok
private def t601 : ShortTree := (PL 0 0)
private theorem t601_ok : checkShortTree certSigmaS1Tbl st_29 0 T [F,T,T] t601 = true := rfl
private def t589 : ShortTree := SN (some h590) t591 t601
private theorem t589_ok : checkShortTree certSigmaS1Tbl st_29 0 T [F,T] t589 = true := checkShortTree_node_of h590_ok t591_ok t601_ok
private def t586 : ShortTree := SN (some h587) t588 t589
private theorem t586_ok : checkShortTree certSigmaS1Tbl st_29 0 T [F] t586 = true := checkShortTree_node_of h587_ok t588_ok t589_ok
private def t602 : ShortTree := (PL 0 0)
private theorem t602_ok : checkShortTree certSigmaS1Tbl st_29 0 T [T] t602 = true := rfl
private def t585 : ShortTree := SN none t586 t602
private theorem t585_ok : checkShortTree certSigmaS1Tbl st_29 0 T [] t585 = true := checkShortTree_node_of rfl t586_ok t602_ok
private theorem st_29_ok : ∃ st mv, certSigmaS1Tbl.get 29 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_29) (mv := MF 0 T (LS (SW 261 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t585) rfl (checkSigmaMove_freeze_of rfl rfl t585_ok)

private def st_30 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,T,F,F])] 0)
private def t604 : ShortTree := (PL 0 0)
private theorem t604_ok : checkShortTree certSigmaS1Tbl st_30 0 T [F] t604 = true := rfl
private def h606 : HereWit := (HS (SW 265 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h606_ok : checkHereWit certSigmaS1Tbl st_30 0 [T] h606 = true := rfl
private def h608 : HereWit := (DF 0)
private theorem h608_ok : checkHereWit certSigmaS1Tbl st_30 0 [T,F] h608 = true := rfl
private def h610 : HereWit := (DF 0)
private theorem h610_ok : checkHereWit certSigmaS1Tbl st_30 0 [T,F,F] h610 = true := rfl
private def t611 : ShortTree := PF
private theorem t611_ok : checkShortTree certSigmaS1Tbl st_30 0 T [T,F,F,F] t611 = true := rfl
private def h613 : HereWit := (DF 0)
private theorem h613_ok : checkHereWit certSigmaS1Tbl st_30 0 [T,F,F,T] h613 = true := rfl
private def t614 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (HS (SW 266 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t614_ok : checkShortTree certSigmaS1Tbl st_30 0 T [T,F,F,T,F] t614 = true := rfl
private def t615 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF)
private theorem t615_ok : checkShortTree certSigmaS1Tbl st_30 0 T [T,F,F,T,T] t615 = true := rfl
private def t612 : ShortTree := SN (some h613) t614 t615
private theorem t612_ok : checkShortTree certSigmaS1Tbl st_30 0 T [T,F,F,T] t612 = true := checkShortTree_node_of h613_ok t614_ok t615_ok
private def t609 : ShortTree := SN (some h610) t611 t612
private theorem t609_ok : checkShortTree certSigmaS1Tbl st_30 0 T [T,F,F] t609 = true := checkShortTree_node_of h610_ok t611_ok t612_ok
private def t616 : ShortTree := (PL 0 0)
private theorem t616_ok : checkShortTree certSigmaS1Tbl st_30 0 T [T,F,T] t616 = true := rfl
private def t607 : ShortTree := SN (some h608) t609 t616
private theorem t607_ok : checkShortTree certSigmaS1Tbl st_30 0 T [T,F] t607 = true := checkShortTree_node_of h608_ok t609_ok t616_ok
private def t617 : ShortTree := (PL 0 0)
private theorem t617_ok : checkShortTree certSigmaS1Tbl st_30 0 T [T,T] t617 = true := rfl
private def t605 : ShortTree := SN (some h606) t607 t617
private theorem t605_ok : checkShortTree certSigmaS1Tbl st_30 0 T [T] t605 = true := checkShortTree_node_of h606_ok t607_ok t617_ok
private def t603 : ShortTree := SN none t604 t605
private theorem t603_ok : checkShortTree certSigmaS1Tbl st_30 0 T [] t603 = true := checkShortTree_node_of rfl t604_ok t605_ok
private theorem st_30_ok : ∃ st mv, certSigmaS1Tbl.get 30 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_30) (mv := MF 0 T (LS (SW 264 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t603) rfl (checkSigmaMove_freeze_of rfl rfl t603_ok)

private def st_31 : SState := (SS [(SF [0] [] [F,F,T,T] [F,F,T,T]),(SF [0,0] [[F,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,T] [F,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,T] [F,F,T,T])] 0)
private def h620 : HereWit := (DF 0)
private theorem h620_ok : checkHereWit certSigmaS1Tbl st_31 0 [F] h620 = true := rfl
private def h622 : HereWit := (DF 0)
private theorem h622_ok : checkHereWit certSigmaS1Tbl st_31 0 [F,F] h622 = true := rfl
private def t623 : ShortTree := PF
private theorem t623_ok : checkShortTree certSigmaS1Tbl st_31 0 T [F,F,F] t623 = true := rfl
private def h625 : HereWit := (HS (SW 206 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h625_ok : checkHereWit certSigmaS1Tbl st_31 0 [F,F,T] h625 = true := rfl
private def t626 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF) PF))) (PL 0 0))
private theorem t626_ok : checkShortTree certSigmaS1Tbl st_31 0 T [F,F,T,F] t626 = true := rfl
private def t627 : ShortTree := (PL 0 0)
private theorem t627_ok : checkShortTree certSigmaS1Tbl st_31 0 T [F,F,T,T] t627 = true := rfl
private def t624 : ShortTree := SN (some h625) t626 t627
private theorem t624_ok : checkShortTree certSigmaS1Tbl st_31 0 T [F,F,T] t624 = true := checkShortTree_node_of h625_ok t626_ok t627_ok
private def t621 : ShortTree := SN (some h622) t623 t624
private theorem t621_ok : checkShortTree certSigmaS1Tbl st_31 0 T [F,F] t621 = true := checkShortTree_node_of h622_ok t623_ok t624_ok
private def t628 : ShortTree := (PL 0 0)
private theorem t628_ok : checkShortTree certSigmaS1Tbl st_31 0 T [F,T] t628 = true := rfl
private def t619 : ShortTree := SN (some h620) t621 t628
private theorem t619_ok : checkShortTree certSigmaS1Tbl st_31 0 T [F] t619 = true := checkShortTree_node_of h620_ok t621_ok t628_ok
private def t629 : ShortTree := (PL 0 0)
private theorem t629_ok : checkShortTree certSigmaS1Tbl st_31 0 T [T] t629 = true := rfl
private def t618 : ShortTree := SN none t619 t629
private theorem t618_ok : checkShortTree certSigmaS1Tbl st_31 0 T [] t618 = true := checkShortTree_node_of rfl t619_ok t629_ok
private theorem st_31_ok : ∃ st mv, certSigmaS1Tbl.get 31 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_31) (mv := MF 0 T (LS (SW 267 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t618) rfl (checkSigmaMove_freeze_of rfl rfl t618_ok)

private def st_32 : SState := (SS [(SF [0] [] [F,F,T,T,F] [F,F,T,T,F]),(SF [0,0] [[F,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,T,F] [F,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,T,F] [F,F,T,T,F])] 0)
private def h632 : HereWit := (DF 0)
private theorem h632_ok : checkHereWit certSigmaS1Tbl st_32 0 [F] h632 = true := rfl
private def t633 : ShortTree := (PL 0 0)
private theorem t633_ok : checkShortTree certSigmaS1Tbl st_32 0 T [F,F] t633 = true := rfl
private def h635 : HereWit := (HS (SW 269 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h635_ok : checkHereWit certSigmaS1Tbl st_32 0 [F,T] h635 = true := rfl
private def h637 : HereWit := (DF 0)
private theorem h637_ok : checkHereWit certSigmaS1Tbl st_32 0 [F,T,F] h637 = true := rfl
private def h639 : HereWit := (DF 0)
private theorem h639_ok : checkHereWit certSigmaS1Tbl st_32 0 [F,T,F,F] h639 = true := rfl
private def t640 : ShortTree := PF
private theorem t640_ok : checkShortTree certSigmaS1Tbl st_32 0 T [F,T,F,F,F] t640 = true := rfl
private def t641 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF))
private theorem t641_ok : checkShortTree certSigmaS1Tbl st_32 0 T [F,T,F,F,T] t641 = true := rfl
private def t638 : ShortTree := SN (some h639) t640 t641
private theorem t638_ok : checkShortTree certSigmaS1Tbl st_32 0 T [F,T,F,F] t638 = true := checkShortTree_node_of h639_ok t640_ok t641_ok
private def t642 : ShortTree := (PL 0 0)
private theorem t642_ok : checkShortTree certSigmaS1Tbl st_32 0 T [F,T,F,T] t642 = true := rfl
private def t636 : ShortTree := SN (some h637) t638 t642
private theorem t636_ok : checkShortTree certSigmaS1Tbl st_32 0 T [F,T,F] t636 = true := checkShortTree_node_of h637_ok t638_ok t642_ok
private def t643 : ShortTree := (PL 0 0)
private theorem t643_ok : checkShortTree certSigmaS1Tbl st_32 0 T [F,T,T] t643 = true := rfl
private def t634 : ShortTree := SN (some h635) t636 t643
private theorem t634_ok : checkShortTree certSigmaS1Tbl st_32 0 T [F,T] t634 = true := checkShortTree_node_of h635_ok t636_ok t643_ok
private def t631 : ShortTree := SN (some h632) t633 t634
private theorem t631_ok : checkShortTree certSigmaS1Tbl st_32 0 T [F] t631 = true := checkShortTree_node_of h632_ok t633_ok t634_ok
private def t644 : ShortTree := (PL 0 0)
private theorem t644_ok : checkShortTree certSigmaS1Tbl st_32 0 T [T] t644 = true := rfl
private def t630 : ShortTree := SN none t631 t644
private theorem t630_ok : checkShortTree certSigmaS1Tbl st_32 0 T [] t630 = true := checkShortTree_node_of rfl t631_ok t644_ok
private theorem st_32_ok : ∃ st mv, certSigmaS1Tbl.get 32 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_32) (mv := MF 0 T (LS (SW 268 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t630) rfl (checkSigmaMove_freeze_of rfl rfl t630_ok)

private def st_33 : SState := (SS [(SF [0] [] [F,F,T,T,F,F] [F,F,T,T,F,F]),(SF [0,0] [[F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,T,F,F] [F,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,T,F,F] [F,F,T,T,F,F])] 0)
private def t646 : ShortTree := (PL 0 0)
private theorem t646_ok : checkShortTree certSigmaS1Tbl st_33 0 T [F] t646 = true := rfl
private def h648 : HereWit := (HS (SW 271 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h648_ok : checkHereWit certSigmaS1Tbl st_33 0 [T] h648 = true := rfl
private def h650 : HereWit := (DF 0)
private theorem h650_ok : checkHereWit certSigmaS1Tbl st_33 0 [T,F] h650 = true := rfl
private def h652 : HereWit := (DF 0)
private theorem h652_ok : checkHereWit certSigmaS1Tbl st_33 0 [T,F,F] h652 = true := rfl
private def t653 : ShortTree := PF
private theorem t653_ok : checkShortTree certSigmaS1Tbl st_33 0 T [T,F,F,F] t653 = true := rfl
private def h655 : HereWit := (DF 0)
private theorem h655_ok : checkHereWit certSigmaS1Tbl st_33 0 [T,F,F,T] h655 = true := rfl
private def t656 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (HS (SW 272 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t656_ok : checkShortTree certSigmaS1Tbl st_33 0 T [T,F,F,T,F] t656 = true := rfl
private def t657 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF)
private theorem t657_ok : checkShortTree certSigmaS1Tbl st_33 0 T [T,F,F,T,T] t657 = true := rfl
private def t654 : ShortTree := SN (some h655) t656 t657
private theorem t654_ok : checkShortTree certSigmaS1Tbl st_33 0 T [T,F,F,T] t654 = true := checkShortTree_node_of h655_ok t656_ok t657_ok
private def t651 : ShortTree := SN (some h652) t653 t654
private theorem t651_ok : checkShortTree certSigmaS1Tbl st_33 0 T [T,F,F] t651 = true := checkShortTree_node_of h652_ok t653_ok t654_ok
private def t658 : ShortTree := (PL 0 0)
private theorem t658_ok : checkShortTree certSigmaS1Tbl st_33 0 T [T,F,T] t658 = true := rfl
private def t649 : ShortTree := SN (some h650) t651 t658
private theorem t649_ok : checkShortTree certSigmaS1Tbl st_33 0 T [T,F] t649 = true := checkShortTree_node_of h650_ok t651_ok t658_ok
private def t659 : ShortTree := (PL 0 0)
private theorem t659_ok : checkShortTree certSigmaS1Tbl st_33 0 T [T,T] t659 = true := rfl
private def t647 : ShortTree := SN (some h648) t649 t659
private theorem t647_ok : checkShortTree certSigmaS1Tbl st_33 0 T [T] t647 = true := checkShortTree_node_of h648_ok t649_ok t659_ok
private def t645 : ShortTree := SN none t646 t647
private theorem t645_ok : checkShortTree certSigmaS1Tbl st_33 0 T [] t645 = true := checkShortTree_node_of rfl t646_ok t647_ok
private theorem st_33_ok : ∃ st mv, certSigmaS1Tbl.get 33 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_33) (mv := MF 0 T (LS (SW 270 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t645) rfl (checkSigmaMove_freeze_of rfl rfl t645_ok)

private def st_34 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,T,F,F,T] [F,F,T,T,F,F,T])] 0)
private def h662 : HereWit := (DF 0)
private theorem h662_ok : checkHereWit certSigmaS1Tbl st_34 0 [F] h662 = true := rfl
private def h664 : HereWit := (DF 0)
private theorem h664_ok : checkHereWit certSigmaS1Tbl st_34 0 [F,F] h664 = true := rfl
private def t665 : ShortTree := PF
private theorem t665_ok : checkShortTree certSigmaS1Tbl st_34 0 T [F,F,F] t665 = true := rfl
private def h667 : HereWit := (DF 0)
private theorem h667_ok : checkHereWit certSigmaS1Tbl st_34 0 [F,F,T] h667 = true := rfl
private def t668 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (HS (SW 241 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (HS (SW 259 1 2 0 0 [0,2,3,4,5,1,6]))))) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) PF)))
private theorem t668_ok : checkShortTree certSigmaS1Tbl st_34 0 T [F,F,T,F] t668 = true := rfl
private def t669 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (PL 0 0))) PF) PF)) PF) PF)
private theorem t669_ok : checkShortTree certSigmaS1Tbl st_34 0 T [F,F,T,T] t669 = true := rfl
private def t666 : ShortTree := SN (some h667) t668 t669
private theorem t666_ok : checkShortTree certSigmaS1Tbl st_34 0 T [F,F,T] t666 = true := checkShortTree_node_of h667_ok t668_ok t669_ok
private def t663 : ShortTree := SN (some h664) t665 t666
private theorem t663_ok : checkShortTree certSigmaS1Tbl st_34 0 T [F,F] t663 = true := checkShortTree_node_of h664_ok t665_ok t666_ok
private def t670 : ShortTree := (PL 0 0)
private theorem t670_ok : checkShortTree certSigmaS1Tbl st_34 0 T [F,T] t670 = true := rfl
private def t661 : ShortTree := SN (some h662) t663 t670
private theorem t661_ok : checkShortTree certSigmaS1Tbl st_34 0 T [F] t661 = true := checkShortTree_node_of h662_ok t663_ok t670_ok
private def t671 : ShortTree := (PL 0 0)
private theorem t671_ok : checkShortTree certSigmaS1Tbl st_34 0 T [T] t671 = true := rfl
private def t660 : ShortTree := SN none t661 t671
private theorem t660_ok : checkShortTree certSigmaS1Tbl st_34 0 T [] t660 = true := checkShortTree_node_of rfl t661_ok t671_ok
private theorem st_34_ok : ∃ st mv, certSigmaS1Tbl.get 34 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_34) (mv := MF 0 T (LS (SW 273 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t660) rfl (checkSigmaMove_freeze_of rfl rfl t660_ok)

private def st_35 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F])] 0)
private def h674 : HereWit := (DF 0)
private theorem h674_ok : checkHereWit certSigmaS1Tbl st_35 0 [F] h674 = true := rfl
private def t675 : ShortTree := (PL 0 0)
private theorem t675_ok : checkShortTree certSigmaS1Tbl st_35 0 T [F,F] t675 = true := rfl
private def h677 : HereWit := (DF 0)
private theorem h677_ok : checkHereWit certSigmaS1Tbl st_35 0 [F,T] h677 = true := rfl
private def t678 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (HS (SW 275 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 276 1 2 0 0 [2,0,4,3,5,6,1]))) (SL (DF 0)) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF) PF))) PF) PF)))
private theorem t678_ok : checkShortTree certSigmaS1Tbl st_35 0 T [F,T,F] t678 = true := rfl
private def t679 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (PL 0 0))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t679_ok : checkShortTree certSigmaS1Tbl st_35 0 T [F,T,T] t679 = true := rfl
private def t676 : ShortTree := SN (some h677) t678 t679
private theorem t676_ok : checkShortTree certSigmaS1Tbl st_35 0 T [F,T] t676 = true := checkShortTree_node_of h677_ok t678_ok t679_ok
private def t673 : ShortTree := SN (some h674) t675 t676
private theorem t673_ok : checkShortTree certSigmaS1Tbl st_35 0 T [F] t673 = true := checkShortTree_node_of h674_ok t675_ok t676_ok
private def t680 : ShortTree := (PL 0 0)
private theorem t680_ok : checkShortTree certSigmaS1Tbl st_35 0 T [T] t680 = true := rfl
private def t672 : ShortTree := SN none t673 t680
private theorem t672_ok : checkShortTree certSigmaS1Tbl st_35 0 T [] t672 = true := checkShortTree_node_of rfl t673_ok t680_ok
private theorem st_35_ok : ∃ st mv, certSigmaS1Tbl.get 35 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_35) (mv := MF 0 T (LS (SW 274 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t672) rfl (checkSigmaMove_freeze_of rfl rfl t672_ok)

private def st_36 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F] [F,F,T,T,F,F,T,F,F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,T,F,F,T,F,F] [F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,T,F,F,T,F,F] [F,F,T,T,F,F,T,F,F])] 0)
private def t682 : ShortTree := (PL 0 0)
private theorem t682_ok : checkShortTree certSigmaS1Tbl st_36 0 T [F] t682 = true := rfl
private def h684 : HereWit := (DF 0)
private theorem h684_ok : checkHereWit certSigmaS1Tbl st_36 0 [T] h684 = true := rfl
private def h686 : HereWit := (DF 0)
private theorem h686_ok : checkHereWit certSigmaS1Tbl st_36 0 [T,F] h686 = true := rfl
private def t687 : ShortTree := (PL 0 0)
private theorem t687_ok : checkShortTree certSigmaS1Tbl st_36 0 T [T,F,F] t687 = true := rfl
private def h689 : HereWit := (DF 0)
private theorem h689_ok : checkHereWit certSigmaS1Tbl st_36 0 [T,F,T] h689 = true := rfl
private def t690 : ShortTree := PF
private theorem t690_ok : checkShortTree certSigmaS1Tbl st_36 0 T [T,F,T,F] t690 = true := rfl
private def t691 : ShortTree := (SN (some (HS (SW 278 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 279 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SL (DF 0)) PF)) PF) PF))) PF) PF)
private theorem t691_ok : checkShortTree certSigmaS1Tbl st_36 0 T [T,F,T,T] t691 = true := rfl
private def t688 : ShortTree := SN (some h689) t690 t691
private theorem t688_ok : checkShortTree certSigmaS1Tbl st_36 0 T [T,F,T] t688 = true := checkShortTree_node_of h689_ok t690_ok t691_ok
private def t685 : ShortTree := SN (some h686) t687 t688
private theorem t685_ok : checkShortTree certSigmaS1Tbl st_36 0 T [T,F] t685 = true := checkShortTree_node_of h686_ok t687_ok t688_ok
private def t692 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t692_ok : checkShortTree certSigmaS1Tbl st_36 0 T [T,T] t692 = true := rfl
private def t683 : ShortTree := SN (some h684) t685 t692
private theorem t683_ok : checkShortTree certSigmaS1Tbl st_36 0 T [T] t683 = true := checkShortTree_node_of h684_ok t685_ok t692_ok
private def t681 : ShortTree := SN none t682 t683
private theorem t681_ok : checkShortTree certSigmaS1Tbl st_36 0 T [] t681 = true := checkShortTree_node_of rfl t682_ok t683_ok
private theorem st_36_ok : ∃ st mv, certSigmaS1Tbl.get 36 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_36) (mv := MF 0 T (LS (SW 277 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t681) rfl (checkSigmaMove_freeze_of rfl rfl t681_ok)

private def st_37 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T] [F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,T,F,F,T,F,F,T] [F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,T,F,F,T,F,F,T] [F,F,T,T,F,F,T,F,F,T])] 0)
private def t694 : ShortTree := (PR 0 0)
private theorem t694_ok : checkShortTree certSigmaS1Tbl st_37 0 F [F] t694 = true := rfl
private def h696 : HereWit := (DF 0)
private theorem h696_ok : checkHereWit certSigmaS1Tbl st_37 0 [T] h696 = true := rfl
private def t697 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF))) (PR 0 0)) PF))) (PR 0 0))
private theorem t697_ok : checkShortTree certSigmaS1Tbl st_37 0 F [F,T] t697 = true := rfl
private def h699 : HereWit := (DF 0)
private theorem h699_ok : checkHereWit certSigmaS1Tbl st_37 0 [T,T] h699 = true := rfl
private def h701 : HereWit := (HS (SW 281 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h701_ok : checkHereWit certSigmaS1Tbl st_37 0 [F,T,T] h701 = true := rfl
private def t702 : ShortTree := (PR 0 0)
private theorem t702_ok : checkShortTree certSigmaS1Tbl st_37 0 F [F,F,T,T] t702 = true := rfl
private def t703 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF))) PF) (SN (some (DF 0)) (SN (some (HS (SW 282 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF))) PF) PF)
private theorem t703_ok : checkShortTree certSigmaS1Tbl st_37 0 F [T,F,T,T] t703 = true := rfl
private def t700 : ShortTree := SN (some h701) t702 t703
private theorem t700_ok : checkShortTree certSigmaS1Tbl st_37 0 F [F,T,T] t700 = true := checkShortTree_node_of h701_ok t702_ok t703_ok
private def t704 : ShortTree := PF
private theorem t704_ok : checkShortTree certSigmaS1Tbl st_37 0 F [T,T,T] t704 = true := rfl
private def t698 : ShortTree := SN (some h699) t700 t704
private theorem t698_ok : checkShortTree certSigmaS1Tbl st_37 0 F [T,T] t698 = true := checkShortTree_node_of h699_ok t700_ok t704_ok
private def t695 : ShortTree := SN (some h696) t697 t698
private theorem t695_ok : checkShortTree certSigmaS1Tbl st_37 0 F [T] t695 = true := checkShortTree_node_of h696_ok t697_ok t698_ok
private def t693 : ShortTree := SN none t694 t695
private theorem t693_ok : checkShortTree certSigmaS1Tbl st_37 0 F [] t693 = true := checkShortTree_node_of rfl t694_ok t695_ok
private theorem st_37_ok : ∃ st mv, certSigmaS1Tbl.get 37 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_37) (mv := MF 0 F (LS (SW 280 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t693) rfl (checkSigmaMove_freeze_of rfl rfl t693_ok)

private def st_38 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F] [F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F] [F,F,T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,T,F,F,T,F,F,T,F] [F,F,T,T,F,F,T,F,F,T,F])] 0)
private def t706 : ShortTree := (PL 0 0)
private theorem t706_ok : checkShortTree certSigmaS1Tbl st_38 0 T [F] t706 = true := rfl
private def h708 : HereWit := (DF 0)
private theorem h708_ok : checkHereWit certSigmaS1Tbl st_38 0 [T] h708 = true := rfl
private def t709 : ShortTree := (PL 0 0)
private theorem t709_ok : checkShortTree certSigmaS1Tbl st_38 0 T [T,F] t709 = true := rfl
private def h711 : HereWit := (DF 0)
private theorem h711_ok : checkHereWit certSigmaS1Tbl st_38 0 [T,T] h711 = true := rfl
private def h713 : HereWit := (DF 0)
private theorem h713_ok : checkHereWit certSigmaS1Tbl st_38 0 [T,T,F] h713 = true := rfl
private def h715 : HereWit := (DF 0)
private theorem h715_ok : checkHereWit certSigmaS1Tbl st_38 0 [T,T,F,F] h715 = true := rfl
private def t716 : ShortTree := PF
private theorem t716_ok : checkShortTree certSigmaS1Tbl st_38 0 T [T,T,F,F,F] t716 = true := rfl
private def t717 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (HS (SW 284 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF))
private theorem t717_ok : checkShortTree certSigmaS1Tbl st_38 0 T [T,T,F,F,T] t717 = true := rfl
private def t714 : ShortTree := SN (some h715) t716 t717
private theorem t714_ok : checkShortTree certSigmaS1Tbl st_38 0 T [T,T,F,F] t714 = true := checkShortTree_node_of h715_ok t716_ok t717_ok
private def t718 : ShortTree := PF
private theorem t718_ok : checkShortTree certSigmaS1Tbl st_38 0 T [T,T,F,T] t718 = true := rfl
private def t712 : ShortTree := SN (some h713) t714 t718
private theorem t712_ok : checkShortTree certSigmaS1Tbl st_38 0 T [T,T,F] t712 = true := checkShortTree_node_of h713_ok t714_ok t718_ok
private def t719 : ShortTree := PF
private theorem t719_ok : checkShortTree certSigmaS1Tbl st_38 0 T [T,T,T] t719 = true := rfl
private def t710 : ShortTree := SN (some h711) t712 t719
private theorem t710_ok : checkShortTree certSigmaS1Tbl st_38 0 T [T,T] t710 = true := checkShortTree_node_of h711_ok t712_ok t719_ok
private def t707 : ShortTree := SN (some h708) t709 t710
private theorem t707_ok : checkShortTree certSigmaS1Tbl st_38 0 T [T] t707 = true := checkShortTree_node_of h708_ok t709_ok t710_ok
private def t705 : ShortTree := SN none t706 t707
private theorem t705_ok : checkShortTree certSigmaS1Tbl st_38 0 T [] t705 = true := checkShortTree_node_of rfl t706_ok t707_ok
private theorem st_38_ok : ∃ st mv, certSigmaS1Tbl.get 38 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_38) (mv := MF 0 T (LS (SW 283 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t705) rfl (checkSigmaMove_freeze_of rfl rfl t705_ok)

private def st_39 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T] [F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T] [F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,F,T,T,F,F,T,F,F,T,F,T] [F,F,T,T,F,F,T,F,F,T,F,T])] 0)
private def t721 : ShortTree := (PL 0 0)
private theorem t721_ok : checkShortTree certSigmaS1Tbl st_39 0 T [F] t721 = true := rfl
private def h723 : HereWit := (DF 0)
private theorem h723_ok : checkHereWit certSigmaS1Tbl st_39 0 [T] h723 = true := rfl
private def h725 : HereWit := (DF 0)
private theorem h725_ok : checkHereWit certSigmaS1Tbl st_39 0 [T,F] h725 = true := rfl
private def h727 : HereWit := (DF 0)
private theorem h727_ok : checkHereWit certSigmaS1Tbl st_39 0 [T,F,F] h727 = true := rfl
private def t728 : ShortTree := PF
private theorem t728_ok : checkShortTree certSigmaS1Tbl st_39 0 T [T,F,F,F] t728 = true := rfl
private def h730 : HereWit := (DF 0)
private theorem h730_ok : checkHereWit certSigmaS1Tbl st_39 0 [T,F,F,T] h730 = true := rfl
private def t731 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (HS (SW 286 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t731_ok : checkShortTree certSigmaS1Tbl st_39 0 T [T,F,F,T,F] t731 = true := rfl
private def t732 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SL (DF 0)))) PF) PF)) PF) PF)
private theorem t732_ok : checkShortTree certSigmaS1Tbl st_39 0 T [T,F,F,T,T] t732 = true := rfl
private def t729 : ShortTree := SN (some h730) t731 t732
private theorem t729_ok : checkShortTree certSigmaS1Tbl st_39 0 T [T,F,F,T] t729 = true := checkShortTree_node_of h730_ok t731_ok t732_ok
private def t726 : ShortTree := SN (some h727) t728 t729
private theorem t726_ok : checkShortTree certSigmaS1Tbl st_39 0 T [T,F,F] t726 = true := checkShortTree_node_of h727_ok t728_ok t729_ok
private def t733 : ShortTree := (PL 0 0)
private theorem t733_ok : checkShortTree certSigmaS1Tbl st_39 0 T [T,F,T] t733 = true := rfl
private def t724 : ShortTree := SN (some h725) t726 t733
private theorem t724_ok : checkShortTree certSigmaS1Tbl st_39 0 T [T,F] t724 = true := checkShortTree_node_of h725_ok t726_ok t733_ok
private def t734 : ShortTree := (PL 0 0)
private theorem t734_ok : checkShortTree certSigmaS1Tbl st_39 0 T [T,T] t734 = true := rfl
private def t722 : ShortTree := SN (some h723) t724 t734
private theorem t722_ok : checkShortTree certSigmaS1Tbl st_39 0 T [T] t722 = true := checkShortTree_node_of h723_ok t724_ok t734_ok
private def t720 : ShortTree := SN none t721 t722
private theorem t720_ok : checkShortTree certSigmaS1Tbl st_39 0 T [] t720 = true := checkShortTree_node_of rfl t721_ok t722_ok
private theorem st_39_ok : ∃ st mv, certSigmaS1Tbl.get 39 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_39) (mv := MF 0 T (LS (SW 285 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t720) rfl (checkSigmaMove_freeze_of rfl rfl t720_ok)

private def sl6 : List SigmaMove := [
  (MF 0 T (LS (SW 287 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)) (PL 0 0)))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS1Tbl 40 sl6 = true := rfl

private def sl7 : List SigmaMove := [
  (MF 0 T (LS (SW 288 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS1Tbl 41 sl7 = true := rfl

private def st_42 : SState := (SS [(SF [0] [] [F,T] [F,T]),(SF [0,0] [[F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T] [F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T] [F,T])] 0)
private def h737 : HereWit := (HS (SW 186 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h737_ok : checkHereWit certSigmaS1Tbl st_42 0 [F] h737 = true := rfl
private def t738 : ShortTree := (PR 0 0)
private theorem t738_ok : checkShortTree certSigmaS1Tbl st_42 0 F [F,F] t738 = true := rfl
private def h740 : HereWit := (HS (SW 290 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h740_ok : checkHereWit certSigmaS1Tbl st_42 0 [T,F] h740 = true := rfl
private def t741 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 291 1 2 0 0 [2,0,4,3,5,6,1]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF) (SN (some (DF 0)) (SN (some (HS (SW 292 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SL (DF 0))) PF))) (PR 0 0)) PF))) PF)
private theorem t741_ok : checkShortTree certSigmaS1Tbl st_42 0 F [F,T,F] t741 = true := rfl
private def h743 : HereWit := (DF 0)
private theorem h743_ok : checkHereWit certSigmaS1Tbl st_42 0 [T,T,F] h743 = true := rfl
private def h745 : HereWit := (HS (SW 293 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h745_ok : checkHereWit certSigmaS1Tbl st_42 0 [F,T,T,F] h745 = true := rfl
private def t746 : ShortTree := (SN (some (HS (SW 269 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 262 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SL (DF 1))) PF) PF)) PF)))
private theorem t746_ok : checkShortTree certSigmaS1Tbl st_42 0 F [F,F,T,T,F] t746 = true := rfl
private def t747 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SL (DF 0)))) PF) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF))) PF) PF)
private theorem t747_ok : checkShortTree certSigmaS1Tbl st_42 0 F [T,F,T,T,F] t747 = true := rfl
private def t744 : ShortTree := SN (some h745) t746 t747
private theorem t744_ok : checkShortTree certSigmaS1Tbl st_42 0 F [F,T,T,F] t744 = true := checkShortTree_node_of h745_ok t746_ok t747_ok
private def t748 : ShortTree := PF
private theorem t748_ok : checkShortTree certSigmaS1Tbl st_42 0 F [T,T,T,F] t748 = true := rfl
private def t742 : ShortTree := SN (some h743) t744 t748
private theorem t742_ok : checkShortTree certSigmaS1Tbl st_42 0 F [T,T,F] t742 = true := checkShortTree_node_of h743_ok t744_ok t748_ok
private def t739 : ShortTree := SN (some h740) t741 t742
private theorem t739_ok : checkShortTree certSigmaS1Tbl st_42 0 F [T,F] t739 = true := checkShortTree_node_of h740_ok t741_ok t742_ok
private def t736 : ShortTree := SN (some h737) t738 t739
private theorem t736_ok : checkShortTree certSigmaS1Tbl st_42 0 F [F] t736 = true := checkShortTree_node_of h737_ok t738_ok t739_ok
private def h750 : HereWit := (DF 0)
private theorem h750_ok : checkHereWit certSigmaS1Tbl st_42 0 [T] h750 = true := rfl
private def h752 : HereWit := (DF 0)
private theorem h752_ok : checkHereWit certSigmaS1Tbl st_42 0 [F,T] h752 = true := rfl
private def h754 : HereWit := (DF 1)
private theorem h754_ok : checkHereWit certSigmaS1Tbl st_42 0 [F,F,T] h754 = true := rfl
private def t755 : ShortTree := PF
private theorem t755_ok : checkShortTree certSigmaS1Tbl st_42 0 F [F,F,F,T] t755 = true := rfl
private def h757 : HereWit := (HS (SW 294 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h757_ok : checkHereWit certSigmaS1Tbl st_42 0 [T,F,F,T] h757 = true := rfl
private def t758 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (HS (SW 295 1 2 0 0 [2,0,4,3,5,6,1]))) (SL (DF 0)) (SL (DF 0)))) PF) PF))) PF)
private theorem t758_ok : checkShortTree certSigmaS1Tbl st_42 0 F [F,T,F,F,T] t758 = true := rfl
private def t759 : ShortTree := (SN (some (DF 0)) (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (PR 0 0))) PF) PF)) PF)
private theorem t759_ok : checkShortTree certSigmaS1Tbl st_42 0 F [T,T,F,F,T] t759 = true := rfl
private def t756 : ShortTree := SN (some h757) t758 t759
private theorem t756_ok : checkShortTree certSigmaS1Tbl st_42 0 F [T,F,F,T] t756 = true := checkShortTree_node_of h757_ok t758_ok t759_ok
private def t753 : ShortTree := SN (some h754) t755 t756
private theorem t753_ok : checkShortTree certSigmaS1Tbl st_42 0 F [F,F,T] t753 = true := checkShortTree_node_of h754_ok t755_ok t756_ok
private def t760 : ShortTree := (PR 0 0)
private theorem t760_ok : checkShortTree certSigmaS1Tbl st_42 0 F [T,F,T] t760 = true := rfl
private def t751 : ShortTree := SN (some h752) t753 t760
private theorem t751_ok : checkShortTree certSigmaS1Tbl st_42 0 F [F,T] t751 = true := checkShortTree_node_of h752_ok t753_ok t760_ok
private def t761 : ShortTree := (PR 0 0)
private theorem t761_ok : checkShortTree certSigmaS1Tbl st_42 0 F [T,T] t761 = true := rfl
private def t749 : ShortTree := SN (some h750) t751 t761
private theorem t749_ok : checkShortTree certSigmaS1Tbl st_42 0 F [T] t749 = true := checkShortTree_node_of h750_ok t751_ok t761_ok
private def t735 : ShortTree := SN none t736 t749
private theorem t735_ok : checkShortTree certSigmaS1Tbl st_42 0 F [] t735 = true := checkShortTree_node_of rfl t736_ok t749_ok
private theorem st_42_ok : ∃ st mv, certSigmaS1Tbl.get 42 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_42) (mv := MF 0 F (LS (SW 289 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t735) rfl (checkSigmaMove_freeze_of rfl rfl t735_ok)

private def st_43 : SState := (SS [(SF [0] [] [F,T,F] [F,T,F]),(SF [0,0] [[F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F] [F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F] [F,T,F])] 0)
private def h764 : HereWit := (DF 0)
private theorem h764_ok : checkHereWit certSigmaS1Tbl st_43 0 [F] h764 = true := rfl
private def t765 : ShortTree := (PR 0 0)
private theorem t765_ok : checkShortTree certSigmaS1Tbl st_43 0 F [F,F] t765 = true := rfl
private def h767 : HereWit := (DF 0)
private theorem h767_ok : checkHereWit certSigmaS1Tbl st_43 0 [T,F] h767 = true := rfl
private def t768 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) (SN (some (HS (SW 297 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) PF (SL (DF 0))) PF))) (PR 0 0)) PF))) PF)
private theorem t768_ok : checkShortTree certSigmaS1Tbl st_43 0 F [F,T,F] t768 = true := rfl
private def h770 : HereWit := (HS (SW 298 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h770_ok : checkHereWit certSigmaS1Tbl st_43 0 [T,T,F] h770 = true := rfl
private def h772 : HereWit := (HS (SW 299 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h772_ok : checkHereWit certSigmaS1Tbl st_43 0 [F,T,T,F] h772 = true := rfl
private def t773 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 300 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF)))
private theorem t773_ok : checkShortTree certSigmaS1Tbl st_43 0 F [F,F,T,T,F] t773 = true := rfl
private def t774 : ShortTree := (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) PF) (PR 0 0))) PF) PF)
private theorem t774_ok : checkShortTree certSigmaS1Tbl st_43 0 F [T,F,T,T,F] t774 = true := rfl
private def t771 : ShortTree := SN (some h772) t773 t774
private theorem t771_ok : checkShortTree certSigmaS1Tbl st_43 0 F [F,T,T,F] t771 = true := checkShortTree_node_of h772_ok t773_ok t774_ok
private def t775 : ShortTree := PF
private theorem t775_ok : checkShortTree certSigmaS1Tbl st_43 0 F [T,T,T,F] t775 = true := rfl
private def t769 : ShortTree := SN (some h770) t771 t775
private theorem t769_ok : checkShortTree certSigmaS1Tbl st_43 0 F [T,T,F] t769 = true := checkShortTree_node_of h770_ok t771_ok t775_ok
private def t766 : ShortTree := SN (some h767) t768 t769
private theorem t766_ok : checkShortTree certSigmaS1Tbl st_43 0 F [T,F] t766 = true := checkShortTree_node_of h767_ok t768_ok t769_ok
private def t763 : ShortTree := SN (some h764) t765 t766
private theorem t763_ok : checkShortTree certSigmaS1Tbl st_43 0 F [F] t763 = true := checkShortTree_node_of h764_ok t765_ok t766_ok
private def t776 : ShortTree := (PR 0 0)
private theorem t776_ok : checkShortTree certSigmaS1Tbl st_43 0 F [T] t776 = true := rfl
private def t762 : ShortTree := SN none t763 t776
private theorem t762_ok : checkShortTree certSigmaS1Tbl st_43 0 F [] t762 = true := checkShortTree_node_of rfl t763_ok t776_ok
private theorem st_43_ok : ∃ st mv, certSigmaS1Tbl.get 43 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_43) (mv := MF 0 F (LS (SW 296 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t762) rfl (checkSigmaMove_freeze_of rfl rfl t762_ok)

private def st_44 : SState := (SS [(SF [0] [] [F,T,F,F] [F,T,F,F]),(SF [0,0] [[F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,F] [F,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,F] [F,T,F,F])] 0)
private def h779 : HereWit := (DF 0)
private theorem h779_ok : checkHereWit certSigmaS1Tbl st_44 0 [F] h779 = true := rfl
private def t780 : ShortTree := (PR 0 0)
private theorem t780_ok : checkShortTree certSigmaS1Tbl st_44 0 F [F,F] t780 = true := rfl
private def h782 : HereWit := (DF 0)
private theorem h782_ok : checkHereWit certSigmaS1Tbl st_44 0 [T,F] h782 = true := rfl
private def t783 : ShortTree := (PR 0 0)
private theorem t783_ok : checkShortTree certSigmaS1Tbl st_44 0 F [F,T,F] t783 = true := rfl
private def h785 : HereWit := (HS (SW 302 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h785_ok : checkHereWit certSigmaS1Tbl st_44 0 [T,T,F] h785 = true := rfl
private def t786 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 303 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF))) (PR 0 0))
private theorem t786_ok : checkShortTree certSigmaS1Tbl st_44 0 F [F,T,T,F] t786 = true := rfl
private def t787 : ShortTree := PF
private theorem t787_ok : checkShortTree certSigmaS1Tbl st_44 0 F [T,T,T,F] t787 = true := rfl
private def t784 : ShortTree := SN (some h785) t786 t787
private theorem t784_ok : checkShortTree certSigmaS1Tbl st_44 0 F [T,T,F] t784 = true := checkShortTree_node_of h785_ok t786_ok t787_ok
private def t781 : ShortTree := SN (some h782) t783 t784
private theorem t781_ok : checkShortTree certSigmaS1Tbl st_44 0 F [T,F] t781 = true := checkShortTree_node_of h782_ok t783_ok t784_ok
private def t778 : ShortTree := SN (some h779) t780 t781
private theorem t778_ok : checkShortTree certSigmaS1Tbl st_44 0 F [F] t778 = true := checkShortTree_node_of h779_ok t780_ok t781_ok
private def t788 : ShortTree := (PR 0 0)
private theorem t788_ok : checkShortTree certSigmaS1Tbl st_44 0 F [T] t788 = true := rfl
private def t777 : ShortTree := SN none t778 t788
private theorem t777_ok : checkShortTree certSigmaS1Tbl st_44 0 F [] t777 = true := checkShortTree_node_of rfl t778_ok t788_ok
private theorem st_44_ok : ∃ st mv, certSigmaS1Tbl.get 44 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_44) (mv := MF 0 F (LS (SW 301 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t777) rfl (checkSigmaMove_freeze_of rfl rfl t777_ok)

private def st_45 : SState := (SS [(SF [0] [] [F,T,F,F,T] [F,T,F,F,T]),(SF [0,0] [[F,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,F,T] [F,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,F,T] [F,T,F,F,T])] 0)
private def h791 : HereWit := (DF 0)
private theorem h791_ok : checkHereWit certSigmaS1Tbl st_45 0 [F] h791 = true := rfl
private def t792 : ShortTree := (PR 0 0)
private theorem t792_ok : checkShortTree certSigmaS1Tbl st_45 0 F [F,F] t792 = true := rfl
private def h794 : HereWit := (HS (SW 305 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h794_ok : checkHereWit certSigmaS1Tbl st_45 0 [T,F] h794 = true := rfl
private def t795 : ShortTree := (PR 0 0)
private theorem t795_ok : checkShortTree certSigmaS1Tbl st_45 0 F [F,T,F] t795 = true := rfl
private def h797 : HereWit := (DF 0)
private theorem h797_ok : checkHereWit certSigmaS1Tbl st_45 0 [T,T,F] h797 = true := rfl
private def t798 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) (SN (some (DF 0)) (SN (some (HS (SW 306 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF))) (PR 0 0))
private theorem t798_ok : checkShortTree certSigmaS1Tbl st_45 0 F [F,T,T,F] t798 = true := rfl
private def t799 : ShortTree := PF
private theorem t799_ok : checkShortTree certSigmaS1Tbl st_45 0 F [T,T,T,F] t799 = true := rfl
private def t796 : ShortTree := SN (some h797) t798 t799
private theorem t796_ok : checkShortTree certSigmaS1Tbl st_45 0 F [T,T,F] t796 = true := checkShortTree_node_of h797_ok t798_ok t799_ok
private def t793 : ShortTree := SN (some h794) t795 t796
private theorem t793_ok : checkShortTree certSigmaS1Tbl st_45 0 F [T,F] t793 = true := checkShortTree_node_of h794_ok t795_ok t796_ok
private def t790 : ShortTree := SN (some h791) t792 t793
private theorem t790_ok : checkShortTree certSigmaS1Tbl st_45 0 F [F] t790 = true := checkShortTree_node_of h791_ok t792_ok t793_ok
private def t800 : ShortTree := (PR 0 0)
private theorem t800_ok : checkShortTree certSigmaS1Tbl st_45 0 F [T] t800 = true := rfl
private def t789 : ShortTree := SN none t790 t800
private theorem t789_ok : checkShortTree certSigmaS1Tbl st_45 0 F [] t789 = true := checkShortTree_node_of rfl t790_ok t800_ok
private theorem st_45_ok : ∃ st mv, certSigmaS1Tbl.get 45 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_45) (mv := MF 0 F (LS (SW 304 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t789) rfl (checkSigmaMove_freeze_of rfl rfl t789_ok)

private def st_46 : SState := (SS [(SF [0] [] [F,T,F,F,T,F] [F,T,F,F,T,F]),(SF [0,0] [[F,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,F,T,F] [F,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,F,T,F] [F,T,F,F,T,F])] 0)
private def h803 : HereWit := (DF 0)
private theorem h803_ok : checkHereWit certSigmaS1Tbl st_46 0 [F] h803 = true := rfl
private def t804 : ShortTree := (PR 0 0)
private theorem t804_ok : checkShortTree certSigmaS1Tbl st_46 0 F [F,F] t804 = true := rfl
private def h806 : HereWit := (DF 0)
private theorem h806_ok : checkHereWit certSigmaS1Tbl st_46 0 [T,F] h806 = true := rfl
private def t807 : ShortTree := (PR 0 0)
private theorem t807_ok : checkShortTree certSigmaS1Tbl st_46 0 F [F,T,F] t807 = true := rfl
private def t808 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF))) (PR 0 0)) PF)
private theorem t808_ok : checkShortTree certSigmaS1Tbl st_46 0 F [T,T,F] t808 = true := rfl
private def t805 : ShortTree := SN (some h806) t807 t808
private theorem t805_ok : checkShortTree certSigmaS1Tbl st_46 0 F [T,F] t805 = true := checkShortTree_node_of h806_ok t807_ok t808_ok
private def t802 : ShortTree := SN (some h803) t804 t805
private theorem t802_ok : checkShortTree certSigmaS1Tbl st_46 0 F [F] t802 = true := checkShortTree_node_of h803_ok t804_ok t805_ok
private def t809 : ShortTree := (PR 0 0)
private theorem t809_ok : checkShortTree certSigmaS1Tbl st_46 0 F [T] t809 = true := rfl
private def t801 : ShortTree := SN none t802 t809
private theorem t801_ok : checkShortTree certSigmaS1Tbl st_46 0 F [] t801 = true := checkShortTree_node_of rfl t802_ok t809_ok
private theorem st_46_ok : ∃ st mv, certSigmaS1Tbl.get 46 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_46) (mv := MF 0 F (LS (SW 307 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t801) rfl (checkSigmaMove_freeze_of rfl rfl t801_ok)

private def st_47 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,F,T,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,F,T,F,T] [F,T,F,F,T,F,T])] 0)
private def h812 : HereWit := (DF 0)
private theorem h812_ok : checkHereWit certSigmaS1Tbl st_47 0 [F] h812 = true := rfl
private def t813 : ShortTree := (PR 0 0)
private theorem t813_ok : checkShortTree certSigmaS1Tbl st_47 0 F [F,F] t813 = true := rfl
private def h815 : HereWit := (DF 0)
private theorem h815_ok : checkHereWit certSigmaS1Tbl st_47 0 [T,F] h815 = true := rfl
private def t816 : ShortTree := (PR 0 0)
private theorem t816_ok : checkShortTree certSigmaS1Tbl st_47 0 F [F,T,F] t816 = true := rfl
private def h818 : HereWit := (DF 0)
private theorem h818_ok : checkHereWit certSigmaS1Tbl st_47 0 [T,T,F] h818 = true := rfl
private def t819 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 309 1 2 0 0 [2,0,4,3,5,6,1])))) PF) PF)) PF))) (PR 0 0))
private theorem t819_ok : checkShortTree certSigmaS1Tbl st_47 0 F [F,T,T,F] t819 = true := rfl
private def t820 : ShortTree := PF
private theorem t820_ok : checkShortTree certSigmaS1Tbl st_47 0 F [T,T,T,F] t820 = true := rfl
private def t817 : ShortTree := SN (some h818) t819 t820
private theorem t817_ok : checkShortTree certSigmaS1Tbl st_47 0 F [T,T,F] t817 = true := checkShortTree_node_of h818_ok t819_ok t820_ok
private def t814 : ShortTree := SN (some h815) t816 t817
private theorem t814_ok : checkShortTree certSigmaS1Tbl st_47 0 F [T,F] t814 = true := checkShortTree_node_of h815_ok t816_ok t817_ok
private def t811 : ShortTree := SN (some h812) t813 t814
private theorem t811_ok : checkShortTree certSigmaS1Tbl st_47 0 F [F] t811 = true := checkShortTree_node_of h812_ok t813_ok t814_ok
private def t821 : ShortTree := (PR 0 0)
private theorem t821_ok : checkShortTree certSigmaS1Tbl st_47 0 F [T] t821 = true := rfl
private def t810 : ShortTree := SN none t811 t821
private theorem t810_ok : checkShortTree certSigmaS1Tbl st_47 0 F [] t810 = true := checkShortTree_node_of rfl t811_ok t821_ok
private theorem st_47_ok : ∃ st mv, certSigmaS1Tbl.get 47 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_47) (mv := MF 0 F (LS (SW 308 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t810) rfl (checkSigmaMove_freeze_of rfl rfl t810_ok)

private def st_48 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T,T] [F,T,F,F,T,F,T,T]),(SF [0,0] [[F,T,F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,F,T,F,T,T] [F,T,F,F,T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,F,T,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,F,T,F,T,T] [F,T,F,F,T,F,T,T])] 0)
private def h824 : HereWit := (DF 0)
private theorem h824_ok : checkHereWit certSigmaS1Tbl st_48 0 [F] h824 = true := rfl
private def t825 : ShortTree := (PR 0 0)
private theorem t825_ok : checkShortTree certSigmaS1Tbl st_48 0 F [F,F] t825 = true := rfl
private def h827 : HereWit := (DF 0)
private theorem h827_ok : checkHereWit certSigmaS1Tbl st_48 0 [T,F] h827 = true := rfl
private def t828 : ShortTree := (PR 0 0)
private theorem t828_ok : checkShortTree certSigmaS1Tbl st_48 0 F [F,T,F] t828 = true := rfl
private def h830 : HereWit := (DF 0)
private theorem h830_ok : checkHereWit certSigmaS1Tbl st_48 0 [T,T,F] h830 = true := rfl
private def t831 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 1)) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 263 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SL (DF 0))) PF) PF)) PF))) (PR 0 0))
private theorem t831_ok : checkShortTree certSigmaS1Tbl st_48 0 F [F,T,T,F] t831 = true := rfl
private def t832 : ShortTree := PF
private theorem t832_ok : checkShortTree certSigmaS1Tbl st_48 0 F [T,T,T,F] t832 = true := rfl
private def t829 : ShortTree := SN (some h830) t831 t832
private theorem t829_ok : checkShortTree certSigmaS1Tbl st_48 0 F [T,T,F] t829 = true := checkShortTree_node_of h830_ok t831_ok t832_ok
private def t826 : ShortTree := SN (some h827) t828 t829
private theorem t826_ok : checkShortTree certSigmaS1Tbl st_48 0 F [T,F] t826 = true := checkShortTree_node_of h827_ok t828_ok t829_ok
private def t823 : ShortTree := SN (some h824) t825 t826
private theorem t823_ok : checkShortTree certSigmaS1Tbl st_48 0 F [F] t823 = true := checkShortTree_node_of h824_ok t825_ok t826_ok
private def t833 : ShortTree := (PR 0 0)
private theorem t833_ok : checkShortTree certSigmaS1Tbl st_48 0 F [T] t833 = true := rfl
private def t822 : ShortTree := SN none t823 t833
private theorem t822_ok : checkShortTree certSigmaS1Tbl st_48 0 F [] t822 = true := checkShortTree_node_of rfl t823_ok t833_ok
private theorem st_48_ok : ∃ st mv, certSigmaS1Tbl.get 48 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_48) (mv := MF 0 F (LS (SW 310 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t822) rfl (checkSigmaMove_freeze_of rfl rfl t822_ok)

private def st_49 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,F,T,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T,F])] 0)
private def h836 : HereWit := (DF 0)
private theorem h836_ok : checkHereWit certSigmaS1Tbl st_49 0 [F] h836 = true := rfl
private def t837 : ShortTree := (PR 0 0)
private theorem t837_ok : checkShortTree certSigmaS1Tbl st_49 0 F [F,F] t837 = true := rfl
private def h839 : HereWit := (DF 0)
private theorem h839_ok : checkHereWit certSigmaS1Tbl st_49 0 [T,F] h839 = true := rfl
private def t840 : ShortTree := (PR 0 0)
private theorem t840_ok : checkShortTree certSigmaS1Tbl st_49 0 F [F,T,F] t840 = true := rfl
private def h842 : HereWit := (DF 0)
private theorem h842_ok : checkHereWit certSigmaS1Tbl st_49 0 [T,T,F] h842 = true := rfl
private def t843 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SL (DF 0)) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 312 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF))) (PR 0 0))
private theorem t843_ok : checkShortTree certSigmaS1Tbl st_49 0 F [F,T,T,F] t843 = true := rfl
private def t844 : ShortTree := PF
private theorem t844_ok : checkShortTree certSigmaS1Tbl st_49 0 F [T,T,T,F] t844 = true := rfl
private def t841 : ShortTree := SN (some h842) t843 t844
private theorem t841_ok : checkShortTree certSigmaS1Tbl st_49 0 F [T,T,F] t841 = true := checkShortTree_node_of h842_ok t843_ok t844_ok
private def t838 : ShortTree := SN (some h839) t840 t841
private theorem t838_ok : checkShortTree certSigmaS1Tbl st_49 0 F [T,F] t838 = true := checkShortTree_node_of h839_ok t840_ok t841_ok
private def t835 : ShortTree := SN (some h836) t837 t838
private theorem t835_ok : checkShortTree certSigmaS1Tbl st_49 0 F [F] t835 = true := checkShortTree_node_of h836_ok t837_ok t838_ok
private def t845 : ShortTree := (PR 0 0)
private theorem t845_ok : checkShortTree certSigmaS1Tbl st_49 0 F [T] t845 = true := rfl
private def t834 : ShortTree := SN none t835 t845
private theorem t834_ok : checkShortTree certSigmaS1Tbl st_49 0 F [] t834 = true := checkShortTree_node_of rfl t835_ok t845_ok
private theorem st_49_ok : ∃ st mv, certSigmaS1Tbl.get 49 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_49) (mv := MF 0 F (LS (SW 311 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t834) rfl (checkSigmaMove_freeze_of rfl rfl t834_ok)

private def st_50 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,F,T,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,F,T,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F])] 0)
private def h848 : HereWit := (DF 0)
private theorem h848_ok : checkHereWit certSigmaS1Tbl st_50 0 [F] h848 = true := rfl
private def t849 : ShortTree := (PR 0 0)
private theorem t849_ok : checkShortTree certSigmaS1Tbl st_50 0 F [F,F] t849 = true := rfl
private def h851 : HereWit := (DF 0)
private theorem h851_ok : checkHereWit certSigmaS1Tbl st_50 0 [T,F] h851 = true := rfl
private def t852 : ShortTree := (PR 0 0)
private theorem t852_ok : checkShortTree certSigmaS1Tbl st_50 0 F [F,T,F] t852 = true := rfl
private def h854 : HereWit := (DF 0)
private theorem h854_ok : checkHereWit certSigmaS1Tbl st_50 0 [T,T,F] h854 = true := rfl
private def t855 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 314 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF))) (PR 0 0))
private theorem t855_ok : checkShortTree certSigmaS1Tbl st_50 0 F [F,T,T,F] t855 = true := rfl
private def t856 : ShortTree := PF
private theorem t856_ok : checkShortTree certSigmaS1Tbl st_50 0 F [T,T,T,F] t856 = true := rfl
private def t853 : ShortTree := SN (some h854) t855 t856
private theorem t853_ok : checkShortTree certSigmaS1Tbl st_50 0 F [T,T,F] t853 = true := checkShortTree_node_of h854_ok t855_ok t856_ok
private def t850 : ShortTree := SN (some h851) t852 t853
private theorem t850_ok : checkShortTree certSigmaS1Tbl st_50 0 F [T,F] t850 = true := checkShortTree_node_of h851_ok t852_ok t853_ok
private def t847 : ShortTree := SN (some h848) t849 t850
private theorem t847_ok : checkShortTree certSigmaS1Tbl st_50 0 F [F] t847 = true := checkShortTree_node_of h848_ok t849_ok t850_ok
private def t857 : ShortTree := (PR 0 0)
private theorem t857_ok : checkShortTree certSigmaS1Tbl st_50 0 F [T] t857 = true := rfl
private def t846 : ShortTree := SN none t847 t857
private theorem t846_ok : checkShortTree certSigmaS1Tbl st_50 0 F [] t846 = true := checkShortTree_node_of rfl t847_ok t857_ok
private theorem st_50_ok : ∃ st mv, certSigmaS1Tbl.get 50 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_50) (mv := MF 0 F (LS (SW 313 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t846) rfl (checkSigmaMove_freeze_of rfl rfl t846_ok)

private def st_51 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T,T,F,F,T] [F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,F,T,F,T,T,F,F,T] [F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,F,T,F,T,T,F,F,T] [F,T,F,F,T,F,T,T,F,F,T])] 0)
private def h860 : HereWit := (DF 0)
private theorem h860_ok : checkHereWit certSigmaS1Tbl st_51 0 [F] h860 = true := rfl
private def t861 : ShortTree := (PR 0 0)
private theorem t861_ok : checkShortTree certSigmaS1Tbl st_51 0 F [F,F] t861 = true := rfl
private def h863 : HereWit := (DF 0)
private theorem h863_ok : checkHereWit certSigmaS1Tbl st_51 0 [T,F] h863 = true := rfl
private def t864 : ShortTree := (PR 0 0)
private theorem t864_ok : checkShortTree certSigmaS1Tbl st_51 0 F [F,T,F] t864 = true := rfl
private def h866 : HereWit := (DF 0)
private theorem h866_ok : checkHereWit certSigmaS1Tbl st_51 0 [T,T,F] h866 = true := rfl
private def t867 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) (SN (some (DF 0)) (SN (some (HS (SW 316 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF))) (PR 0 0))
private theorem t867_ok : checkShortTree certSigmaS1Tbl st_51 0 F [F,T,T,F] t867 = true := rfl
private def t868 : ShortTree := PF
private theorem t868_ok : checkShortTree certSigmaS1Tbl st_51 0 F [T,T,T,F] t868 = true := rfl
private def t865 : ShortTree := SN (some h866) t867 t868
private theorem t865_ok : checkShortTree certSigmaS1Tbl st_51 0 F [T,T,F] t865 = true := checkShortTree_node_of h866_ok t867_ok t868_ok
private def t862 : ShortTree := SN (some h863) t864 t865
private theorem t862_ok : checkShortTree certSigmaS1Tbl st_51 0 F [T,F] t862 = true := checkShortTree_node_of h863_ok t864_ok t865_ok
private def t859 : ShortTree := SN (some h860) t861 t862
private theorem t859_ok : checkShortTree certSigmaS1Tbl st_51 0 F [F] t859 = true := checkShortTree_node_of h860_ok t861_ok t862_ok
private def t869 : ShortTree := (PR 0 0)
private theorem t869_ok : checkShortTree certSigmaS1Tbl st_51 0 F [T] t869 = true := rfl
private def t858 : ShortTree := SN none t859 t869
private theorem t858_ok : checkShortTree certSigmaS1Tbl st_51 0 F [] t858 = true := checkShortTree_node_of rfl t859_ok t869_ok
private theorem st_51_ok : ∃ st mv, certSigmaS1Tbl.get 51 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_51) (mv := MF 0 F (LS (SW 315 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t858) rfl (checkSigmaMove_freeze_of rfl rfl t858_ok)

private def st_52 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T,T,F,F,T,F] [F,T,F,F,T,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,F,T,F,T,T,F,F,T,F] [F,T,F,F,T,F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,F,T,F,T,T,F,F,T,F] [F,T,F,F,T,F,T,T,F,F,T,F])] 0)
private def t870 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (HS (SW 318 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF))) PF) PF)))
private theorem t870_ok : checkShortTree certSigmaS1Tbl st_52 0 T [] t870 = true := rfl
private theorem st_52_ok : ∃ st mv, certSigmaS1Tbl.get 52 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_52) (mv := MF 0 T (LS (SW 317 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t870) rfl (checkSigmaMove_freeze_of rfl rfl t870_ok)

private def sl8 : List SigmaMove := [
  (MF 0 T (LS (SW 319 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0))) (PL 0 0)) (PL 0 0)))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS1Tbl 53 sl8 = true := rfl

private def sl9 : List SigmaMove := [
  (MF 0 T (LS (SW 320 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)) (PL 0 0)))
]
private theorem sl9_ok : checkSigmaMoveSlice certSigmaS1Tbl 54 sl9 = true := rfl

private def sl10 : List SigmaMove := [
  (MF 0 T (LS (SW 321 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)))
]
private theorem sl10_ok : checkSigmaMoveSlice certSigmaS1Tbl 55 sl10 = true := rfl

private def sl11 : List SigmaMove := [
  (MF 0 T (LS (SW 322 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))))
]
private theorem sl11_ok : checkSigmaMoveSlice certSigmaS1Tbl 56 sl11 = true := rfl

private def sl12 : List SigmaMove := [
  (MF 0 T (LS (SW 323 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0)))
]
private theorem sl12_ok : checkSigmaMoveSlice certSigmaS1Tbl 57 sl12 = true := rfl

private def sl13 : List SigmaMove := [
  (MF 0 T (LS (SW 324 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF))) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)))
]
private theorem sl13_ok : checkSigmaMoveSlice certSigmaS1Tbl 58 sl13 = true := rfl

private def sl14 : List SigmaMove := [
  (MF 0 T (LS (SW 325 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 0 0))) PF) PF))) (PL 0 0))))
]
private theorem sl14_ok : checkSigmaMoveSlice certSigmaS1Tbl 59 sl14 = true := rfl

private def sl15 : List SigmaMove := [
  (MF 0 T (LS (SW 326 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (PL 0 0))) PF) PF))) (PL 0 0)))
]
private theorem sl15_ok : checkSigmaMoveSlice certSigmaS1Tbl 60 sl15 = true := rfl

private def st_61 : SState := (SS [(SF [0] [] [F,T,F,T] [F,T,F,T]),(SF [0,0] [[F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,T] [F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,T] [F,T,F,T])] 0)
private def t872 : ShortTree := (PL 0 0)
private theorem t872_ok : checkShortTree certSigmaS1Tbl st_61 0 T [F] t872 = true := rfl
private def h874 : HereWit := (DF 0)
private theorem h874_ok : checkHereWit certSigmaS1Tbl st_61 0 [T] h874 = true := rfl
private def h876 : HereWit := (HS (SW 328 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h876_ok : checkHereWit certSigmaS1Tbl st_61 0 [T,F] h876 = true := rfl
private def h878 : HereWit := (DF 0)
private theorem h878_ok : checkHereWit certSigmaS1Tbl st_61 0 [T,F,F] h878 = true := rfl
private def t879 : ShortTree := PF
private theorem t879_ok : checkShortTree certSigmaS1Tbl st_61 0 T [T,F,F,F] t879 = true := rfl
private def h881 : HereWit := (DF 0)
private theorem h881_ok : checkHereWit certSigmaS1Tbl st_61 0 [T,F,F,T] h881 = true := rfl
private def t882 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t882_ok : checkShortTree certSigmaS1Tbl st_61 0 T [T,F,F,T,F] t882 = true := rfl
private def t883 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 329 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF)) PF) PF)
private theorem t883_ok : checkShortTree certSigmaS1Tbl st_61 0 T [T,F,F,T,T] t883 = true := rfl
private def t880 : ShortTree := SN (some h881) t882 t883
private theorem t880_ok : checkShortTree certSigmaS1Tbl st_61 0 T [T,F,F,T] t880 = true := checkShortTree_node_of h881_ok t882_ok t883_ok
private def t877 : ShortTree := SN (some h878) t879 t880
private theorem t877_ok : checkShortTree certSigmaS1Tbl st_61 0 T [T,F,F] t877 = true := checkShortTree_node_of h878_ok t879_ok t880_ok
private def t884 : ShortTree := (PL 0 0)
private theorem t884_ok : checkShortTree certSigmaS1Tbl st_61 0 T [T,F,T] t884 = true := rfl
private def t875 : ShortTree := SN (some h876) t877 t884
private theorem t875_ok : checkShortTree certSigmaS1Tbl st_61 0 T [T,F] t875 = true := checkShortTree_node_of h876_ok t877_ok t884_ok
private def t885 : ShortTree := (PL 0 0)
private theorem t885_ok : checkShortTree certSigmaS1Tbl st_61 0 T [T,T] t885 = true := rfl
private def t873 : ShortTree := SN (some h874) t875 t885
private theorem t873_ok : checkShortTree certSigmaS1Tbl st_61 0 T [T] t873 = true := checkShortTree_node_of h874_ok t875_ok t885_ok
private def t871 : ShortTree := SN none t872 t873
private theorem t871_ok : checkShortTree certSigmaS1Tbl st_61 0 T [] t871 = true := checkShortTree_node_of rfl t872_ok t873_ok
private theorem st_61_ok : ∃ st mv, certSigmaS1Tbl.get 61 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_61) (mv := MF 0 T (LS (SW 327 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t871) rfl (checkSigmaMove_freeze_of rfl rfl t871_ok)

private def st_62 : SState := (SS [(SF [0] [] [F,T,F,T,T] [F,T,F,T,T]),(SF [0,0] [[F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T] [F,T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,T,T] [F,T,F,T,T])] 0)
private def h888 : HereWit := (HS (SW 192 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h888_ok : checkHereWit certSigmaS1Tbl st_62 0 [F] h888 = true := rfl
private def h890 : HereWit := (DF 0)
private theorem h890_ok : checkHereWit certSigmaS1Tbl st_62 0 [F,F] h890 = true := rfl
private def t891 : ShortTree := PF
private theorem t891_ok : checkShortTree certSigmaS1Tbl st_62 0 T [F,F,F] t891 = true := rfl
private def h893 : HereWit := (DF 0)
private theorem h893_ok : checkHereWit certSigmaS1Tbl st_62 0 [F,F,T] h893 = true := rfl
private def t894 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) PF)))
private theorem t894_ok : checkShortTree certSigmaS1Tbl st_62 0 T [F,F,T,F] t894 = true := rfl
private def t895 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 275 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF)
private theorem t895_ok : checkShortTree certSigmaS1Tbl st_62 0 T [F,F,T,T] t895 = true := rfl
private def t892 : ShortTree := SN (some h893) t894 t895
private theorem t892_ok : checkShortTree certSigmaS1Tbl st_62 0 T [F,F,T] t892 = true := checkShortTree_node_of h893_ok t894_ok t895_ok
private def t889 : ShortTree := SN (some h890) t891 t892
private theorem t889_ok : checkShortTree certSigmaS1Tbl st_62 0 T [F,F] t889 = true := checkShortTree_node_of h890_ok t891_ok t892_ok
private def t896 : ShortTree := (PL 0 0)
private theorem t896_ok : checkShortTree certSigmaS1Tbl st_62 0 T [F,T] t896 = true := rfl
private def t887 : ShortTree := SN (some h888) t889 t896
private theorem t887_ok : checkShortTree certSigmaS1Tbl st_62 0 T [F] t887 = true := checkShortTree_node_of h888_ok t889_ok t896_ok
private def t897 : ShortTree := (PL 0 0)
private theorem t897_ok : checkShortTree certSigmaS1Tbl st_62 0 T [T] t897 = true := rfl
private def t886 : ShortTree := SN none t887 t897
private theorem t886_ok : checkShortTree certSigmaS1Tbl st_62 0 T [] t886 = true := checkShortTree_node_of rfl t887_ok t897_ok
private theorem st_62_ok : ∃ st mv, certSigmaS1Tbl.get 62 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_62) (mv := MF 0 T (LS (SW 330 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t886) rfl (checkSigmaMove_freeze_of rfl rfl t886_ok)

private def st_63 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F] [F,T,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,T,T,F] [F,T,F,T,T,F])] 0)
private def h900 : HereWit := (DF 0)
private theorem h900_ok : checkHereWit certSigmaS1Tbl st_63 0 [F] h900 = true := rfl
private def t901 : ShortTree := (PL 0 0)
private theorem t901_ok : checkShortTree certSigmaS1Tbl st_63 0 T [F,F] t901 = true := rfl
private def h903 : HereWit := (DF 0)
private theorem h903_ok : checkHereWit certSigmaS1Tbl st_63 0 [F,T] h903 = true := rfl
private def t904 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) PF)))
private theorem t904_ok : checkShortTree certSigmaS1Tbl st_63 0 T [F,T,F] t904 = true := rfl
private def t905 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 332 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t905_ok : checkShortTree certSigmaS1Tbl st_63 0 T [F,T,T] t905 = true := rfl
private def t902 : ShortTree := SN (some h903) t904 t905
private theorem t902_ok : checkShortTree certSigmaS1Tbl st_63 0 T [F,T] t902 = true := checkShortTree_node_of h903_ok t904_ok t905_ok
private def t899 : ShortTree := SN (some h900) t901 t902
private theorem t899_ok : checkShortTree certSigmaS1Tbl st_63 0 T [F] t899 = true := checkShortTree_node_of h900_ok t901_ok t902_ok
private def t906 : ShortTree := (PL 0 0)
private theorem t906_ok : checkShortTree certSigmaS1Tbl st_63 0 T [T] t906 = true := rfl
private def t898 : ShortTree := SN none t899 t906
private theorem t898_ok : checkShortTree certSigmaS1Tbl st_63 0 T [] t898 = true := checkShortTree_node_of rfl t899_ok t906_ok
private theorem st_63_ok : ∃ st mv, certSigmaS1Tbl.get 63 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_63) (mv := MF 0 T (LS (SW 331 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t898) rfl (checkSigmaMove_freeze_of rfl rfl t898_ok)

private def st_64 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F,F])] 0)
private def h909 : HereWit := (DF 0)
private theorem h909_ok : checkHereWit certSigmaS1Tbl st_64 0 [F] h909 = true := rfl
private def t910 : ShortTree := (PR 0 0)
private theorem t910_ok : checkShortTree certSigmaS1Tbl st_64 0 F [F,F] t910 = true := rfl
private def h912 : HereWit := (DF 0)
private theorem h912_ok : checkHereWit certSigmaS1Tbl st_64 0 [T,F] h912 = true := rfl
private def t913 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (HS (SW 334 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 335 1 2 0 0 [2,0,4,3,5,6,1])))) PF))) (PR 0 0)) PF))) PF)
private theorem t913_ok : checkShortTree certSigmaS1Tbl st_64 0 F [F,T,F] t913 = true := rfl
private def t914 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (HS (SW 336 1 2 0 0 [2,0,4,3,5,6,1]))))) PF) (PR 0 0))) PF) PF)) PF)
private theorem t914_ok : checkShortTree certSigmaS1Tbl st_64 0 F [T,T,F] t914 = true := rfl
private def t911 : ShortTree := SN (some h912) t913 t914
private theorem t911_ok : checkShortTree certSigmaS1Tbl st_64 0 F [T,F] t911 = true := checkShortTree_node_of h912_ok t913_ok t914_ok
private def t908 : ShortTree := SN (some h909) t910 t911
private theorem t908_ok : checkShortTree certSigmaS1Tbl st_64 0 F [F] t908 = true := checkShortTree_node_of h909_ok t910_ok t911_ok
private def t915 : ShortTree := (PR 0 0)
private theorem t915_ok : checkShortTree certSigmaS1Tbl st_64 0 F [T] t915 = true := rfl
private def t907 : ShortTree := SN none t908 t915
private theorem t907_ok : checkShortTree certSigmaS1Tbl st_64 0 F [] t907 = true := checkShortTree_node_of rfl t908_ok t915_ok
private theorem st_64_ok : ∃ st mv, certSigmaS1Tbl.get 64 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_64) (mv := MF 0 F (LS (SW 333 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t907) rfl (checkSigmaMove_freeze_of rfl rfl t907_ok)

private def st_65 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T] [F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F,F,T] [F,T,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,T,T,F,F,T] [F,T,F,T,T,F,F,T])] 0)
private def h918 : HereWit := (DF 0)
private theorem h918_ok : checkHereWit certSigmaS1Tbl st_65 0 [F] h918 = true := rfl
private def t919 : ShortTree := (PR 0 0)
private theorem t919_ok : checkShortTree certSigmaS1Tbl st_65 0 F [F,F] t919 = true := rfl
private def h921 : HereWit := (DF 0)
private theorem h921_ok : checkHereWit certSigmaS1Tbl st_65 0 [T,F] h921 = true := rfl
private def t922 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 338 1 2 0 0 [2,0,4,3,5,6,1]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF) (SN (some (DF 0)) (SN (some (HS (SW 339 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SL (DF 0))) PF))) (PR 0 0)) PF))) PF)
private theorem t922_ok : checkShortTree certSigmaS1Tbl st_65 0 F [F,T,F] t922 = true := rfl
private def t923 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 340 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SL (DF 0)))) PF) (PR 0 0))) PF) PF)) PF)
private theorem t923_ok : checkShortTree certSigmaS1Tbl st_65 0 F [T,T,F] t923 = true := rfl
private def t920 : ShortTree := SN (some h921) t922 t923
private theorem t920_ok : checkShortTree certSigmaS1Tbl st_65 0 F [T,F] t920 = true := checkShortTree_node_of h921_ok t922_ok t923_ok
private def t917 : ShortTree := SN (some h918) t919 t920
private theorem t917_ok : checkShortTree certSigmaS1Tbl st_65 0 F [F] t917 = true := checkShortTree_node_of h918_ok t919_ok t920_ok
private def t924 : ShortTree := (PR 0 0)
private theorem t924_ok : checkShortTree certSigmaS1Tbl st_65 0 F [T] t924 = true := rfl
private def t916 : ShortTree := SN none t917 t924
private theorem t916_ok : checkShortTree certSigmaS1Tbl st_65 0 F [] t916 = true := checkShortTree_node_of rfl t917_ok t924_ok
private theorem st_65_ok : ∃ st mv, certSigmaS1Tbl.get 65 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_65) (mv := MF 0 F (LS (SW 337 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t916) rfl (checkSigmaMove_freeze_of rfl rfl t916_ok)

private def st_66 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,F])] 0)
private def t925 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 342 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF))) PF) PF)))
private theorem t925_ok : checkShortTree certSigmaS1Tbl st_66 0 T [] t925 = true := rfl
private theorem st_66_ok : ∃ st mv, certSigmaS1Tbl.get 66 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_66) (mv := MF 0 T (LS (SW 341 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t925) rfl (checkSigmaMove_freeze_of rfl rfl t925_ok)

private def st_67 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T] [F,T,F,T,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F,F,T,F,T] [F,T,F,T,T,F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,T,T,F,F,T,F,T] [F,T,F,T,T,F,F,T,F,T])] 0)
private def t926 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 344 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0)))
private theorem t926_ok : checkShortTree certSigmaS1Tbl st_67 0 T [] t926 = true := rfl
private theorem st_67_ok : ∃ st mv, certSigmaS1Tbl.get 67 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_67) (mv := MF 0 T (LS (SW 343 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t926) rfl (checkSigmaMove_freeze_of rfl rfl t926_ok)

private def st_68 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T] [F,T,F,T,T,F,F,T,F,T,T]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T] [F,T,F,T,T,F,F,T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,T,T,F,F,T,F,T,T] [F,T,F,T,T,F,F,T,F,T,T])] 0)
private def t927 : ShortTree := (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 276 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0))
private theorem t927_ok : checkShortTree certSigmaS1Tbl st_68 0 T [] t927 = true := rfl
private theorem st_68_ok : ∃ st mv, certSigmaS1Tbl.get 68 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_68) (mv := MF 0 T (LS (SW 345 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t927) rfl (checkSigmaMove_freeze_of rfl rfl t927_ok)

private def st_69 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T,F])] 0)
private def t929 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 347 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 0 0)) (PL 0 0))) PF) PF)))
private theorem t929_ok : checkShortTree certSigmaS1Tbl st_69 0 T [F] t929 = true := rfl
private def t930 : ShortTree := (PL 0 0)
private theorem t930_ok : checkShortTree certSigmaS1Tbl st_69 0 T [T] t930 = true := rfl
private def t928 : ShortTree := SN none t929 t930
private theorem t928_ok : checkShortTree certSigmaS1Tbl st_69 0 T [] t928 = true := checkShortTree_node_of rfl t929_ok t930_ok
private theorem st_69_ok : ∃ st mv, certSigmaS1Tbl.get 69 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_69) (mv := MF 0 T (LS (SW 346 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t928) rfl (checkSigmaMove_freeze_of rfl rfl t928_ok)

private def st_70 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T] [F,T,F,T,T,F,F,T,T]),(SF [0,0] [[F,T,F,T,T,F,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F,F,T,T] [F,T,F,T,T,F,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T,F,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,T,T,F,F,T,T] [F,T,F,T,T,F,F,T,T])] 0)
private def h933 : HereWit := (DF 0)
private theorem h933_ok : checkHereWit certSigmaS1Tbl st_70 0 [F] h933 = true := rfl
private def h935 : HereWit := (DF 0)
private theorem h935_ok : checkHereWit certSigmaS1Tbl st_70 0 [F,F] h935 = true := rfl
private def t936 : ShortTree := PF
private theorem t936_ok : checkShortTree certSigmaS1Tbl st_70 0 T [F,F,F] t936 = true := rfl
private def h938 : HereWit := (DF 0)
private theorem h938_ok : checkHereWit certSigmaS1Tbl st_70 0 [F,F,T] h938 = true := rfl
private def h940 : HereWit := (HS (SW 212 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h940_ok : checkHereWit certSigmaS1Tbl st_70 0 [F,F,T,F] h940 = true := rfl
private def t941 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 226 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF) PF)))
private theorem t941_ok : checkShortTree certSigmaS1Tbl st_70 0 T [F,F,T,F,F] t941 = true := rfl
private def t942 : ShortTree := (PL 0 0)
private theorem t942_ok : checkShortTree certSigmaS1Tbl st_70 0 T [F,F,T,F,T] t942 = true := rfl
private def t939 : ShortTree := SN (some h940) t941 t942
private theorem t939_ok : checkShortTree certSigmaS1Tbl st_70 0 T [F,F,T,F] t939 = true := checkShortTree_node_of h940_ok t941_ok t942_ok
private def t943 : ShortTree := (PL 0 0)
private theorem t943_ok : checkShortTree certSigmaS1Tbl st_70 0 T [F,F,T,T] t943 = true := rfl
private def t937 : ShortTree := SN (some h938) t939 t943
private theorem t937_ok : checkShortTree certSigmaS1Tbl st_70 0 T [F,F,T] t937 = true := checkShortTree_node_of h938_ok t939_ok t943_ok
private def t934 : ShortTree := SN (some h935) t936 t937
private theorem t934_ok : checkShortTree certSigmaS1Tbl st_70 0 T [F,F] t934 = true := checkShortTree_node_of h935_ok t936_ok t937_ok
private def t944 : ShortTree := (PL 0 0)
private theorem t944_ok : checkShortTree certSigmaS1Tbl st_70 0 T [F,T] t944 = true := rfl
private def t932 : ShortTree := SN (some h933) t934 t944
private theorem t932_ok : checkShortTree certSigmaS1Tbl st_70 0 T [F] t932 = true := checkShortTree_node_of h933_ok t934_ok t944_ok
private def t945 : ShortTree := (PL 0 0)
private theorem t945_ok : checkShortTree certSigmaS1Tbl st_70 0 T [T] t945 = true := rfl
private def t931 : ShortTree := SN none t932 t945
private theorem t931_ok : checkShortTree certSigmaS1Tbl st_70 0 T [] t931 = true := checkShortTree_node_of rfl t932_ok t945_ok
private theorem st_70_ok : ∃ st mv, certSigmaS1Tbl.get 70 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_70) (mv := MF 0 T (LS (SW 348 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t931) rfl (checkSigmaMove_freeze_of rfl rfl t931_ok)

private def st_71 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F] [F,T,F,T,T,F,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F,F,T,T,F] [F,T,F,T,T,F,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,T,T,F,F,T,T,F] [F,T,F,T,T,F,F,T,T,F])] 0)
private def h948 : HereWit := (DF 0)
private theorem h948_ok : checkHereWit certSigmaS1Tbl st_71 0 [F] h948 = true := rfl
private def t949 : ShortTree := (PL 0 0)
private theorem t949_ok : checkShortTree certSigmaS1Tbl st_71 0 T [F,F] t949 = true := rfl
private def h951 : HereWit := (DF 0)
private theorem h951_ok : checkHereWit certSigmaS1Tbl st_71 0 [F,T] h951 = true := rfl
private def h953 : HereWit := (HS (SW 300 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h953_ok : checkHereWit certSigmaS1Tbl st_71 0 [F,T,F] h953 = true := rfl
private def h955 : HereWit := (DF 0)
private theorem h955_ok : checkHereWit certSigmaS1Tbl st_71 0 [F,T,F,F] h955 = true := rfl
private def t956 : ShortTree := PF
private theorem t956_ok : checkShortTree certSigmaS1Tbl st_71 0 T [F,T,F,F,F] t956 = true := rfl
private def h958 : HereWit := (DF 0)
private theorem h958_ok : checkHereWit certSigmaS1Tbl st_71 0 [F,T,F,F,T] h958 = true := rfl
private def t959 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 312 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF)))
private theorem t959_ok : checkShortTree certSigmaS1Tbl st_71 0 T [F,T,F,F,T,F] t959 = true := rfl
private def t960 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF)
private theorem t960_ok : checkShortTree certSigmaS1Tbl st_71 0 T [F,T,F,F,T,T] t960 = true := rfl
private def t957 : ShortTree := SN (some h958) t959 t960
private theorem t957_ok : checkShortTree certSigmaS1Tbl st_71 0 T [F,T,F,F,T] t957 = true := checkShortTree_node_of h958_ok t959_ok t960_ok
private def t954 : ShortTree := SN (some h955) t956 t957
private theorem t954_ok : checkShortTree certSigmaS1Tbl st_71 0 T [F,T,F,F] t954 = true := checkShortTree_node_of h955_ok t956_ok t957_ok
private def t961 : ShortTree := (PL 0 0)
private theorem t961_ok : checkShortTree certSigmaS1Tbl st_71 0 T [F,T,F,T] t961 = true := rfl
private def t952 : ShortTree := SN (some h953) t954 t961
private theorem t952_ok : checkShortTree certSigmaS1Tbl st_71 0 T [F,T,F] t952 = true := checkShortTree_node_of h953_ok t954_ok t961_ok
private def t962 : ShortTree := (PL 0 0)
private theorem t962_ok : checkShortTree certSigmaS1Tbl st_71 0 T [F,T,T] t962 = true := rfl
private def t950 : ShortTree := SN (some h951) t952 t962
private theorem t950_ok : checkShortTree certSigmaS1Tbl st_71 0 T [F,T] t950 = true := checkShortTree_node_of h951_ok t952_ok t962_ok
private def t947 : ShortTree := SN (some h948) t949 t950
private theorem t947_ok : checkShortTree certSigmaS1Tbl st_71 0 T [F] t947 = true := checkShortTree_node_of h948_ok t949_ok t950_ok
private def t963 : ShortTree := (PL 0 0)
private theorem t963_ok : checkShortTree certSigmaS1Tbl st_71 0 T [T] t963 = true := rfl
private def t946 : ShortTree := SN none t947 t963
private theorem t946_ok : checkShortTree certSigmaS1Tbl st_71 0 T [] t946 = true := checkShortTree_node_of rfl t947_ok t963_ok
private theorem st_71_ok : ∃ st mv, certSigmaS1Tbl.get 71 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_71) (mv := MF 0 T (LS (SW 349 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t946) rfl (checkSigmaMove_freeze_of rfl rfl t946_ok)

private def st_72 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F] [F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F] [F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,T,T,F,F,T,T,F,F] [F,T,F,T,T,F,F,T,T,F,F])] 0)
private def t965 : ShortTree := (PL 0 0)
private theorem t965_ok : checkShortTree certSigmaS1Tbl st_72 0 T [F] t965 = true := rfl
private def h967 : HereWit := (DF 0)
private theorem h967_ok : checkHereWit certSigmaS1Tbl st_72 0 [T] h967 = true := rfl
private def h969 : HereWit := (HS (SW 351 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h969_ok : checkHereWit certSigmaS1Tbl st_72 0 [T,F] h969 = true := rfl
private def h971 : HereWit := (DF 0)
private theorem h971_ok : checkHereWit certSigmaS1Tbl st_72 0 [T,F,F] h971 = true := rfl
private def t972 : ShortTree := PF
private theorem t972_ok : checkShortTree certSigmaS1Tbl st_72 0 T [T,F,F,F] t972 = true := rfl
private def h974 : HereWit := (DF 0)
private theorem h974_ok : checkHereWit certSigmaS1Tbl st_72 0 [T,F,F,T] h974 = true := rfl
private def t975 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 352 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t975_ok : checkShortTree certSigmaS1Tbl st_72 0 T [T,F,F,T,F] t975 = true := rfl
private def t976 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF)
private theorem t976_ok : checkShortTree certSigmaS1Tbl st_72 0 T [T,F,F,T,T] t976 = true := rfl
private def t973 : ShortTree := SN (some h974) t975 t976
private theorem t973_ok : checkShortTree certSigmaS1Tbl st_72 0 T [T,F,F,T] t973 = true := checkShortTree_node_of h974_ok t975_ok t976_ok
private def t970 : ShortTree := SN (some h971) t972 t973
private theorem t970_ok : checkShortTree certSigmaS1Tbl st_72 0 T [T,F,F] t970 = true := checkShortTree_node_of h971_ok t972_ok t973_ok
private def t977 : ShortTree := (PL 0 0)
private theorem t977_ok : checkShortTree certSigmaS1Tbl st_72 0 T [T,F,T] t977 = true := rfl
private def t968 : ShortTree := SN (some h969) t970 t977
private theorem t968_ok : checkShortTree certSigmaS1Tbl st_72 0 T [T,F] t968 = true := checkShortTree_node_of h969_ok t970_ok t977_ok
private def t978 : ShortTree := (PL 0 0)
private theorem t978_ok : checkShortTree certSigmaS1Tbl st_72 0 T [T,T] t978 = true := rfl
private def t966 : ShortTree := SN (some h967) t968 t978
private theorem t966_ok : checkShortTree certSigmaS1Tbl st_72 0 T [T] t966 = true := checkShortTree_node_of h967_ok t968_ok t978_ok
private def t964 : ShortTree := SN none t965 t966
private theorem t964_ok : checkShortTree certSigmaS1Tbl st_72 0 T [] t964 = true := checkShortTree_node_of rfl t965_ok t966_ok
private theorem st_72_ok : ∃ st mv, certSigmaS1Tbl.get 72 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_72) (mv := MF 0 T (LS (SW 350 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t964) rfl (checkSigmaMove_freeze_of rfl rfl t964_ok)

private def st_73 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T] [F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T] [F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,F,T,T,F,F,T,T,F,F,T] [F,T,F,T,T,F,F,T,T,F,F,T])] 0)
private def h981 : HereWit := (HS (SW 190 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h981_ok : checkHereWit certSigmaS1Tbl st_73 0 [F] h981 = true := rfl
private def t982 : ShortTree := (PR 0 0)
private theorem t982_ok : checkShortTree certSigmaS1Tbl st_73 0 F [F,F] t982 = true := rfl
private def h984 : HereWit := (DF 0)
private theorem h984_ok : checkHereWit certSigmaS1Tbl st_73 0 [T,F] h984 = true := rfl
private def t985 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF))) (PR 0 0)) PF))) PF)
private theorem t985_ok : checkShortTree certSigmaS1Tbl st_73 0 F [F,T,F] t985 = true := rfl
private def t986 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 243 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) PF) (PR 0 0))) PF) PF)) PF)
private theorem t986_ok : checkShortTree certSigmaS1Tbl st_73 0 F [T,T,F] t986 = true := rfl
private def t983 : ShortTree := SN (some h984) t985 t986
private theorem t983_ok : checkShortTree certSigmaS1Tbl st_73 0 F [T,F] t983 = true := checkShortTree_node_of h984_ok t985_ok t986_ok
private def t980 : ShortTree := SN (some h981) t982 t983
private theorem t980_ok : checkShortTree certSigmaS1Tbl st_73 0 F [F] t980 = true := checkShortTree_node_of h981_ok t982_ok t983_ok
private def t987 : ShortTree := (PR 0 0)
private theorem t987_ok : checkShortTree certSigmaS1Tbl st_73 0 F [T] t987 = true := rfl
private def t979 : ShortTree := SN none t980 t987
private theorem t979_ok : checkShortTree certSigmaS1Tbl st_73 0 F [] t979 = true := checkShortTree_node_of rfl t980_ok t987_ok
private theorem st_73_ok : ∃ st mv, certSigmaS1Tbl.get 73 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_73) (mv := MF 0 F (LS (SW 353 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t979) rfl (checkSigmaMove_freeze_of rfl rfl t979_ok)

private def st_74 : SState := (SS [(SF [0] [] [F,T,T] [F,T,T]),(SF [0,0] [[F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T] [F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T] [F,T,T])] 0)
private def h990 : HereWit := (HS (SW 191 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h990_ok : checkHereWit certSigmaS1Tbl st_74 0 [F] h990 = true := rfl
private def h992 : HereWit := (DF 0)
private theorem h992_ok : checkHereWit certSigmaS1Tbl st_74 0 [F,F] h992 = true := rfl
private def t993 : ShortTree := PF
private theorem t993_ok : checkShortTree certSigmaS1Tbl st_74 0 T [F,F,F] t993 = true := rfl
private def h995 : HereWit := (HS (SW 205 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h995_ok : checkHereWit certSigmaS1Tbl st_74 0 [F,F,T] h995 = true := rfl
private def h997 : HereWit := (HS (SW 211 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h997_ok : checkHereWit certSigmaS1Tbl st_74 0 [F,F,T,F] h997 = true := rfl
private def t998 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SL (DF 1))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF) PF)))
private theorem t998_ok : checkShortTree certSigmaS1Tbl st_74 0 T [F,F,T,F,F] t998 = true := rfl
private def t999 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) PF))
private theorem t999_ok : checkShortTree certSigmaS1Tbl st_74 0 T [F,F,T,F,T] t999 = true := rfl
private def t996 : ShortTree := SN (some h997) t998 t999
private theorem t996_ok : checkShortTree certSigmaS1Tbl st_74 0 T [F,F,T,F] t996 = true := checkShortTree_node_of h997_ok t998_ok t999_ok
private def t1000 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (HS (SW 281 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SL (DF 0))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF)
private theorem t1000_ok : checkShortTree certSigmaS1Tbl st_74 0 T [F,F,T,T] t1000 = true := rfl
private def t994 : ShortTree := SN (some h995) t996 t1000
private theorem t994_ok : checkShortTree certSigmaS1Tbl st_74 0 T [F,F,T] t994 = true := checkShortTree_node_of h995_ok t996_ok t1000_ok
private def t991 : ShortTree := SN (some h992) t993 t994
private theorem t991_ok : checkShortTree certSigmaS1Tbl st_74 0 T [F,F] t991 = true := checkShortTree_node_of h992_ok t993_ok t994_ok
private def t1001 : ShortTree := (PL 0 0)
private theorem t1001_ok : checkShortTree certSigmaS1Tbl st_74 0 T [F,T] t1001 = true := rfl
private def t989 : ShortTree := SN (some h990) t991 t1001
private theorem t989_ok : checkShortTree certSigmaS1Tbl st_74 0 T [F] t989 = true := checkShortTree_node_of h990_ok t991_ok t1001_ok
private def t1002 : ShortTree := (PL 0 0)
private theorem t1002_ok : checkShortTree certSigmaS1Tbl st_74 0 T [T] t1002 = true := rfl
private def t988 : ShortTree := SN none t989 t1002
private theorem t988_ok : checkShortTree certSigmaS1Tbl st_74 0 T [] t988 = true := checkShortTree_node_of rfl t989_ok t1002_ok
private theorem st_74_ok : ∃ st mv, certSigmaS1Tbl.get 74 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_74) (mv := MF 0 T (LS (SW 354 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t988) rfl (checkSigmaMove_freeze_of rfl rfl t988_ok)

private def st_75 : SState := (SS [(SF [0] [] [F,T,T,F] [F,T,T,F]),(SF [0,0] [[F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F] [F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F] [F,T,T,F])] 0)
private def h1005 : HereWit := (DF 0)
private theorem h1005_ok : checkHereWit certSigmaS1Tbl st_75 0 [F] h1005 = true := rfl
private def t1006 : ShortTree := (PL 0 0)
private theorem t1006_ok : checkShortTree certSigmaS1Tbl st_75 0 T [F,F] t1006 = true := rfl
private def h1008 : HereWit := (HS (SW 293 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h1008_ok : checkHereWit certSigmaS1Tbl st_75 0 [F,T] h1008 = true := rfl
private def h1010 : HereWit := (HS (SW 299 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h1010_ok : checkHereWit certSigmaS1Tbl st_75 0 [F,T,F] h1010 = true := rfl
private def h1012 : HereWit := (DF 0)
private theorem h1012_ok : checkHereWit certSigmaS1Tbl st_75 0 [F,T,F,F] h1012 = true := rfl
private def t1013 : ShortTree := PF
private theorem t1013_ok : checkShortTree certSigmaS1Tbl st_75 0 T [F,T,F,F,F] t1013 = true := rfl
private def t1014 : ShortTree := (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SL (DF 0)) (SL (DF 0)))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF) PF)) PF) PF))
private theorem t1014_ok : checkShortTree certSigmaS1Tbl st_75 0 T [F,T,F,F,T] t1014 = true := rfl
private def t1011 : ShortTree := SN (some h1012) t1013 t1014
private theorem t1011_ok : checkShortTree certSigmaS1Tbl st_75 0 T [F,T,F,F] t1011 = true := checkShortTree_node_of h1012_ok t1013_ok t1014_ok
private def t1015 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) PF))
private theorem t1015_ok : checkShortTree certSigmaS1Tbl st_75 0 T [F,T,F,T] t1015 = true := rfl
private def t1009 : ShortTree := SN (some h1010) t1011 t1015
private theorem t1009_ok : checkShortTree certSigmaS1Tbl st_75 0 T [F,T,F] t1009 = true := checkShortTree_node_of h1010_ok t1011_ok t1015_ok
private def t1016 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (HS (SW 356 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t1016_ok : checkShortTree certSigmaS1Tbl st_75 0 T [F,T,T] t1016 = true := rfl
private def t1007 : ShortTree := SN (some h1008) t1009 t1016
private theorem t1007_ok : checkShortTree certSigmaS1Tbl st_75 0 T [F,T] t1007 = true := checkShortTree_node_of h1008_ok t1009_ok t1016_ok
private def t1004 : ShortTree := SN (some h1005) t1006 t1007
private theorem t1004_ok : checkShortTree certSigmaS1Tbl st_75 0 T [F] t1004 = true := checkShortTree_node_of h1005_ok t1006_ok t1007_ok
private def t1017 : ShortTree := (PL 0 0)
private theorem t1017_ok : checkShortTree certSigmaS1Tbl st_75 0 T [T] t1017 = true := rfl
private def t1003 : ShortTree := SN none t1004 t1017
private theorem t1003_ok : checkShortTree certSigmaS1Tbl st_75 0 T [] t1003 = true := checkShortTree_node_of rfl t1004_ok t1017_ok
private theorem st_75_ok : ∃ st mv, certSigmaS1Tbl.get 75 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_75) (mv := MF 0 T (LS (SW 355 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t1003) rfl (checkSigmaMove_freeze_of rfl rfl t1003_ok)

private def st_76 : SState := (SS [(SF [0] [] [F,T,T,F,F] [F,T,T,F,F]),(SF [0,0] [[F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F] [F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F] [F,T,T,F,F])] 0)
private def t1019 : ShortTree := (PL 0 0)
private theorem t1019_ok : checkShortTree certSigmaS1Tbl st_76 0 T [F] t1019 = true := rfl
private def h1021 : HereWit := (HS (SW 358 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h1021_ok : checkHereWit certSigmaS1Tbl st_76 0 [T] h1021 = true := rfl
private def h1023 : HereWit := (HS (SW 359 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h1023_ok : checkHereWit certSigmaS1Tbl st_76 0 [T,F] h1023 = true := rfl
private def h1025 : HereWit := (DF 0)
private theorem h1025_ok : checkHereWit certSigmaS1Tbl st_76 0 [T,F,F] h1025 = true := rfl
private def t1026 : ShortTree := PF
private theorem t1026_ok : checkShortTree certSigmaS1Tbl st_76 0 T [T,F,F,F] t1026 = true := rfl
private def h1028 : HereWit := (DF 1)
private theorem h1028_ok : checkHereWit certSigmaS1Tbl st_76 0 [T,F,F,T] h1028 = true := rfl
private def t1029 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 360 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) PF (SL (DF 0))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t1029_ok : checkShortTree certSigmaS1Tbl st_76 0 T [T,F,F,T,F] t1029 = true := rfl
private def t1030 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF)
private theorem t1030_ok : checkShortTree certSigmaS1Tbl st_76 0 T [T,F,F,T,T] t1030 = true := rfl
private def t1027 : ShortTree := SN (some h1028) t1029 t1030
private theorem t1027_ok : checkShortTree certSigmaS1Tbl st_76 0 T [T,F,F,T] t1027 = true := checkShortTree_node_of h1028_ok t1029_ok t1030_ok
private def t1024 : ShortTree := SN (some h1025) t1026 t1027
private theorem t1024_ok : checkShortTree certSigmaS1Tbl st_76 0 T [T,F,F] t1024 = true := checkShortTree_node_of h1025_ok t1026_ok t1027_ok
private def t1031 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 1)) PF)) PF) PF))) PF) PF))
private theorem t1031_ok : checkShortTree certSigmaS1Tbl st_76 0 T [T,F,T] t1031 = true := rfl
private def t1022 : ShortTree := SN (some h1023) t1024 t1031
private theorem t1022_ok : checkShortTree certSigmaS1Tbl st_76 0 T [T,F] t1022 = true := checkShortTree_node_of h1023_ok t1024_ok t1031_ok
private def t1032 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (HS (SW 361 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 1)) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t1032_ok : checkShortTree certSigmaS1Tbl st_76 0 T [T,T] t1032 = true := rfl
private def t1020 : ShortTree := SN (some h1021) t1022 t1032
private theorem t1020_ok : checkShortTree certSigmaS1Tbl st_76 0 T [T] t1020 = true := checkShortTree_node_of h1021_ok t1022_ok t1032_ok
private def t1018 : ShortTree := SN none t1019 t1020
private theorem t1018_ok : checkShortTree certSigmaS1Tbl st_76 0 T [] t1018 = true := checkShortTree_node_of rfl t1019_ok t1020_ok
private theorem st_76_ok : ∃ st mv, certSigmaS1Tbl.get 76 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_76) (mv := MF 0 T (LS (SW 357 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t1018) rfl (checkSigmaMove_freeze_of rfl rfl t1018_ok)

private def st_77 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T] [F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T] [F,T,T,F,F,T])] 0)
private def h1035 : HereWit := (HS (SW 189 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h1035_ok : checkHereWit certSigmaS1Tbl st_77 0 [F] h1035 = true := rfl
private def t1036 : ShortTree := (PR 0 0)
private theorem t1036_ok : checkShortTree certSigmaS1Tbl st_77 0 F [F,F] t1036 = true := rfl
private def h1038 : HereWit := (DF 0)
private theorem h1038_ok : checkHereWit certSigmaS1Tbl st_77 0 [T,F] h1038 = true := rfl
private def t1039 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) PF (SL (DF 0))) PF))) (PR 0 0)) PF))) PF)
private theorem t1039_ok : checkShortTree certSigmaS1Tbl st_77 0 F [F,T,F] t1039 = true := rfl
private def t1040 : ShortTree := (SN (some (DF 0)) (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 244 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SL (DF 0)))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF))) PF) PF)) PF)
private theorem t1040_ok : checkShortTree certSigmaS1Tbl st_77 0 F [T,T,F] t1040 = true := rfl
private def t1037 : ShortTree := SN (some h1038) t1039 t1040
private theorem t1037_ok : checkShortTree certSigmaS1Tbl st_77 0 F [T,F] t1037 = true := checkShortTree_node_of h1038_ok t1039_ok t1040_ok
private def t1034 : ShortTree := SN (some h1035) t1036 t1037
private theorem t1034_ok : checkShortTree certSigmaS1Tbl st_77 0 F [F] t1034 = true := checkShortTree_node_of h1035_ok t1036_ok t1037_ok
private def h1042 : HereWit := (DF 0)
private theorem h1042_ok : checkHereWit certSigmaS1Tbl st_77 0 [T] h1042 = true := rfl
private def h1044 : HereWit := (DF 0)
private theorem h1044_ok : checkHereWit certSigmaS1Tbl st_77 0 [F,T] h1044 = true := rfl
private def h1046 : HereWit := (DF 1)
private theorem h1046_ok : checkHereWit certSigmaS1Tbl st_77 0 [F,F,T] h1046 = true := rfl
private def t1047 : ShortTree := PF
private theorem t1047_ok : checkShortTree certSigmaS1Tbl st_77 0 F [F,F,F,T] t1047 = true := rfl
private def h1049 : HereWit := (DF 0)
private theorem h1049_ok : checkHereWit certSigmaS1Tbl st_77 0 [T,F,F,T] h1049 = true := rfl
private def t1050 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 363 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF))) PF)
private theorem t1050_ok : checkShortTree certSigmaS1Tbl st_77 0 F [F,T,F,F,T] t1050 = true := rfl
private def t1051 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (PR 0 0))) PF) PF)) PF)
private theorem t1051_ok : checkShortTree certSigmaS1Tbl st_77 0 F [T,T,F,F,T] t1051 = true := rfl
private def t1048 : ShortTree := SN (some h1049) t1050 t1051
private theorem t1048_ok : checkShortTree certSigmaS1Tbl st_77 0 F [T,F,F,T] t1048 = true := checkShortTree_node_of h1049_ok t1050_ok t1051_ok
private def t1045 : ShortTree := SN (some h1046) t1047 t1048
private theorem t1045_ok : checkShortTree certSigmaS1Tbl st_77 0 F [F,F,T] t1045 = true := checkShortTree_node_of h1046_ok t1047_ok t1048_ok
private def t1052 : ShortTree := (PR 0 0)
private theorem t1052_ok : checkShortTree certSigmaS1Tbl st_77 0 F [T,F,T] t1052 = true := rfl
private def t1043 : ShortTree := SN (some h1044) t1045 t1052
private theorem t1043_ok : checkShortTree certSigmaS1Tbl st_77 0 F [F,T] t1043 = true := checkShortTree_node_of h1044_ok t1045_ok t1052_ok
private def t1053 : ShortTree := (PR 0 0)
private theorem t1053_ok : checkShortTree certSigmaS1Tbl st_77 0 F [T,T] t1053 = true := rfl
private def t1041 : ShortTree := SN (some h1042) t1043 t1053
private theorem t1041_ok : checkShortTree certSigmaS1Tbl st_77 0 F [T] t1041 = true := checkShortTree_node_of h1042_ok t1043_ok t1053_ok
private def t1033 : ShortTree := SN none t1034 t1041
private theorem t1033_ok : checkShortTree certSigmaS1Tbl st_77 0 F [] t1033 = true := checkShortTree_node_of rfl t1034_ok t1041_ok
private theorem st_77_ok : ∃ st mv, certSigmaS1Tbl.get 77 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_77) (mv := MF 0 F (LS (SW 362 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t1033) rfl (checkSigmaMove_freeze_of rfl rfl t1033_ok)

private def st_78 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F])] 0)
private def h1056 : HereWit := (DF 0)
private theorem h1056_ok : checkHereWit certSigmaS1Tbl st_78 0 [F] h1056 = true := rfl
private def t1057 : ShortTree := (PL 0 0)
private theorem t1057_ok : checkShortTree certSigmaS1Tbl st_78 0 T [F,F] t1057 = true := rfl
private def h1059 : HereWit := (DF 1)
private theorem h1059_ok : checkHereWit certSigmaS1Tbl st_78 0 [F,T] h1059 = true := rfl
private def t1060 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 332 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (HS (SW 347 1 2 0 0 [0,2,3,4,5,1,6]))) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) PF)))
private theorem t1060_ok : checkShortTree certSigmaS1Tbl st_78 0 T [F,T,F] t1060 = true := rfl
private def t1061 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (PL 0 0))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t1061_ok : checkShortTree certSigmaS1Tbl st_78 0 T [F,T,T] t1061 = true := rfl
private def t1058 : ShortTree := SN (some h1059) t1060 t1061
private theorem t1058_ok : checkShortTree certSigmaS1Tbl st_78 0 T [F,T] t1058 = true := checkShortTree_node_of h1059_ok t1060_ok t1061_ok
private def t1055 : ShortTree := SN (some h1056) t1057 t1058
private theorem t1055_ok : checkShortTree certSigmaS1Tbl st_78 0 T [F] t1055 = true := checkShortTree_node_of h1056_ok t1057_ok t1058_ok
private def t1062 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SL (HS (SW 365 1 2 0 0 [2,0,4,3,5,6,1])))) PF) PF)) PF) PF))) PF) PF))
private theorem t1062_ok : checkShortTree certSigmaS1Tbl st_78 0 T [T] t1062 = true := rfl
private def t1054 : ShortTree := SN none t1055 t1062
private theorem t1054_ok : checkShortTree certSigmaS1Tbl st_78 0 T [] t1054 = true := checkShortTree_node_of rfl t1055_ok t1062_ok
private theorem st_78_ok : ∃ st mv, certSigmaS1Tbl.get 78 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_78) (mv := MF 0 T (LS (SW 364 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t1054) rfl (checkSigmaMove_freeze_of rfl rfl t1054_ok)

private def st_79 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F])] 0)
private def h1065 : HereWit := (DF 0)
private theorem h1065_ok : checkHereWit certSigmaS1Tbl st_79 0 [F] h1065 = true := rfl
private def t1066 : ShortTree := (PR 0 0)
private theorem t1066_ok : checkShortTree certSigmaS1Tbl st_79 0 F [F,F] t1066 = true := rfl
private def h1068 : HereWit := (DF 0)
private theorem h1068_ok : checkHereWit certSigmaS1Tbl st_79 0 [T,F] h1068 = true := rfl
private def t1069 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF))) (PR 0 0)) PF))) PF)
private theorem t1069_ok : checkShortTree certSigmaS1Tbl st_79 0 F [F,T,F] t1069 = true := rfl
private def t1070 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (HS (SW 367 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 368 1 2 0 0 [2,0,4,3,5,6,1]))) (SL (DF 0)) PF)) PF))) PF) PF)) PF)
private theorem t1070_ok : checkShortTree certSigmaS1Tbl st_79 0 F [T,T,F] t1070 = true := rfl
private def t1067 : ShortTree := SN (some h1068) t1069 t1070
private theorem t1067_ok : checkShortTree certSigmaS1Tbl st_79 0 F [T,F] t1067 = true := checkShortTree_node_of h1068_ok t1069_ok t1070_ok
private def t1064 : ShortTree := SN (some h1065) t1066 t1067
private theorem t1064_ok : checkShortTree certSigmaS1Tbl st_79 0 F [F] t1064 = true := checkShortTree_node_of h1065_ok t1066_ok t1067_ok
private def t1071 : ShortTree := (PR 0 0)
private theorem t1071_ok : checkShortTree certSigmaS1Tbl st_79 0 F [T] t1071 = true := rfl
private def t1063 : ShortTree := SN none t1064 t1071
private theorem t1063_ok : checkShortTree certSigmaS1Tbl st_79 0 F [] t1063 = true := checkShortTree_node_of rfl t1064_ok t1071_ok
private theorem st_79_ok : ∃ st mv, certSigmaS1Tbl.get 79 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_79) (mv := MF 0 F (LS (SW 366 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t1063) rfl (checkSigmaMove_freeze_of rfl rfl t1063_ok)

private def st_80 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T] [F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F,F,T] [F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,F,F,T] [F,T,T,F,F,T,F,F,T])] 0)
private def h1074 : HereWit := (DF 0)
private theorem h1074_ok : checkHereWit certSigmaS1Tbl st_80 0 [F] h1074 = true := rfl
private def t1075 : ShortTree := (PR 0 0)
private theorem t1075_ok : checkShortTree certSigmaS1Tbl st_80 0 F [F,F] t1075 = true := rfl
private def h1077 : HereWit := (DF 0)
private theorem h1077_ok : checkHereWit certSigmaS1Tbl st_80 0 [T,F] h1077 = true := rfl
private def t1078 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) PF (SL (DF 0))) PF))) (PR 0 0)) PF))) PF)
private theorem t1078_ok : checkShortTree certSigmaS1Tbl st_80 0 F [F,T,F] t1078 = true := rfl
private def t1079 : ShortTree := (SN (some (DF 0)) (SN (some (HS (SW 356 1 2 0 0 [0,2,3,4,5,1,6]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) PF) (SN (some (DF 0)) (SN (some (HS (SW 370 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF))) PF) PF)) PF)
private theorem t1079_ok : checkShortTree certSigmaS1Tbl st_80 0 F [T,T,F] t1079 = true := rfl
private def t1076 : ShortTree := SN (some h1077) t1078 t1079
private theorem t1076_ok : checkShortTree certSigmaS1Tbl st_80 0 F [T,F] t1076 = true := checkShortTree_node_of h1077_ok t1078_ok t1079_ok
private def t1073 : ShortTree := SN (some h1074) t1075 t1076
private theorem t1073_ok : checkShortTree certSigmaS1Tbl st_80 0 F [F] t1073 = true := checkShortTree_node_of h1074_ok t1075_ok t1076_ok
private def t1080 : ShortTree := (PR 0 0)
private theorem t1080_ok : checkShortTree certSigmaS1Tbl st_80 0 F [T] t1080 = true := rfl
private def t1072 : ShortTree := SN none t1073 t1080
private theorem t1072_ok : checkShortTree certSigmaS1Tbl st_80 0 F [] t1072 = true := checkShortTree_node_of rfl t1073_ok t1080_ok
private theorem st_80_ok : ∃ st mv, certSigmaS1Tbl.get 80 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_80) (mv := MF 0 F (LS (SW 369 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t1072) rfl (checkSigmaMove_freeze_of rfl rfl t1072_ok)

private def st_81 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,F,F,T,F])] 0)
private def t1082 : ShortTree := (PL 0 0)
private theorem t1082_ok : checkShortTree certSigmaS1Tbl st_81 0 T [F] t1082 = true := rfl
private def h1084 : HereWit := (DF 0)
private theorem h1084_ok : checkHereWit certSigmaS1Tbl st_81 0 [T] h1084 = true := rfl
private def t1085 : ShortTree := (PL 0 0)
private theorem t1085_ok : checkShortTree certSigmaS1Tbl st_81 0 T [T,F] t1085 = true := rfl
private def h1087 : HereWit := (DF 0)
private theorem h1087_ok : checkHereWit certSigmaS1Tbl st_81 0 [T,T] h1087 = true := rfl
private def h1089 : HereWit := (DF 0)
private theorem h1089_ok : checkHereWit certSigmaS1Tbl st_81 0 [T,T,F] h1089 = true := rfl
private def h1091 : HereWit := (DF 0)
private theorem h1091_ok : checkHereWit certSigmaS1Tbl st_81 0 [T,T,F,F] h1091 = true := rfl
private def t1092 : ShortTree := PF
private theorem t1092_ok : checkShortTree certSigmaS1Tbl st_81 0 T [T,T,F,F,F] t1092 = true := rfl
private def t1093 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 372 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF))
private theorem t1093_ok : checkShortTree certSigmaS1Tbl st_81 0 T [T,T,F,F,T] t1093 = true := rfl
private def t1090 : ShortTree := SN (some h1091) t1092 t1093
private theorem t1090_ok : checkShortTree certSigmaS1Tbl st_81 0 T [T,T,F,F] t1090 = true := checkShortTree_node_of h1091_ok t1092_ok t1093_ok
private def t1094 : ShortTree := PF
private theorem t1094_ok : checkShortTree certSigmaS1Tbl st_81 0 T [T,T,F,T] t1094 = true := rfl
private def t1088 : ShortTree := SN (some h1089) t1090 t1094
private theorem t1088_ok : checkShortTree certSigmaS1Tbl st_81 0 T [T,T,F] t1088 = true := checkShortTree_node_of h1089_ok t1090_ok t1094_ok
private def t1095 : ShortTree := PF
private theorem t1095_ok : checkShortTree certSigmaS1Tbl st_81 0 T [T,T,T] t1095 = true := rfl
private def t1086 : ShortTree := SN (some h1087) t1088 t1095
private theorem t1086_ok : checkShortTree certSigmaS1Tbl st_81 0 T [T,T] t1086 = true := checkShortTree_node_of h1087_ok t1088_ok t1095_ok
private def t1083 : ShortTree := SN (some h1084) t1085 t1086
private theorem t1083_ok : checkShortTree certSigmaS1Tbl st_81 0 T [T] t1083 = true := checkShortTree_node_of h1084_ok t1085_ok t1086_ok
private def t1081 : ShortTree := SN none t1082 t1083
private theorem t1081_ok : checkShortTree certSigmaS1Tbl st_81 0 T [] t1081 = true := checkShortTree_node_of rfl t1082_ok t1083_ok
private theorem st_81_ok : ∃ st mv, certSigmaS1Tbl.get 81 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_81) (mv := MF 0 T (LS (SW 371 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t1081) rfl (checkSigmaMove_freeze_of rfl rfl t1081_ok)

private def st_82 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T] [F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T] [F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,F,F,T,F,T] [F,T,T,F,F,T,F,F,T,F,T])] 0)
private def t1097 : ShortTree := (PL 0 0)
private theorem t1097_ok : checkShortTree certSigmaS1Tbl st_82 0 T [F] t1097 = true := rfl
private def h1099 : HereWit := (DF 0)
private theorem h1099_ok : checkHereWit certSigmaS1Tbl st_82 0 [T] h1099 = true := rfl
private def h1101 : HereWit := (DF 0)
private theorem h1101_ok : checkHereWit certSigmaS1Tbl st_82 0 [T,F] h1101 = true := rfl
private def h1103 : HereWit := (DF 0)
private theorem h1103_ok : checkHereWit certSigmaS1Tbl st_82 0 [T,F,F] h1103 = true := rfl
private def t1104 : ShortTree := PF
private theorem t1104_ok : checkShortTree certSigmaS1Tbl st_82 0 T [T,F,F,F] t1104 = true := rfl
private def h1106 : HereWit := (DF 0)
private theorem h1106_ok : checkHereWit certSigmaS1Tbl st_82 0 [T,F,F,T] h1106 = true := rfl
private def t1107 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 374 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t1107_ok : checkShortTree certSigmaS1Tbl st_82 0 T [T,F,F,T,F] t1107 = true := rfl
private def t1108 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SL (DF 0)))) PF) PF)) PF) PF)
private theorem t1108_ok : checkShortTree certSigmaS1Tbl st_82 0 T [T,F,F,T,T] t1108 = true := rfl
private def t1105 : ShortTree := SN (some h1106) t1107 t1108
private theorem t1105_ok : checkShortTree certSigmaS1Tbl st_82 0 T [T,F,F,T] t1105 = true := checkShortTree_node_of h1106_ok t1107_ok t1108_ok
private def t1102 : ShortTree := SN (some h1103) t1104 t1105
private theorem t1102_ok : checkShortTree certSigmaS1Tbl st_82 0 T [T,F,F] t1102 = true := checkShortTree_node_of h1103_ok t1104_ok t1105_ok
private def t1109 : ShortTree := (PL 0 0)
private theorem t1109_ok : checkShortTree certSigmaS1Tbl st_82 0 T [T,F,T] t1109 = true := rfl
private def t1100 : ShortTree := SN (some h1101) t1102 t1109
private theorem t1100_ok : checkShortTree certSigmaS1Tbl st_82 0 T [T,F] t1100 = true := checkShortTree_node_of h1101_ok t1102_ok t1109_ok
private def t1110 : ShortTree := (PL 0 0)
private theorem t1110_ok : checkShortTree certSigmaS1Tbl st_82 0 T [T,T] t1110 = true := rfl
private def t1098 : ShortTree := SN (some h1099) t1100 t1110
private theorem t1098_ok : checkShortTree certSigmaS1Tbl st_82 0 T [T] t1098 = true := checkShortTree_node_of h1099_ok t1100_ok t1110_ok
private def t1096 : ShortTree := SN none t1097 t1098
private theorem t1096_ok : checkShortTree certSigmaS1Tbl st_82 0 T [] t1096 = true := checkShortTree_node_of rfl t1097_ok t1098_ok
private theorem st_82_ok : ∃ st mv, certSigmaS1Tbl.get 82 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_82) (mv := MF 0 T (LS (SW 373 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t1096) rfl (checkSigmaMove_freeze_of rfl rfl t1096_ok)

private def st_83 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T] [F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T] [F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,F,F,T,F,T,T] [F,T,T,F,F,T,F,F,T,F,T,T])] 0)
private def h1113 : HereWit := (DF 0)
private theorem h1113_ok : checkHereWit certSigmaS1Tbl st_83 0 [F] h1113 = true := rfl
private def h1115 : HereWit := (DF 0)
private theorem h1115_ok : checkHereWit certSigmaS1Tbl st_83 0 [F,F] h1115 = true := rfl
private def t1116 : ShortTree := PF
private theorem t1116_ok : checkShortTree certSigmaS1Tbl st_83 0 T [F,F,F] t1116 = true := rfl
private def h1118 : HereWit := (DF 0)
private theorem h1118_ok : checkHereWit certSigmaS1Tbl st_83 0 [F,F,T] h1118 = true := rfl
private def t1119 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 245 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) PF)))
private theorem t1119_ok : checkShortTree certSigmaS1Tbl st_83 0 T [F,F,T,F] t1119 = true := rfl
private def t1120 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF)
private theorem t1120_ok : checkShortTree certSigmaS1Tbl st_83 0 T [F,F,T,T] t1120 = true := rfl
private def t1117 : ShortTree := SN (some h1118) t1119 t1120
private theorem t1117_ok : checkShortTree certSigmaS1Tbl st_83 0 T [F,F,T] t1117 = true := checkShortTree_node_of h1118_ok t1119_ok t1120_ok
private def t1114 : ShortTree := SN (some h1115) t1116 t1117
private theorem t1114_ok : checkShortTree certSigmaS1Tbl st_83 0 T [F,F] t1114 = true := checkShortTree_node_of h1115_ok t1116_ok t1117_ok
private def t1121 : ShortTree := (PL 0 0)
private theorem t1121_ok : checkShortTree certSigmaS1Tbl st_83 0 T [F,T] t1121 = true := rfl
private def t1112 : ShortTree := SN (some h1113) t1114 t1121
private theorem t1112_ok : checkShortTree certSigmaS1Tbl st_83 0 T [F] t1112 = true := checkShortTree_node_of h1113_ok t1114_ok t1121_ok
private def t1122 : ShortTree := (PL 0 0)
private theorem t1122_ok : checkShortTree certSigmaS1Tbl st_83 0 T [T] t1122 = true := rfl
private def t1111 : ShortTree := SN none t1112 t1122
private theorem t1111_ok : checkShortTree certSigmaS1Tbl st_83 0 T [] t1111 = true := checkShortTree_node_of rfl t1112_ok t1122_ok
private theorem st_83_ok : ∃ st mv, certSigmaS1Tbl.get 83 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_83) (mv := MF 0 T (LS (SW 375 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t1111) rfl (checkSigmaMove_freeze_of rfl rfl t1111_ok)

private def sl16 : List SigmaMove := [
  (MF 0 T (LS (SW 376 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)) (PL 0 0)))
]
private theorem sl16_ok : checkSigmaMoveSlice certSigmaS1Tbl 84 sl16 = true := rfl

private def sl17 : List SigmaMove := [
  (MF 0 T (LS (SW 377 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)))
]
private theorem sl17_ok : checkSigmaMoveSlice certSigmaS1Tbl 85 sl17 = true := rfl

private def sl18 : List SigmaMove := [
  (MF 0 T (LS (SW 378 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (PL 0 0))) PF) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))))
]
private theorem sl18_ok : checkSigmaMoveSlice certSigmaS1Tbl 86 sl18 = true := rfl

private def st_87 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T] [F,T,T,F,F,T,F,T]),(SF [0,0] [[F,T,T,F,F,T,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F,T] [F,T,T,F,F,T,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,F,T] [F,T,T,F,F,T,F,T])] 0)
private def t1123 : ShortTree := (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 380 1 2 0 0 [2,0,4,3,5,6,1]))) (SL (DF 0)) (SL (DF 0)))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0)))
private theorem t1123_ok : checkShortTree certSigmaS1Tbl st_87 0 T [] t1123 = true := rfl
private theorem st_87_ok : ∃ st mv, certSigmaS1Tbl.get 87 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_87) (mv := MF 0 T (LS (SW 379 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t1123) rfl (checkSigmaMove_freeze_of rfl rfl t1123_ok)

private def st_88 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T] [F,T,T,F,F,T,F,T,T]),(SF [0,0] [[F,T,T,F,F,T,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F,T,T] [F,T,T,F,F,T,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,F,T,T] [F,T,T,F,F,T,F,T,T])] 0)
private def t1124 : ShortTree := (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 282 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF))) PF) (PR 0 0))) (PR 0 0)) (PR 0 0)))
private theorem t1124_ok : checkShortTree certSigmaS1Tbl st_88 0 F [] t1124 = true := rfl
private theorem st_88_ok : ∃ st mv, certSigmaS1Tbl.get 88 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_88) (mv := MF 0 F (LS (SW 381 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t1124) rfl (checkSigmaMove_freeze_of rfl rfl t1124_ok)

private def st_89 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,T,T,F])] 0)
private def t1125 : ShortTree := (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (HS (SW 370 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF))) PF) (PR 0 0))) (PR 0 0)) (PR 0 0)))
private theorem t1125_ok : checkShortTree certSigmaS1Tbl st_89 0 F [] t1125 = true := rfl
private theorem st_89_ok : ∃ st mv, certSigmaS1Tbl.get 89 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_89) (mv := MF 0 F (LS (SW 382 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t1125) rfl (checkSigmaMove_freeze_of rfl rfl t1125_ok)

private def st_90 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,T,T,F,F])] 0)
private def t1126 : ShortTree := (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 384 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF))) PF) (PR 0 0))) (PR 0 0)) (PR 0 0)))
private theorem t1126_ok : checkShortTree certSigmaS1Tbl st_90 0 F [] t1126 = true := rfl
private theorem st_90_ok : ∃ st mv, certSigmaS1Tbl.get 90 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_90) (mv := MF 0 F (LS (SW 383 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t1126) rfl (checkSigmaMove_freeze_of rfl rfl t1126_ok)

private def st_91 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,F,T,T,F,F,T] [F,T,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,F,T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,F,T,T,F,F,T] [F,T,T,F,F,T,F,T,T,F,F,T])] 0)
private def t1127 : ShortTree := (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 386 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF))) PF) (PR 0 0))) (PR 0 0)) (PR 0 0)))
private theorem t1127_ok : checkShortTree certSigmaS1Tbl st_91 0 F [] t1127 = true := rfl
private theorem st_91_ok : ∃ st mv, certSigmaS1Tbl.get 91 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_91) (mv := MF 0 F (LS (SW 385 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t1127) rfl (checkSigmaMove_freeze_of rfl rfl t1127_ok)

private def st_92 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T,T]),(SF [0,0] [[F,T,T,F,F,T,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T,T])] 0)
private def h1130 : HereWit := (DF 0)
private theorem h1130_ok : checkHereWit certSigmaS1Tbl st_92 0 [F] h1130 = true := rfl
private def h1132 : HereWit := (DF 0)
private theorem h1132_ok : checkHereWit certSigmaS1Tbl st_92 0 [F,F] h1132 = true := rfl
private def t1133 : ShortTree := PF
private theorem t1133_ok : checkShortTree certSigmaS1Tbl st_92 0 T [F,F,F] t1133 = true := rfl
private def h1135 : HereWit := (DF 0)
private theorem h1135_ok : checkHereWit certSigmaS1Tbl st_92 0 [F,F,T] h1135 = true := rfl
private def h1137 : HereWit := (DF 0)
private theorem h1137_ok : checkHereWit certSigmaS1Tbl st_92 0 [F,F,T,F] h1137 = true := rfl
private def t1138 : ShortTree := (SN (some (DF 0)) PF (SN (some (HS (SW 218 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 230 1 2 0 0 [0,2,3,4,5,1,6])))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF) PF)))
private theorem t1138_ok : checkShortTree certSigmaS1Tbl st_92 0 T [F,F,T,F,F] t1138 = true := rfl
private def t1139 : ShortTree := (PL 0 0)
private theorem t1139_ok : checkShortTree certSigmaS1Tbl st_92 0 T [F,F,T,F,T] t1139 = true := rfl
private def t1136 : ShortTree := SN (some h1137) t1138 t1139
private theorem t1136_ok : checkShortTree certSigmaS1Tbl st_92 0 T [F,F,T,F] t1136 = true := checkShortTree_node_of h1137_ok t1138_ok t1139_ok
private def t1140 : ShortTree := (PL 0 0)
private theorem t1140_ok : checkShortTree certSigmaS1Tbl st_92 0 T [F,F,T,T] t1140 = true := rfl
private def t1134 : ShortTree := SN (some h1135) t1136 t1140
private theorem t1134_ok : checkShortTree certSigmaS1Tbl st_92 0 T [F,F,T] t1134 = true := checkShortTree_node_of h1135_ok t1136_ok t1140_ok
private def t1131 : ShortTree := SN (some h1132) t1133 t1134
private theorem t1131_ok : checkShortTree certSigmaS1Tbl st_92 0 T [F,F] t1131 = true := checkShortTree_node_of h1132_ok t1133_ok t1134_ok
private def t1141 : ShortTree := (PL 0 0)
private theorem t1141_ok : checkShortTree certSigmaS1Tbl st_92 0 T [F,T] t1141 = true := rfl
private def t1129 : ShortTree := SN (some h1130) t1131 t1141
private theorem t1129_ok : checkShortTree certSigmaS1Tbl st_92 0 T [F] t1129 = true := checkShortTree_node_of h1130_ok t1131_ok t1141_ok
private def t1142 : ShortTree := (PL 0 0)
private theorem t1142_ok : checkShortTree certSigmaS1Tbl st_92 0 T [T] t1142 = true := rfl
private def t1128 : ShortTree := SN none t1129 t1142
private theorem t1128_ok : checkShortTree certSigmaS1Tbl st_92 0 T [] t1128 = true := checkShortTree_node_of rfl t1129_ok t1142_ok
private theorem st_92_ok : ∃ st mv, certSigmaS1Tbl.get 92 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_92) (mv := MF 0 T (LS (SW 387 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t1128) rfl (checkSigmaMove_freeze_of rfl rfl t1128_ok)

private def st_93 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F] [F,T,T,F,F,T,T,F]),(SF [0,0] [[F,T,T,F,F,T,T,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,T,F] [F,T,T,F,F,T,T,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,T,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,T,F] [F,T,T,F,F,T,T,F])] 0)
private def h1145 : HereWit := (DF 0)
private theorem h1145_ok : checkHereWit certSigmaS1Tbl st_93 0 [F] h1145 = true := rfl
private def t1146 : ShortTree := (PL 0 0)
private theorem t1146_ok : checkShortTree certSigmaS1Tbl st_93 0 T [F,F] t1146 = true := rfl
private def h1148 : HereWit := (DF 0)
private theorem h1148_ok : checkHereWit certSigmaS1Tbl st_93 0 [F,T] h1148 = true := rfl
private def h1150 : HereWit := (DF 0)
private theorem h1150_ok : checkHereWit certSigmaS1Tbl st_93 0 [F,T,F] h1150 = true := rfl
private def h1152 : HereWit := (DF 0)
private theorem h1152_ok : checkHereWit certSigmaS1Tbl st_93 0 [F,T,F,F] h1152 = true := rfl
private def t1153 : ShortTree := PF
private theorem t1153_ok : checkShortTree certSigmaS1Tbl st_93 0 T [F,T,F,F,F] t1153 = true := rfl
private def h1155 : HereWit := (HS (SW 306 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h1155_ok : checkHereWit certSigmaS1Tbl st_93 0 [F,T,F,F,T] h1155 = true := rfl
private def t1156 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 316 1 2 0 0 [0,2,3,4,5,1,6]))) (SL (DF 0)) (SL (DF 0)))) PF) PF)))
private theorem t1156_ok : checkShortTree certSigmaS1Tbl st_93 0 T [F,T,F,F,T,F] t1156 = true := rfl
private def t1157 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF) PF)
private theorem t1157_ok : checkShortTree certSigmaS1Tbl st_93 0 T [F,T,F,F,T,T] t1157 = true := rfl
private def t1154 : ShortTree := SN (some h1155) t1156 t1157
private theorem t1154_ok : checkShortTree certSigmaS1Tbl st_93 0 T [F,T,F,F,T] t1154 = true := checkShortTree_node_of h1155_ok t1156_ok t1157_ok
private def t1151 : ShortTree := SN (some h1152) t1153 t1154
private theorem t1151_ok : checkShortTree certSigmaS1Tbl st_93 0 T [F,T,F,F] t1151 = true := checkShortTree_node_of h1152_ok t1153_ok t1154_ok
private def t1158 : ShortTree := (PL 0 0)
private theorem t1158_ok : checkShortTree certSigmaS1Tbl st_93 0 T [F,T,F,T] t1158 = true := rfl
private def t1149 : ShortTree := SN (some h1150) t1151 t1158
private theorem t1149_ok : checkShortTree certSigmaS1Tbl st_93 0 T [F,T,F] t1149 = true := checkShortTree_node_of h1150_ok t1151_ok t1158_ok
private def t1159 : ShortTree := (PL 0 0)
private theorem t1159_ok : checkShortTree certSigmaS1Tbl st_93 0 T [F,T,T] t1159 = true := rfl
private def t1147 : ShortTree := SN (some h1148) t1149 t1159
private theorem t1147_ok : checkShortTree certSigmaS1Tbl st_93 0 T [F,T] t1147 = true := checkShortTree_node_of h1148_ok t1149_ok t1159_ok
private def t1144 : ShortTree := SN (some h1145) t1146 t1147
private theorem t1144_ok : checkShortTree certSigmaS1Tbl st_93 0 T [F] t1144 = true := checkShortTree_node_of h1145_ok t1146_ok t1147_ok
private def t1160 : ShortTree := (PL 0 0)
private theorem t1160_ok : checkShortTree certSigmaS1Tbl st_93 0 T [T] t1160 = true := rfl
private def t1143 : ShortTree := SN none t1144 t1160
private theorem t1143_ok : checkShortTree certSigmaS1Tbl st_93 0 T [] t1143 = true := checkShortTree_node_of rfl t1144_ok t1160_ok
private theorem st_93_ok : ∃ st mv, certSigmaS1Tbl.get 93 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_93) (mv := MF 0 T (LS (SW 388 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t1143) rfl (checkSigmaMove_freeze_of rfl rfl t1143_ok)

private def st_94 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F] [F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,T,F,F] [F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,T,F,F] [F,T,T,F,F,T,T,F,F])] 0)
private def t1162 : ShortTree := (PR 0 0)
private theorem t1162_ok : checkShortTree certSigmaS1Tbl st_94 0 F [F] t1162 = true := rfl
private def h1164 : HereWit := (DF 0)
private theorem h1164_ok : checkHereWit certSigmaS1Tbl st_94 0 [T] h1164 = true := rfl
private def h1166 : HereWit := (DF 0)
private theorem h1166_ok : checkHereWit certSigmaS1Tbl st_94 0 [F,T] h1166 = true := rfl
private def h1168 : HereWit := (DF 0)
private theorem h1168_ok : checkHereWit certSigmaS1Tbl st_94 0 [F,F,T] h1168 = true := rfl
private def t1169 : ShortTree := PF
private theorem t1169_ok : checkShortTree certSigmaS1Tbl st_94 0 F [F,F,F,T] t1169 = true := rfl
private def h1171 : HereWit := (HS (SW 390 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h1171_ok : checkHereWit certSigmaS1Tbl st_94 0 [T,F,F,T] h1171 = true := rfl
private def t1172 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF))) PF)
private theorem t1172_ok : checkShortTree certSigmaS1Tbl st_94 0 F [F,T,F,F,T] t1172 = true := rfl
private def t1173 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 391 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SL (DF 0)) PF) (PR 0 0))) PF) PF)) PF)
private theorem t1173_ok : checkShortTree certSigmaS1Tbl st_94 0 F [T,T,F,F,T] t1173 = true := rfl
private def t1170 : ShortTree := SN (some h1171) t1172 t1173
private theorem t1170_ok : checkShortTree certSigmaS1Tbl st_94 0 F [T,F,F,T] t1170 = true := checkShortTree_node_of h1171_ok t1172_ok t1173_ok
private def t1167 : ShortTree := SN (some h1168) t1169 t1170
private theorem t1167_ok : checkShortTree certSigmaS1Tbl st_94 0 F [F,F,T] t1167 = true := checkShortTree_node_of h1168_ok t1169_ok t1170_ok
private def t1174 : ShortTree := (PR 0 0)
private theorem t1174_ok : checkShortTree certSigmaS1Tbl st_94 0 F [T,F,T] t1174 = true := rfl
private def t1165 : ShortTree := SN (some h1166) t1167 t1174
private theorem t1165_ok : checkShortTree certSigmaS1Tbl st_94 0 F [F,T] t1165 = true := checkShortTree_node_of h1166_ok t1167_ok t1174_ok
private def t1175 : ShortTree := (PR 0 0)
private theorem t1175_ok : checkShortTree certSigmaS1Tbl st_94 0 F [T,T] t1175 = true := rfl
private def t1163 : ShortTree := SN (some h1164) t1165 t1175
private theorem t1163_ok : checkShortTree certSigmaS1Tbl st_94 0 F [T] t1163 = true := checkShortTree_node_of h1164_ok t1165_ok t1175_ok
private def t1161 : ShortTree := SN none t1162 t1163
private theorem t1161_ok : checkShortTree certSigmaS1Tbl st_94 0 F [] t1161 = true := checkShortTree_node_of rfl t1162_ok t1163_ok
private theorem st_94_ok : ∃ st mv, certSigmaS1Tbl.get 94 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_94) (mv := MF 0 F (LS (SW 389 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t1161) rfl (checkSigmaMove_freeze_of rfl rfl t1161_ok)

private def st_95 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T] [F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T] [F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T] [F,T,T,F,F,T,T,F,F,T])] 0)
private def t1177 : ShortTree := (PR 0 0)
private theorem t1177_ok : checkShortTree certSigmaS1Tbl st_95 0 F [F] t1177 = true := rfl
private def h1179 : HereWit := (DF 0)
private theorem h1179_ok : checkHereWit certSigmaS1Tbl st_95 0 [T] h1179 = true := rfl
private def h1181 : HereWit := (DF 0)
private theorem h1181_ok : checkHereWit certSigmaS1Tbl st_95 0 [F,T] h1181 = true := rfl
private def h1183 : HereWit := (HS (SW 204 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h1183_ok : checkHereWit certSigmaS1Tbl st_95 0 [F,F,T] h1183 = true := rfl
private def t1184 : ShortTree := PF
private theorem t1184_ok : checkShortTree certSigmaS1Tbl st_95 0 F [F,F,F,T] t1184 = true := rfl
private def h1186 : HereWit := (DF 0)
private theorem h1186_ok : checkHereWit certSigmaS1Tbl st_95 0 [T,F,F,T] h1186 = true := rfl
private def t1187 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF))) PF)
private theorem t1187_ok : checkShortTree certSigmaS1Tbl st_95 0 F [F,T,F,F,T] t1187 = true := rfl
private def t1188 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 252 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (PR 0 0))) PF) PF)) PF)
private theorem t1188_ok : checkShortTree certSigmaS1Tbl st_95 0 F [T,T,F,F,T] t1188 = true := rfl
private def t1185 : ShortTree := SN (some h1186) t1187 t1188
private theorem t1185_ok : checkShortTree certSigmaS1Tbl st_95 0 F [T,F,F,T] t1185 = true := checkShortTree_node_of h1186_ok t1187_ok t1188_ok
private def t1182 : ShortTree := SN (some h1183) t1184 t1185
private theorem t1182_ok : checkShortTree certSigmaS1Tbl st_95 0 F [F,F,T] t1182 = true := checkShortTree_node_of h1183_ok t1184_ok t1185_ok
private def t1189 : ShortTree := (PR 0 0)
private theorem t1189_ok : checkShortTree certSigmaS1Tbl st_95 0 F [T,F,T] t1189 = true := rfl
private def t1180 : ShortTree := SN (some h1181) t1182 t1189
private theorem t1180_ok : checkShortTree certSigmaS1Tbl st_95 0 F [F,T] t1180 = true := checkShortTree_node_of h1181_ok t1182_ok t1189_ok
private def t1190 : ShortTree := (PR 0 0)
private theorem t1190_ok : checkShortTree certSigmaS1Tbl st_95 0 F [T,T] t1190 = true := rfl
private def t1178 : ShortTree := SN (some h1179) t1180 t1190
private theorem t1178_ok : checkShortTree certSigmaS1Tbl st_95 0 F [T] t1178 = true := checkShortTree_node_of h1179_ok t1180_ok t1190_ok
private def t1176 : ShortTree := SN none t1177 t1178
private theorem t1176_ok : checkShortTree certSigmaS1Tbl st_95 0 F [] t1176 = true := checkShortTree_node_of rfl t1177_ok t1178_ok
private theorem st_95_ok : ∃ st mv, certSigmaS1Tbl.get 95 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_95) (mv := MF 0 F (LS (SW 392 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t1176) rfl (checkSigmaMove_freeze_of rfl rfl t1176_ok)

theorem sigmaS1P0_ok :
    ∀ i, 0 ≤ i → i < 96 →
      ∃ st mv, certSigmaS1Tbl.get i = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 48
  · 
    by_cases h1 : i < 24
    · 
      by_cases h2 : i < 12
      · 
        by_cases h3 : i < 6
        · 
          by_cases h4 : i < 3
          · 
            by_cases h5 : i < 1
            · exact (by omega : 0 = i) ▸ st_0_ok
            · 
              by_cases h6 : i < 2
              · exact (by omega : 1 = i) ▸ st_1_ok
              · exact (by omega : 2 = i) ▸ st_2_ok
          · 
            by_cases h7 : i < 4
            · exact (by omega : 3 = i) ▸ st_3_ok
            · 
              by_cases h8 : i < 5
              · exact (by omega : 4 = i) ▸ st_4_ok
              · exact (by omega : 5 = i) ▸ st_5_ok
        · 
          by_cases h9 : i < 9
          · 
            by_cases h10 : i < 7
            · exact (by omega : 6 = i) ▸ st_6_ok
            · 
              by_cases h11 : i < 8
              · exact (by omega : 7 = i) ▸ st_7_ok
              · exact (by omega : 8 = i) ▸ st_8_ok
          · 
            by_cases h12 : i < 10
            · exact (by omega : 9 = i) ▸ st_9_ok
            · 
              by_cases h13 : i < 11
              · exact (by omega : 10 = i) ▸ st_10_ok
              · exact (by omega : 11 = i) ▸ st_11_ok
      · 
        by_cases h14 : i < 18
        · 
          by_cases h15 : i < 15
          · 
            by_cases h16 : i < 13
            · exact (by omega : 12 = i) ▸ st_12_ok
            · 
              by_cases h17 : i < 14
              · exact (by omega : 13 = i) ▸ st_13_ok
              · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 15; omega)
          · 
            by_cases h18 : i < 16
            · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 16; omega)
            · 
              by_cases h19 : i < 17
              · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 17; omega)
              · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 18; omega)
        · 
          by_cases h20 : i < 21
          · 
            by_cases h21 : i < 19
            · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 19; omega)
            · 
              by_cases h22 : i < 20
              · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 20; omega)
              · exact (by omega : 20 = i) ▸ st_20_ok
          · 
            by_cases h23 : i < 22
            · exact (by omega : 21 = i) ▸ st_21_ok
            · 
              by_cases h24 : i < 23
              · exact (by omega : 22 = i) ▸ st_22_ok
              · exact (by omega : 23 = i) ▸ st_23_ok
    · 
      by_cases h25 : i < 36
      · 
        by_cases h26 : i < 30
        · 
          by_cases h27 : i < 27
          · 
            by_cases h28 : i < 25
            · exact (by omega : 24 = i) ▸ st_24_ok
            · 
              by_cases h29 : i < 26
              · exact (by omega : 25 = i) ▸ st_25_ok
              · exact (by omega : 26 = i) ▸ st_26_ok
          · 
            by_cases h30 : i < 28
            · exact (by omega : 27 = i) ▸ st_27_ok
            · 
              by_cases h31 : i < 29
              · exact (by omega : 28 = i) ▸ st_28_ok
              · exact (by omega : 29 = i) ▸ st_29_ok
        · 
          by_cases h32 : i < 33
          · 
            by_cases h33 : i < 31
            · exact (by omega : 30 = i) ▸ st_30_ok
            · 
              by_cases h34 : i < 32
              · exact (by omega : 31 = i) ▸ st_31_ok
              · exact (by omega : 32 = i) ▸ st_32_ok
          · 
            by_cases h35 : i < 34
            · exact (by omega : 33 = i) ▸ st_33_ok
            · 
              by_cases h36 : i < 35
              · exact (by omega : 34 = i) ▸ st_34_ok
              · exact (by omega : 35 = i) ▸ st_35_ok
      · 
        by_cases h37 : i < 42
        · 
          by_cases h38 : i < 39
          · 
            by_cases h39 : i < 37
            · exact (by omega : 36 = i) ▸ st_36_ok
            · 
              by_cases h40 : i < 38
              · exact (by omega : 37 = i) ▸ st_37_ok
              · exact (by omega : 38 = i) ▸ st_38_ok
          · 
            by_cases h41 : i < 40
            · exact (by omega : 39 = i) ▸ st_39_ok
            · 
              by_cases h42 : i < 41
              · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 41; omega)
              · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 42; omega)
        · 
          by_cases h43 : i < 45
          · 
            by_cases h44 : i < 43
            · exact (by omega : 42 = i) ▸ st_42_ok
            · 
              by_cases h45 : i < 44
              · exact (by omega : 43 = i) ▸ st_43_ok
              · exact (by omega : 44 = i) ▸ st_44_ok
          · 
            by_cases h46 : i < 46
            · exact (by omega : 45 = i) ▸ st_45_ok
            · 
              by_cases h47 : i < 47
              · exact (by omega : 46 = i) ▸ st_46_ok
              · exact (by omega : 47 = i) ▸ st_47_ok
  · 
    by_cases h48 : i < 72
    · 
      by_cases h49 : i < 60
      · 
        by_cases h50 : i < 54
        · 
          by_cases h51 : i < 51
          · 
            by_cases h52 : i < 49
            · exact (by omega : 48 = i) ▸ st_48_ok
            · 
              by_cases h53 : i < 50
              · exact (by omega : 49 = i) ▸ st_49_ok
              · exact (by omega : 50 = i) ▸ st_50_ok
          · 
            by_cases h54 : i < 52
            · exact (by omega : 51 = i) ▸ st_51_ok
            · 
              by_cases h55 : i < 53
              · exact (by omega : 52 = i) ▸ st_52_ok
              · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 54; omega)
        · 
          by_cases h56 : i < 57
          · 
            by_cases h57 : i < 55
            · exact sigma_step_of_checkMoveSlice sl9_ok i (by omega) (by change i < 55; omega)
            · 
              by_cases h58 : i < 56
              · exact sigma_step_of_checkMoveSlice sl10_ok i (by omega) (by change i < 56; omega)
              · exact sigma_step_of_checkMoveSlice sl11_ok i (by omega) (by change i < 57; omega)
          · 
            by_cases h59 : i < 58
            · exact sigma_step_of_checkMoveSlice sl12_ok i (by omega) (by change i < 58; omega)
            · 
              by_cases h60 : i < 59
              · exact sigma_step_of_checkMoveSlice sl13_ok i (by omega) (by change i < 59; omega)
              · exact sigma_step_of_checkMoveSlice sl14_ok i (by omega) (by change i < 60; omega)
      · 
        by_cases h61 : i < 66
        · 
          by_cases h62 : i < 63
          · 
            by_cases h63 : i < 61
            · exact sigma_step_of_checkMoveSlice sl15_ok i (by omega) (by change i < 61; omega)
            · 
              by_cases h64 : i < 62
              · exact (by omega : 61 = i) ▸ st_61_ok
              · exact (by omega : 62 = i) ▸ st_62_ok
          · 
            by_cases h65 : i < 64
            · exact (by omega : 63 = i) ▸ st_63_ok
            · 
              by_cases h66 : i < 65
              · exact (by omega : 64 = i) ▸ st_64_ok
              · exact (by omega : 65 = i) ▸ st_65_ok
        · 
          by_cases h67 : i < 69
          · 
            by_cases h68 : i < 67
            · exact (by omega : 66 = i) ▸ st_66_ok
            · 
              by_cases h69 : i < 68
              · exact (by omega : 67 = i) ▸ st_67_ok
              · exact (by omega : 68 = i) ▸ st_68_ok
          · 
            by_cases h70 : i < 70
            · exact (by omega : 69 = i) ▸ st_69_ok
            · 
              by_cases h71 : i < 71
              · exact (by omega : 70 = i) ▸ st_70_ok
              · exact (by omega : 71 = i) ▸ st_71_ok
    · 
      by_cases h72 : i < 84
      · 
        by_cases h73 : i < 78
        · 
          by_cases h74 : i < 75
          · 
            by_cases h75 : i < 73
            · exact (by omega : 72 = i) ▸ st_72_ok
            · 
              by_cases h76 : i < 74
              · exact (by omega : 73 = i) ▸ st_73_ok
              · exact (by omega : 74 = i) ▸ st_74_ok
          · 
            by_cases h77 : i < 76
            · exact (by omega : 75 = i) ▸ st_75_ok
            · 
              by_cases h78 : i < 77
              · exact (by omega : 76 = i) ▸ st_76_ok
              · exact (by omega : 77 = i) ▸ st_77_ok
        · 
          by_cases h79 : i < 81
          · 
            by_cases h80 : i < 79
            · exact (by omega : 78 = i) ▸ st_78_ok
            · 
              by_cases h81 : i < 80
              · exact (by omega : 79 = i) ▸ st_79_ok
              · exact (by omega : 80 = i) ▸ st_80_ok
          · 
            by_cases h82 : i < 82
            · exact (by omega : 81 = i) ▸ st_81_ok
            · 
              by_cases h83 : i < 83
              · exact (by omega : 82 = i) ▸ st_82_ok
              · exact (by omega : 83 = i) ▸ st_83_ok
      · 
        by_cases h84 : i < 90
        · 
          by_cases h85 : i < 87
          · 
            by_cases h86 : i < 85
            · exact sigma_step_of_checkMoveSlice sl16_ok i (by omega) (by change i < 85; omega)
            · 
              by_cases h87 : i < 86
              · exact sigma_step_of_checkMoveSlice sl17_ok i (by omega) (by change i < 86; omega)
              · exact sigma_step_of_checkMoveSlice sl18_ok i (by omega) (by change i < 87; omega)
          · 
            by_cases h88 : i < 88
            · exact (by omega : 87 = i) ▸ st_87_ok
            · 
              by_cases h89 : i < 89
              · exact (by omega : 88 = i) ▸ st_88_ok
              · exact (by omega : 89 = i) ▸ st_89_ok
        · 
          by_cases h90 : i < 93
          · 
            by_cases h91 : i < 91
            · exact (by omega : 90 = i) ▸ st_90_ok
            · 
              by_cases h92 : i < 92
              · exact (by omega : 91 = i) ▸ st_91_ok
              · exact (by omega : 92 = i) ▸ st_92_ok
          · 
            by_cases h93 : i < 94
            · exact (by omega : 93 = i) ▸ st_93_ok
            · 
              by_cases h94 : i < 95
              · exact (by omega : 94 = i) ▸ st_94_ok
              · exact (by omega : 95 = i) ▸ st_95_ok

end SigmaS1P0

end XYXAvoid
