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
# Pure-Kernel `W_sigma` Verification Part 20 for `S1` (states 1927..1973)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS1P20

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

private def st_1927 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F])] 3)
private def t1 : ShortTree := (PL 8 0)
private theorem t1_ok : checkShortTree certSigmaS1Tbl st_1927 2 T [F] t1 = true := rfl
private def h3 : HereWit := (HS (SW 2762 0 1 0 0 [0,3,1,2,4,5,7,6]))
private theorem h3_ok : checkHereWit certSigmaS1Tbl st_1927 2 [T] h3 = true := rfl
private def h5 : HereWit := (DF 8)
private theorem h5_ok : checkHereWit certSigmaS1Tbl st_1927 2 [T,F] h5 = true := rfl
private def t6 : ShortTree := (PL 8 0)
private theorem t6_ok : checkShortTree certSigmaS1Tbl st_1927 2 T [T,F,F] t6 = true := rfl
private def h8 : HereWit := (DF 3)
private theorem h8_ok : checkHereWit certSigmaS1Tbl st_1927 2 [T,F,T] h8 = true := rfl
private def t9 : ShortTree := PF
private theorem t9_ok : checkShortTree certSigmaS1Tbl st_1927 2 T [T,F,T,F] t9 = true := rfl
private def h11 : HereWit := (DF 8)
private theorem h11_ok : checkHereWit certSigmaS1Tbl st_1927 2 [T,F,T,T] h11 = true := rfl
private def t12 : ShortTree := (SN (some (HS (SW 2166 0 1 0 0 [0,3,1,2,4,5,7,6]))) (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (HS (SW 2167 0 1 0 0 [0,3,1,2,4,5,7,6]))) (SL (DF 3)) PF) PF))) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (SL (HS (SW 2168 0 1 0 0 [0,3,1,2,4,5,7,6]))) PF)) PF) PF))) PF)
private theorem t12_ok : checkShortTree certSigmaS1Tbl st_1927 2 T [T,F,T,T,F] t12 = true := rfl
private def t13 : ShortTree := PF
private theorem t13_ok : checkShortTree certSigmaS1Tbl st_1927 2 T [T,F,T,T,T] t13 = true := rfl
private def t10 : ShortTree := SN (some h11) t12 t13
private theorem t10_ok : checkShortTree certSigmaS1Tbl st_1927 2 T [T,F,T,T] t10 = true := checkShortTree_node_of h11_ok t12_ok t13_ok
private def t7 : ShortTree := SN (some h8) t9 t10
private theorem t7_ok : checkShortTree certSigmaS1Tbl st_1927 2 T [T,F,T] t7 = true := checkShortTree_node_of h8_ok t9_ok t10_ok
private def t4 : ShortTree := SN (some h5) t6 t7
private theorem t4_ok : checkShortTree certSigmaS1Tbl st_1927 2 T [T,F] t4 = true := checkShortTree_node_of h5_ok t6_ok t7_ok
private def h15 : HereWit := (DF 8)
private theorem h15_ok : checkHereWit certSigmaS1Tbl st_1927 2 [T,T] h15 = true := rfl
private def h17 : HereWit := (DF 8)
private theorem h17_ok : checkHereWit certSigmaS1Tbl st_1927 2 [T,T,F] h17 = true := rfl
private def h19 : HereWit := (DF 3)
private theorem h19_ok : checkHereWit certSigmaS1Tbl st_1927 2 [T,T,F,F] h19 = true := rfl
private def t20 : ShortTree := PF
private theorem t20_ok : checkShortTree certSigmaS1Tbl st_1927 2 T [T,T,F,F,F] t20 = true := rfl
private def h22 : HereWit := (DF 8)
private theorem h22_ok : checkHereWit certSigmaS1Tbl st_1927 2 [T,T,F,F,T] h22 = true := rfl
private def h24 : HereWit := (DF 8)
private theorem h24_ok : checkHereWit certSigmaS1Tbl st_1927 2 [T,T,F,F,T,F] h24 = true := rfl
private def h26 : HereWit := (DF 3)
private theorem h26_ok : checkHereWit certSigmaS1Tbl st_1927 2 [T,T,F,F,T,F,F] h26 = true := rfl
private def t27 : ShortTree := PF
private theorem t27_ok : checkShortTree certSigmaS1Tbl st_1927 2 T [T,T,F,F,T,F,F,F] t27 = true := rfl
private def h29 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(BP 0 [(DR 0),(DG 3 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])]))
private theorem h29_ok : checkHereWit certSigmaS1Tbl st_1927 2 [T,T,F,F,T,F,F,T] h29 = true := rfl
private def t30 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 8)) (SL (DF 8)) PF)))
private theorem t30_ok : checkShortTree certSigmaS1Tbl st_1927 2 T [T,T,F,F,T,F,F,T,F] t30 = true := rfl
private def t31 : ShortTree := (PL 8 0)
private theorem t31_ok : checkShortTree certSigmaS1Tbl st_1927 2 T [T,T,F,F,T,F,F,T,T] t31 = true := rfl
private def t28 : ShortTree := SN (some h29) t30 t31
private theorem t28_ok : checkShortTree certSigmaS1Tbl st_1927 2 T [T,T,F,F,T,F,F,T] t28 = true := checkShortTree_node_of h29_ok t30_ok t31_ok
private def t25 : ShortTree := SN (some h26) t27 t28
private theorem t25_ok : checkShortTree certSigmaS1Tbl st_1927 2 T [T,T,F,F,T,F,F] t25 = true := checkShortTree_node_of h26_ok t27_ok t28_ok
private def t32 : ShortTree := (PL 8 0)
private theorem t32_ok : checkShortTree certSigmaS1Tbl st_1927 2 T [T,T,F,F,T,F,T] t32 = true := rfl
private def t23 : ShortTree := SN (some h24) t25 t32
private theorem t23_ok : checkShortTree certSigmaS1Tbl st_1927 2 T [T,T,F,F,T,F] t23 = true := checkShortTree_node_of h24_ok t25_ok t32_ok
private def t33 : ShortTree := (PL 8 0)
private theorem t33_ok : checkShortTree certSigmaS1Tbl st_1927 2 T [T,T,F,F,T,T] t33 = true := rfl
private def t21 : ShortTree := SN (some h22) t23 t33
private theorem t21_ok : checkShortTree certSigmaS1Tbl st_1927 2 T [T,T,F,F,T] t21 = true := checkShortTree_node_of h22_ok t23_ok t33_ok
private def t18 : ShortTree := SN (some h19) t20 t21
private theorem t18_ok : checkShortTree certSigmaS1Tbl st_1927 2 T [T,T,F,F] t18 = true := checkShortTree_node_of h19_ok t20_ok t21_ok
private def t34 : ShortTree := PF
private theorem t34_ok : checkShortTree certSigmaS1Tbl st_1927 2 T [T,T,F,T] t34 = true := rfl
private def t16 : ShortTree := SN (some h17) t18 t34
private theorem t16_ok : checkShortTree certSigmaS1Tbl st_1927 2 T [T,T,F] t16 = true := checkShortTree_node_of h17_ok t18_ok t34_ok
private def t35 : ShortTree := PF
private theorem t35_ok : checkShortTree certSigmaS1Tbl st_1927 2 T [T,T,T] t35 = true := rfl
private def t14 : ShortTree := SN (some h15) t16 t35
private theorem t14_ok : checkShortTree certSigmaS1Tbl st_1927 2 T [T,T] t14 = true := checkShortTree_node_of h15_ok t16_ok t35_ok
private def t2 : ShortTree := SN (some h3) t4 t14
private theorem t2_ok : checkShortTree certSigmaS1Tbl st_1927 2 T [T] t2 = true := checkShortTree_node_of h3_ok t4_ok t14_ok
private def t0 : ShortTree := SN none t1 t2
private theorem t0_ok : checkShortTree certSigmaS1Tbl st_1927 2 T [] t0 = true := checkShortTree_node_of rfl t1_ok t2_ok
private theorem st_1927_ok : ∃ st mv, certSigmaS1Tbl.get 1927 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1927) (mv := MF 2 T (LS (SW 2165 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t0) rfl (checkSigmaMove_freeze_of rfl rfl t0_ok)

private def st_1928 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F])] 1)
private def h38 : HereWit := (DF 4)
private theorem h38_ok : checkHereWit certSigmaS1Tbl st_1928 1 [F] h38 = true := rfl
private def t39 : ShortTree := (PR 4 2)
private theorem t39_ok : checkShortTree certSigmaS1Tbl st_1928 1 F [F,F] t39 = true := rfl
private def h41 : HereWit := (DF 5)
private theorem h41_ok : checkHereWit certSigmaS1Tbl st_1928 1 [T,F] h41 = true := rfl
private def t42 : ShortTree := (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 2) (SN (some (DF 6)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 6 0) (SN (some (DF 5)) (SN (some (DF 4)) PF (SL (HS (SW 2170 0 0 0 0 [0,1,2,4,3])))) PF))) (PR 4 2)) PF))) PF)
private theorem t42_ok : checkShortTree certSigmaS1Tbl st_1928 1 F [F,T,F] t42 = true := rfl
private def t43 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 6)))) PF) (PR 5 0))) PF) PF)) PF)
private theorem t43_ok : checkShortTree certSigmaS1Tbl st_1928 1 F [T,T,F] t43 = true := rfl
private def t40 : ShortTree := SN (some h41) t42 t43
private theorem t40_ok : checkShortTree certSigmaS1Tbl st_1928 1 F [T,F] t40 = true := checkShortTree_node_of h41_ok t42_ok t43_ok
private def t37 : ShortTree := SN (some h38) t39 t40
private theorem t37_ok : checkShortTree certSigmaS1Tbl st_1928 1 F [F] t37 = true := checkShortTree_node_of h38_ok t39_ok t40_ok
private def t44 : ShortTree := (PR 5 0)
private theorem t44_ok : checkShortTree certSigmaS1Tbl st_1928 1 F [T] t44 = true := rfl
private def t36 : ShortTree := SN none t37 t44
private theorem t36_ok : checkShortTree certSigmaS1Tbl st_1928 1 F [] t36 = true := checkShortTree_node_of rfl t37_ok t44_ok
private theorem st_1928_ok : ∃ st mv, certSigmaS1Tbl.get 1928 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1928) (mv := MF 1 F (LS (SW 2169 0 1 0 0 [0,1,2,3,4,5,6])) t36) rfl (checkSigmaMove_freeze_of rfl rfl t36_ok)

private def sl0 : List SigmaMove := [
  (MF 1 T (LS (SW 2171 0 1 0 0 [0,1,2,3,4,5,6])) (SN none (PL 5 0) (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 5)) (SL (DF 5)) PF))) (PL 6 0))) (PL 5 0)) (PL 5 0))) PF) PF))))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS1Tbl 1929 sl0 = true := rfl

private def st_1930 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F])] 3)
private def h47 : HereWit := (DF 3)
private theorem h47_ok : checkHereWit certSigmaS1Tbl st_1930 2 [F] h47 = true := rfl
private def t48 : ShortTree := (PR 3 2)
private theorem t48_ok : checkShortTree certSigmaS1Tbl st_1930 2 F [F,F] t48 = true := rfl
private def h50 : HereWit := (DF 8)
private theorem h50_ok : checkHereWit certSigmaS1Tbl st_1930 2 [T,F] h50 = true := rfl
private def t51 : ShortTree := (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (PR 8 0) (SN (some (DF 8)) (SN (some (DF 3)) PF (SL (DF 8))) PF))) (PR 3 2)) PF))) PF)
private theorem t51_ok : checkShortTree certSigmaS1Tbl st_1930 2 F [F,T,F] t51 = true := rfl
private def t52 : ShortTree := (SN (some (DF 8)) (SN (some (DF 8)) (PR 8 0) (SN (some (HS (SW 2173 0 1 0 0 [0,3,1,2,4,5,7,6]))) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (HS (SW 2174 0 1 0 0 [0,1,3,2,4,5,6,7]))))) PF) (PR 8 0))) PF) PF)) PF)
private theorem t52_ok : checkShortTree certSigmaS1Tbl st_1930 2 F [T,T,F] t52 = true := rfl
private def t49 : ShortTree := SN (some h50) t51 t52
private theorem t49_ok : checkShortTree certSigmaS1Tbl st_1930 2 F [T,F] t49 = true := checkShortTree_node_of h50_ok t51_ok t52_ok
private def t46 : ShortTree := SN (some h47) t48 t49
private theorem t46_ok : checkShortTree certSigmaS1Tbl st_1930 2 F [F] t46 = true := checkShortTree_node_of h47_ok t48_ok t49_ok
private def t53 : ShortTree := (PR 8 0)
private theorem t53_ok : checkShortTree certSigmaS1Tbl st_1930 2 F [T] t53 = true := rfl
private def t45 : ShortTree := SN none t46 t53
private theorem t45_ok : checkShortTree certSigmaS1Tbl st_1930 2 F [] t45 = true := checkShortTree_node_of rfl t46_ok t53_ok
private theorem st_1930_ok : ∃ st mv, certSigmaS1Tbl.get 1930 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1930) (mv := MF 2 F (LS (SW 2172 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t45) rfl (checkSigmaMove_freeze_of rfl rfl t45_ok)

private def st_1931 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [F] []),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F])] 1)
private def h56 : HereWit := (DF 4)
private theorem h56_ok : checkHereWit certSigmaS1Tbl st_1931 1 [F] h56 = true := rfl
private def t57 : ShortTree := (PR 4 2)
private theorem t57_ok : checkShortTree certSigmaS1Tbl st_1931 1 F [F,F] t57 = true := rfl
private def h59 : HereWit := (DF 5)
private theorem h59_ok : checkHereWit certSigmaS1Tbl st_1931 1 [T,F] h59 = true := rfl
private def t60 : ShortTree := (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 2) (SN (some (DF 6)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 6 0) (SN (some (DF 5)) (SN (some (DF 4)) PF (SL (DF 6))) PF))) (PR 4 2)) PF))) PF)
private theorem t60_ok : checkShortTree certSigmaS1Tbl st_1931 1 F [F,T,F] t60 = true := rfl
private def t61 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (HS (SW 2176 0 0 0 0 [0,1,2,3,4]))))) PF) (PR 5 0))) PF) PF)) PF)
private theorem t61_ok : checkShortTree certSigmaS1Tbl st_1931 1 F [T,T,F] t61 = true := rfl
private def t58 : ShortTree := SN (some h59) t60 t61
private theorem t58_ok : checkShortTree certSigmaS1Tbl st_1931 1 F [T,F] t58 = true := checkShortTree_node_of h59_ok t60_ok t61_ok
private def t55 : ShortTree := SN (some h56) t57 t58
private theorem t55_ok : checkShortTree certSigmaS1Tbl st_1931 1 F [F] t55 = true := checkShortTree_node_of h56_ok t57_ok t58_ok
private def t62 : ShortTree := (PR 5 0)
private theorem t62_ok : checkShortTree certSigmaS1Tbl st_1931 1 F [T] t62 = true := rfl
private def t54 : ShortTree := SN none t55 t62
private theorem t54_ok : checkShortTree certSigmaS1Tbl st_1931 1 F [] t54 = true := checkShortTree_node_of rfl t55_ok t62_ok
private theorem st_1931_ok : ∃ st mv, certSigmaS1Tbl.get 1931 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1931) (mv := MF 1 F (LS (SW 2175 0 1 0 0 [0,1,2,3,4,5,6])) t54) rfl (checkSigmaMove_freeze_of rfl rfl t54_ok)

private def st_1932 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F])] 0)
private def h65 : HereWit := (DF 0)
private theorem h65_ok : checkHereWit certSigmaS1Tbl st_1932 0 [F] h65 = true := rfl
private def t66 : ShortTree := (PR 0 0)
private theorem t66_ok : checkShortTree certSigmaS1Tbl st_1932 0 F [F,F] t66 = true := rfl
private def h68 : HereWit := (DF 0)
private theorem h68_ok : checkHereWit certSigmaS1Tbl st_1932 0 [T,F] h68 = true := rfl
private def t69 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF))) (PR 0 0)) PF))) PF)
private theorem t69_ok : checkShortTree certSigmaS1Tbl st_1932 0 F [F,T,F] t69 = true := rfl
private def t70 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 2 0) (PR 0 0))) PF) PF)) PF)
private theorem t70_ok : checkShortTree certSigmaS1Tbl st_1932 0 F [T,T,F] t70 = true := rfl
private def t67 : ShortTree := SN (some h68) t69 t70
private theorem t67_ok : checkShortTree certSigmaS1Tbl st_1932 0 F [T,F] t67 = true := checkShortTree_node_of h68_ok t69_ok t70_ok
private def t64 : ShortTree := SN (some h65) t66 t67
private theorem t64_ok : checkShortTree certSigmaS1Tbl st_1932 0 F [F] t64 = true := checkShortTree_node_of h65_ok t66_ok t67_ok
private def t71 : ShortTree := (PR 0 0)
private theorem t71_ok : checkShortTree certSigmaS1Tbl st_1932 0 F [T] t71 = true := rfl
private def t63 : ShortTree := SN none t64 t71
private theorem t63_ok : checkShortTree certSigmaS1Tbl st_1932 0 F [] t63 = true := checkShortTree_node_of rfl t64_ok t71_ok
private theorem st_1932_ok : ∃ st mv, certSigmaS1Tbl.get 1932 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1932) (mv := MF 0 F (LS (SW 2177 0 0 0 0 [0,1,2])) t63) rfl (checkSigmaMove_freeze_of rfl rfl t63_ok)

private def st_1933 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F])] 1)
private def h74 : HereWit := (DF 4)
private theorem h74_ok : checkHereWit certSigmaS1Tbl st_1933 1 [F] h74 = true := rfl
private def t75 : ShortTree := (PR 4 2)
private theorem t75_ok : checkShortTree certSigmaS1Tbl st_1933 1 F [F,F] t75 = true := rfl
private def h77 : HereWit := (DF 5)
private theorem h77_ok : checkHereWit certSigmaS1Tbl st_1933 1 [T,F] h77 = true := rfl
private def t78 : ShortTree := (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 2) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (DF 4)) PF (SL (DF 5))) PF))) (PR 4 2)) PF))) PF)
private theorem t78_ok : checkShortTree certSigmaS1Tbl st_1933 1 F [F,T,F] t78 = true := rfl
private def t79 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (PR 5 0) (SN (some (HS (SW 2179 0 0 0 0 [0,1,4,2,3]))) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 6 0) (PR 5 0))) PF) PF)) PF)
private theorem t79_ok : checkShortTree certSigmaS1Tbl st_1933 1 F [T,T,F] t79 = true := rfl
private def t76 : ShortTree := SN (some h77) t78 t79
private theorem t76_ok : checkShortTree certSigmaS1Tbl st_1933 1 F [T,F] t76 = true := checkShortTree_node_of h77_ok t78_ok t79_ok
private def t73 : ShortTree := SN (some h74) t75 t76
private theorem t73_ok : checkShortTree certSigmaS1Tbl st_1933 1 F [F] t73 = true := checkShortTree_node_of h74_ok t75_ok t76_ok
private def t80 : ShortTree := (PR 5 0)
private theorem t80_ok : checkShortTree certSigmaS1Tbl st_1933 1 F [T] t80 = true := rfl
private def t72 : ShortTree := SN none t73 t80
private theorem t72_ok : checkShortTree certSigmaS1Tbl st_1933 1 F [] t72 = true := checkShortTree_node_of rfl t73_ok t80_ok
private theorem st_1933_ok : ∃ st mv, certSigmaS1Tbl.get 1933 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1933) (mv := MF 1 F (LS (SW 2178 0 1 0 0 [0,1,2,3,4,5,6])) t72) rfl (checkSigmaMove_freeze_of rfl rfl t72_ok)

private def sl1 : List SigmaMove := [
  (MF 2 T (LS (SW 2180 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 8 0) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 3)) (PL 3 1) (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 3)) PF (SL (DF 3))) (PL 8 0))) PF) PF))) (PL 8 0))) (PL 8 0)) (PL 8 0))))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS1Tbl 1934 sl1 = true := rfl

private def sl2 : List SigmaMove := [
  (MF 2 T (LS (SW 2181 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 8 0) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (PL 8 0) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (SL (DF 3)) (PL 3 1))) PF) PF)) PF) PF))) (PL 8 0)) (PL 8 0))))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS1Tbl 1935 sl2 = true := rfl

private def st_1936 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F])] 3)
private def h83 : HereWit := (DF 3)
private theorem h83_ok : checkHereWit certSigmaS1Tbl st_1936 2 [F] h83 = true := rfl
private def t84 : ShortTree := (PR 3 2)
private theorem t84_ok : checkShortTree certSigmaS1Tbl st_1936 2 F [F,F] t84 = true := rfl
private def h86 : HereWit := (DF 8)
private theorem h86_ok : checkHereWit certSigmaS1Tbl st_1936 2 [T,F] h86 = true := rfl
private def t87 : ShortTree := (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (HS (SW 2183 0 1 0 0 [0,1,3,2,4,5,6,7]))) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SL (DF 3))) PF) (SN (some (DF 8)) (SN (some (DF 3)) PF (SL (HS (SW 2184 0 1 0 0 [0,1,3,2,4,5,6,7])))) PF))) (PR 3 2)) PF))) PF)
private theorem t87_ok : checkShortTree certSigmaS1Tbl st_1936 2 F [F,T,F] t87 = true := rfl
private def t88 : ShortTree := (SN (some (DF 8)) (SN (some (DF 8)) (PR 8 0) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (HS (SW 2185 0 1 0 0 [0,1,3,2,4,5,6,7]))))) PF) (PR 8 0))) PF) PF)) PF)
private theorem t88_ok : checkShortTree certSigmaS1Tbl st_1936 2 F [T,T,F] t88 = true := rfl
private def t85 : ShortTree := SN (some h86) t87 t88
private theorem t85_ok : checkShortTree certSigmaS1Tbl st_1936 2 F [T,F] t85 = true := checkShortTree_node_of h86_ok t87_ok t88_ok
private def t82 : ShortTree := SN (some h83) t84 t85
private theorem t82_ok : checkShortTree certSigmaS1Tbl st_1936 2 F [F] t82 = true := checkShortTree_node_of h83_ok t84_ok t85_ok
private def t89 : ShortTree := (PR 8 0)
private theorem t89_ok : checkShortTree certSigmaS1Tbl st_1936 2 F [T] t89 = true := rfl
private def t81 : ShortTree := SN none t82 t89
private theorem t81_ok : checkShortTree certSigmaS1Tbl st_1936 2 F [] t81 = true := checkShortTree_node_of rfl t82_ok t89_ok
private theorem st_1936_ok : ∃ st mv, certSigmaS1Tbl.get 1936 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1936) (mv := MF 2 F (LS (SW 2182 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t81) rfl (checkSigmaMove_freeze_of rfl rfl t81_ok)

private def st_1937 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F])] 1)
private def h92 : HereWit := (DF 4)
private theorem h92_ok : checkHereWit certSigmaS1Tbl st_1937 1 [F] h92 = true := rfl
private def t93 : ShortTree := (PR 4 2)
private theorem t93_ok : checkShortTree certSigmaS1Tbl st_1937 1 F [F,F] t93 = true := rfl
private def h95 : HereWit := (DF 5)
private theorem h95_ok : checkHereWit certSigmaS1Tbl st_1937 1 [T,F] h95 = true := rfl
private def t96 : ShortTree := (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 2) (SN (some (HS (SW 2187 0 0 0 0 [0,1,2,4,3]))) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 6 0) (SN (some (DF 5)) (SN (some (DF 4)) PF (SL (HS (SW 2188 0 0 0 0 [0,1,2,4,3])))) PF))) (PR 4 2)) PF))) PF)
private theorem t96_ok : checkShortTree certSigmaS1Tbl st_1937 1 F [F,T,F] t96 = true := rfl
private def t97 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 6 0) (PR 5 0))) PF) PF)) PF)
private theorem t97_ok : checkShortTree certSigmaS1Tbl st_1937 1 F [T,T,F] t97 = true := rfl
private def t94 : ShortTree := SN (some h95) t96 t97
private theorem t94_ok : checkShortTree certSigmaS1Tbl st_1937 1 F [T,F] t94 = true := checkShortTree_node_of h95_ok t96_ok t97_ok
private def t91 : ShortTree := SN (some h92) t93 t94
private theorem t91_ok : checkShortTree certSigmaS1Tbl st_1937 1 F [F] t91 = true := checkShortTree_node_of h92_ok t93_ok t94_ok
private def t98 : ShortTree := (PR 5 0)
private theorem t98_ok : checkShortTree certSigmaS1Tbl st_1937 1 F [T] t98 = true := rfl
private def t90 : ShortTree := SN none t91 t98
private theorem t90_ok : checkShortTree certSigmaS1Tbl st_1937 1 F [] t90 = true := checkShortTree_node_of rfl t91_ok t98_ok
private theorem st_1937_ok : ∃ st mv, certSigmaS1Tbl.get 1937 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1937) (mv := MF 1 F (LS (SW 2186 0 1 0 0 [0,1,2,3,4,5,6])) t90) rfl (checkSigmaMove_freeze_of rfl rfl t90_ok)

private def st_1938 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F])] 3)
private def h101 : HereWit := (DF 3)
private theorem h101_ok : checkHereWit certSigmaS1Tbl st_1938 2 [F] h101 = true := rfl
private def t102 : ShortTree := (PR 3 2)
private theorem t102_ok : checkShortTree certSigmaS1Tbl st_1938 2 F [F,F] t102 = true := rfl
private def h104 : HereWit := (DF 8)
private theorem h104_ok : checkHereWit certSigmaS1Tbl st_1938 2 [T,F] h104 = true := rfl
private def t105 : ShortTree := (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (HS (SW 2190 0 1 0 0 [0,3,1,2,4,5,7,6]))) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (PR 8 0) (SN (some (DF 8)) (SN (some (DF 3)) PF (SL (HS (SW 2191 0 1 0 0 [0,3,1,2,4,5,7,6])))) PF))) (PR 3 2)) PF))) PF)
private theorem t105_ok : checkShortTree certSigmaS1Tbl st_1938 2 F [F,T,F] t105 = true := rfl
private def t106 : ShortTree := (SN (some (DF 8)) (SN (some (DF 8)) (PR 8 0) (SN (some (HS (SW 2192 0 1 0 0 [0,3,1,2,4,5,7,6]))) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (PR 8 0) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (SL (DF 8)) PF)) PF))) PF) PF)) PF)
private theorem t106_ok : checkShortTree certSigmaS1Tbl st_1938 2 F [T,T,F] t106 = true := rfl
private def t103 : ShortTree := SN (some h104) t105 t106
private theorem t103_ok : checkShortTree certSigmaS1Tbl st_1938 2 F [T,F] t103 = true := checkShortTree_node_of h104_ok t105_ok t106_ok
private def t100 : ShortTree := SN (some h101) t102 t103
private theorem t100_ok : checkShortTree certSigmaS1Tbl st_1938 2 F [F] t100 = true := checkShortTree_node_of h101_ok t102_ok t103_ok
private def t107 : ShortTree := (PR 8 0)
private theorem t107_ok : checkShortTree certSigmaS1Tbl st_1938 2 F [T] t107 = true := rfl
private def t99 : ShortTree := SN none t100 t107
private theorem t99_ok : checkShortTree certSigmaS1Tbl st_1938 2 F [] t99 = true := checkShortTree_node_of rfl t100_ok t107_ok
private theorem st_1938_ok : ∃ st mv, certSigmaS1Tbl.get 1938 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1938) (mv := MF 2 F (LS (SW 2189 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t99) rfl (checkSigmaMove_freeze_of rfl rfl t99_ok)

private def st_1939 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F])] 3)
private def t109 : ShortTree := (SN (some (DF 3)) (PR 3 2) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (HS (SW 2194 0 1 0 0 [0,1,3,2,4,5,6,7]))) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SL (DF 3))) PF) (SN (some (DF 8)) (SN (some (DF 3)) PF (SL (DF 8))) PF))) (PR 3 2)) PF))) PF) (PR 8 0)))
private theorem t109_ok : checkShortTree certSigmaS1Tbl st_1939 2 F [F] t109 = true := rfl
private def t110 : ShortTree := (PR 8 0)
private theorem t110_ok : checkShortTree certSigmaS1Tbl st_1939 2 F [T] t110 = true := rfl
private def t108 : ShortTree := SN none t109 t110
private theorem t108_ok : checkShortTree certSigmaS1Tbl st_1939 2 F [] t108 = true := checkShortTree_node_of rfl t109_ok t110_ok
private theorem st_1939_ok : ∃ st mv, certSigmaS1Tbl.get 1939 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1939) (mv := MF 2 F (LS (SW 2193 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t108) rfl (checkSigmaMove_freeze_of rfl rfl t108_ok)

private def st_1940 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T])] 3)
private def t112 : ShortTree := (PL 8 0)
private theorem t112_ok : checkShortTree certSigmaS1Tbl st_1940 2 T [F] t112 = true := rfl
private def h114 : HereWit := (DF 8)
private theorem h114_ok : checkHereWit certSigmaS1Tbl st_1940 2 [T] h114 = true := rfl
private def t115 : ShortTree := (PL 8 0)
private theorem t115_ok : checkShortTree certSigmaS1Tbl st_1940 2 T [T,F] t115 = true := rfl
private def h117 : HereWit := (DF 8)
private theorem h117_ok : checkHereWit certSigmaS1Tbl st_1940 2 [T,T] h117 = true := rfl
private def h119 : HereWit := (DF 8)
private theorem h119_ok : checkHereWit certSigmaS1Tbl st_1940 2 [T,T,F] h119 = true := rfl
private def h121 : HereWit := (DF 3)
private theorem h121_ok : checkHereWit certSigmaS1Tbl st_1940 2 [T,T,F,F] h121 = true := rfl
private def t122 : ShortTree := PF
private theorem t122_ok : checkShortTree certSigmaS1Tbl st_1940 2 T [T,T,F,F,F] t122 = true := rfl
private def t123 : ShortTree := (SN (some (HS (SW 2196 0 1 0 0 [0,3,1,2,4,5,7,6]))) (SN (some (DF 8)) (PL 8 0) (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 8)))) PF) PF))) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SL (DF 8))) PF) PF)) PF) PF))
private theorem t123_ok : checkShortTree certSigmaS1Tbl st_1940 2 T [T,T,F,F,T] t123 = true := rfl
private def t120 : ShortTree := SN (some h121) t122 t123
private theorem t120_ok : checkShortTree certSigmaS1Tbl st_1940 2 T [T,T,F,F] t120 = true := checkShortTree_node_of h121_ok t122_ok t123_ok
private def t124 : ShortTree := PF
private theorem t124_ok : checkShortTree certSigmaS1Tbl st_1940 2 T [T,T,F,T] t124 = true := rfl
private def t118 : ShortTree := SN (some h119) t120 t124
private theorem t118_ok : checkShortTree certSigmaS1Tbl st_1940 2 T [T,T,F] t118 = true := checkShortTree_node_of h119_ok t120_ok t124_ok
private def t125 : ShortTree := PF
private theorem t125_ok : checkShortTree certSigmaS1Tbl st_1940 2 T [T,T,T] t125 = true := rfl
private def t116 : ShortTree := SN (some h117) t118 t125
private theorem t116_ok : checkShortTree certSigmaS1Tbl st_1940 2 T [T,T] t116 = true := checkShortTree_node_of h117_ok t118_ok t125_ok
private def t113 : ShortTree := SN (some h114) t115 t116
private theorem t113_ok : checkShortTree certSigmaS1Tbl st_1940 2 T [T] t113 = true := checkShortTree_node_of h114_ok t115_ok t116_ok
private def t111 : ShortTree := SN none t112 t113
private theorem t111_ok : checkShortTree certSigmaS1Tbl st_1940 2 T [] t111 = true := checkShortTree_node_of rfl t112_ok t113_ok
private theorem st_1940_ok : ∃ st mv, certSigmaS1Tbl.get 1940 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1940) (mv := MF 2 T (LS (SW 2195 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t111) rfl (checkSigmaMove_freeze_of rfl rfl t111_ok)

private def sl3 : List SigmaMove := [
  (MF 1 T (LS (SW 2197 0 1 0 0 [0,1,2,3,4,5,6])) (SN none (PL 6 0) (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SL (DF 6))) PF) PF)) PF) PF))) PF) PF))))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS1Tbl 1941 sl3 = true := rfl

private def st_1942 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T])] 3)
private def h128 : HereWit := (DF 3)
private theorem h128_ok : checkHereWit certSigmaS1Tbl st_1942 2 [F] h128 = true := rfl
private def t129 : ShortTree := (PL 3 1)
private theorem t129_ok : checkShortTree certSigmaS1Tbl st_1942 2 T [F,F] t129 = true := rfl
private def h131 : HereWit := (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h131_ok : checkHereWit certSigmaS1Tbl st_1942 2 [F,T] h131 = true := rfl
private def h133 : HereWit := (DF 8)
private theorem h133_ok : checkHereWit certSigmaS1Tbl st_1942 2 [F,T,F] h133 = true := rfl
private def t134 : ShortTree := (PL 8 0)
private theorem t134_ok : checkShortTree certSigmaS1Tbl st_1942 2 T [F,T,F,F] t134 = true := rfl
private def h136 : HereWit := (DF 3)
private theorem h136_ok : checkHereWit certSigmaS1Tbl st_1942 2 [F,T,F,T] h136 = true := rfl
private def t137 : ShortTree := PF
private theorem t137_ok : checkShortTree certSigmaS1Tbl st_1942 2 T [F,T,F,T,F] t137 = true := rfl
private def h139 : HereWit := (DF 8)
private theorem h139_ok : checkHereWit certSigmaS1Tbl st_1942 2 [F,T,F,T,T] h139 = true := rfl
private def h141 : HereWit := (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h141_ok : checkHereWit certSigmaS1Tbl st_1942 2 [F,T,F,T,T,F] h141 = true := rfl
private def h143 : HereWit := (DF 3)
private theorem h143_ok : checkHereWit certSigmaS1Tbl st_1942 2 [F,T,F,T,T,F,F] h143 = true := rfl
private def t144 : ShortTree := PF
private theorem t144_ok : checkShortTree certSigmaS1Tbl st_1942 2 T [F,T,F,T,T,F,F,F] t144 = true := rfl
private def h146 : HereWit := (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h146_ok : checkHereWit certSigmaS1Tbl st_1942 2 [F,T,F,T,T,F,F,T] h146 = true := rfl
private def t147 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 8)) (SL (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) PF)))
private theorem t147_ok : checkShortTree certSigmaS1Tbl st_1942 2 T [F,T,F,T,T,F,F,T,F] t147 = true := rfl
private def t148 : ShortTree := (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SL (DF 8))) PF) PF)
private theorem t148_ok : checkShortTree certSigmaS1Tbl st_1942 2 T [F,T,F,T,T,F,F,T,T] t148 = true := rfl
private def t145 : ShortTree := SN (some h146) t147 t148
private theorem t145_ok : checkShortTree certSigmaS1Tbl st_1942 2 T [F,T,F,T,T,F,F,T] t145 = true := checkShortTree_node_of h146_ok t147_ok t148_ok
private def t142 : ShortTree := SN (some h143) t144 t145
private theorem t142_ok : checkShortTree certSigmaS1Tbl st_1942 2 T [F,T,F,T,T,F,F] t142 = true := checkShortTree_node_of h143_ok t144_ok t145_ok
private def t149 : ShortTree := PF
private theorem t149_ok : checkShortTree certSigmaS1Tbl st_1942 2 T [F,T,F,T,T,F,T] t149 = true := rfl
private def t140 : ShortTree := SN (some h141) t142 t149
private theorem t140_ok : checkShortTree certSigmaS1Tbl st_1942 2 T [F,T,F,T,T,F] t140 = true := checkShortTree_node_of h141_ok t142_ok t149_ok
private def t150 : ShortTree := PF
private theorem t150_ok : checkShortTree certSigmaS1Tbl st_1942 2 T [F,T,F,T,T,T] t150 = true := rfl
private def t138 : ShortTree := SN (some h139) t140 t150
private theorem t138_ok : checkShortTree certSigmaS1Tbl st_1942 2 T [F,T,F,T,T] t138 = true := checkShortTree_node_of h139_ok t140_ok t150_ok
private def t135 : ShortTree := SN (some h136) t137 t138
private theorem t135_ok : checkShortTree certSigmaS1Tbl st_1942 2 T [F,T,F,T] t135 = true := checkShortTree_node_of h136_ok t137_ok t138_ok
private def t132 : ShortTree := SN (some h133) t134 t135
private theorem t132_ok : checkShortTree certSigmaS1Tbl st_1942 2 T [F,T,F] t132 = true := checkShortTree_node_of h133_ok t134_ok t135_ok
private def h152 : HereWit := (DF 8)
private theorem h152_ok : checkHereWit certSigmaS1Tbl st_1942 2 [F,T,T] h152 = true := rfl
private def h154 : HereWit := (DF 8)
private theorem h154_ok : checkHereWit certSigmaS1Tbl st_1942 2 [F,T,T,F] h154 = true := rfl
private def h156 : HereWit := (DF 3)
private theorem h156_ok : checkHereWit certSigmaS1Tbl st_1942 2 [F,T,T,F,F] h156 = true := rfl
private def t157 : ShortTree := PF
private theorem t157_ok : checkShortTree certSigmaS1Tbl st_1942 2 T [F,T,T,F,F,F] t157 = true := rfl
private def h159 : HereWit := (DF 8)
private theorem h159_ok : checkHereWit certSigmaS1Tbl st_1942 2 [F,T,T,F,F,T] h159 = true := rfl
private def h161 : HereWit := (DF 8)
private theorem h161_ok : checkHereWit certSigmaS1Tbl st_1942 2 [F,T,T,F,F,T,F] h161 = true := rfl
private def h163 : HereWit := (DF 3)
private theorem h163_ok : checkHereWit certSigmaS1Tbl st_1942 2 [F,T,T,F,F,T,F,F] h163 = true := rfl
private def t164 : ShortTree := PF
private theorem t164_ok : checkShortTree certSigmaS1Tbl st_1942 2 T [F,T,T,F,F,T,F,F,F] t164 = true := rfl
private def t165 : ShortTree := (SN (some (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 8)))) (PL 8 0))
private theorem t165_ok : checkShortTree certSigmaS1Tbl st_1942 2 T [F,T,T,F,F,T,F,F,T] t165 = true := rfl
private def t162 : ShortTree := SN (some h163) t164 t165
private theorem t162_ok : checkShortTree certSigmaS1Tbl st_1942 2 T [F,T,T,F,F,T,F,F] t162 = true := checkShortTree_node_of h163_ok t164_ok t165_ok
private def t166 : ShortTree := (PL 3 1)
private theorem t166_ok : checkShortTree certSigmaS1Tbl st_1942 2 T [F,T,T,F,F,T,F,T] t166 = true := rfl
private def t160 : ShortTree := SN (some h161) t162 t166
private theorem t160_ok : checkShortTree certSigmaS1Tbl st_1942 2 T [F,T,T,F,F,T,F] t160 = true := checkShortTree_node_of h161_ok t162_ok t166_ok
private def t167 : ShortTree := (PL 3 1)
private theorem t167_ok : checkShortTree certSigmaS1Tbl st_1942 2 T [F,T,T,F,F,T,T] t167 = true := rfl
private def t158 : ShortTree := SN (some h159) t160 t167
private theorem t158_ok : checkShortTree certSigmaS1Tbl st_1942 2 T [F,T,T,F,F,T] t158 = true := checkShortTree_node_of h159_ok t160_ok t167_ok
private def t155 : ShortTree := SN (some h156) t157 t158
private theorem t155_ok : checkShortTree certSigmaS1Tbl st_1942 2 T [F,T,T,F,F] t155 = true := checkShortTree_node_of h156_ok t157_ok t158_ok
private def t168 : ShortTree := PF
private theorem t168_ok : checkShortTree certSigmaS1Tbl st_1942 2 T [F,T,T,F,T] t168 = true := rfl
private def t153 : ShortTree := SN (some h154) t155 t168
private theorem t153_ok : checkShortTree certSigmaS1Tbl st_1942 2 T [F,T,T,F] t153 = true := checkShortTree_node_of h154_ok t155_ok t168_ok
private def t169 : ShortTree := PF
private theorem t169_ok : checkShortTree certSigmaS1Tbl st_1942 2 T [F,T,T,T] t169 = true := rfl
private def t151 : ShortTree := SN (some h152) t153 t169
private theorem t151_ok : checkShortTree certSigmaS1Tbl st_1942 2 T [F,T,T] t151 = true := checkShortTree_node_of h152_ok t153_ok t169_ok
private def t130 : ShortTree := SN (some h131) t132 t151
private theorem t130_ok : checkShortTree certSigmaS1Tbl st_1942 2 T [F,T] t130 = true := checkShortTree_node_of h131_ok t132_ok t151_ok
private def t127 : ShortTree := SN (some h128) t129 t130
private theorem t127_ok : checkShortTree certSigmaS1Tbl st_1942 2 T [F] t127 = true := checkShortTree_node_of h128_ok t129_ok t130_ok
private def h171 : HereWit := (DF 8)
private theorem h171_ok : checkHereWit certSigmaS1Tbl st_1942 2 [T] h171 = true := rfl
private def t172 : ShortTree := (PL 8 0)
private theorem t172_ok : checkShortTree certSigmaS1Tbl st_1942 2 T [T,F] t172 = true := rfl
private def h174 : HereWit := (DF 8)
private theorem h174_ok : checkHereWit certSigmaS1Tbl st_1942 2 [T,T] h174 = true := rfl
private def h176 : HereWit := (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h176_ok : checkHereWit certSigmaS1Tbl st_1942 2 [T,T,F] h176 = true := rfl
private def h178 : HereWit := (DF 3)
private theorem h178_ok : checkHereWit certSigmaS1Tbl st_1942 2 [T,T,F,F] h178 = true := rfl
private def t179 : ShortTree := PF
private theorem t179_ok : checkShortTree certSigmaS1Tbl st_1942 2 T [T,T,F,F,F] t179 = true := rfl
private def h181 : HereWit := (DF 8)
private theorem h181_ok : checkHereWit certSigmaS1Tbl st_1942 2 [T,T,F,F,T] h181 = true := rfl
private def t182 : ShortTree := (PL 8 0)
private theorem t182_ok : checkShortTree certSigmaS1Tbl st_1942 2 T [T,T,F,F,T,F] t182 = true := rfl
private def h184 : HereWit := (DF 8)
private theorem h184_ok : checkHereWit certSigmaS1Tbl st_1942 2 [T,T,F,F,T,T] h184 = true := rfl
private def h186 : HereWit := (DF 8)
private theorem h186_ok : checkHereWit certSigmaS1Tbl st_1942 2 [T,T,F,F,T,T,F] h186 = true := rfl
private def h188 : HereWit := (DF 3)
private theorem h188_ok : checkHereWit certSigmaS1Tbl st_1942 2 [T,T,F,F,T,T,F,F] h188 = true := rfl
private def t189 : ShortTree := PF
private theorem t189_ok : checkShortTree certSigmaS1Tbl st_1942 2 T [T,T,F,F,T,T,F,F,F] t189 = true := rfl
private def h191 : HereWit := (DF 8)
private theorem h191_ok : checkHereWit certSigmaS1Tbl st_1942 2 [T,T,F,F,T,T,F,F,T] h191 = true := rfl
private def t192 : ShortTree := (SN (some (HD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0),(DG 3 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 3 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]))) (SN (some (DF 3)) PF (SL (HS (SW 2199 0 1 0 0 [0,1,3,2,4,5,6,7])))) PF)
private theorem t192_ok : checkShortTree certSigmaS1Tbl st_1942 2 T [T,T,F,F,T,T,F,F,T,F] t192 = true := rfl
private def t193 : ShortTree := PF
private theorem t193_ok : checkShortTree certSigmaS1Tbl st_1942 2 T [T,T,F,F,T,T,F,F,T,T] t193 = true := rfl
private def t190 : ShortTree := SN (some h191) t192 t193
private theorem t190_ok : checkShortTree certSigmaS1Tbl st_1942 2 T [T,T,F,F,T,T,F,F,T] t190 = true := checkShortTree_node_of h191_ok t192_ok t193_ok
private def t187 : ShortTree := SN (some h188) t189 t190
private theorem t187_ok : checkShortTree certSigmaS1Tbl st_1942 2 T [T,T,F,F,T,T,F,F] t187 = true := checkShortTree_node_of h188_ok t189_ok t190_ok
private def t194 : ShortTree := PF
private theorem t194_ok : checkShortTree certSigmaS1Tbl st_1942 2 T [T,T,F,F,T,T,F,T] t194 = true := rfl
private def t185 : ShortTree := SN (some h186) t187 t194
private theorem t185_ok : checkShortTree certSigmaS1Tbl st_1942 2 T [T,T,F,F,T,T,F] t185 = true := checkShortTree_node_of h186_ok t187_ok t194_ok
private def t195 : ShortTree := PF
private theorem t195_ok : checkShortTree certSigmaS1Tbl st_1942 2 T [T,T,F,F,T,T,T] t195 = true := rfl
private def t183 : ShortTree := SN (some h184) t185 t195
private theorem t183_ok : checkShortTree certSigmaS1Tbl st_1942 2 T [T,T,F,F,T,T] t183 = true := checkShortTree_node_of h184_ok t185_ok t195_ok
private def t180 : ShortTree := SN (some h181) t182 t183
private theorem t180_ok : checkShortTree certSigmaS1Tbl st_1942 2 T [T,T,F,F,T] t180 = true := checkShortTree_node_of h181_ok t182_ok t183_ok
private def t177 : ShortTree := SN (some h178) t179 t180
private theorem t177_ok : checkShortTree certSigmaS1Tbl st_1942 2 T [T,T,F,F] t177 = true := checkShortTree_node_of h178_ok t179_ok t180_ok
private def t196 : ShortTree := PF
private theorem t196_ok : checkShortTree certSigmaS1Tbl st_1942 2 T [T,T,F,T] t196 = true := rfl
private def t175 : ShortTree := SN (some h176) t177 t196
private theorem t175_ok : checkShortTree certSigmaS1Tbl st_1942 2 T [T,T,F] t175 = true := checkShortTree_node_of h176_ok t177_ok t196_ok
private def t197 : ShortTree := PF
private theorem t197_ok : checkShortTree certSigmaS1Tbl st_1942 2 T [T,T,T] t197 = true := rfl
private def t173 : ShortTree := SN (some h174) t175 t197
private theorem t173_ok : checkShortTree certSigmaS1Tbl st_1942 2 T [T,T] t173 = true := checkShortTree_node_of h174_ok t175_ok t197_ok
private def t170 : ShortTree := SN (some h171) t172 t173
private theorem t170_ok : checkShortTree certSigmaS1Tbl st_1942 2 T [T] t170 = true := checkShortTree_node_of h171_ok t172_ok t173_ok
private def t126 : ShortTree := SN none t127 t170
private theorem t126_ok : checkShortTree certSigmaS1Tbl st_1942 2 T [] t126 = true := checkShortTree_node_of rfl t127_ok t170_ok
private theorem st_1942_ok : ∃ st mv, certSigmaS1Tbl.get 1942 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1942) (mv := MF 2 T (LS (SW 2198 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t126) rfl (checkSigmaMove_freeze_of rfl rfl t126_ok)

private def st_1943 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T])] 3)
private def h200 : HereWit := (DF 3)
private theorem h200_ok : checkHereWit certSigmaS1Tbl st_1943 2 [F] h200 = true := rfl
private def t201 : ShortTree := (PL 3 1)
private theorem t201_ok : checkShortTree certSigmaS1Tbl st_1943 2 T [F,F] t201 = true := rfl
private def h203 : HereWit := (DF 8)
private theorem h203_ok : checkHereWit certSigmaS1Tbl st_1943 2 [F,T] h203 = true := rfl
private def h205 : HereWit := (DF 8)
private theorem h205_ok : checkHereWit certSigmaS1Tbl st_1943 2 [F,T,F] h205 = true := rfl
private def t206 : ShortTree := (PL 8 0)
private theorem t206_ok : checkShortTree certSigmaS1Tbl st_1943 2 T [F,T,F,F] t206 = true := rfl
private def t207 : ShortTree := (SN (some (DF 3)) PF (SN (some (HS (SW 2201 0 1 0 0 [0,3,1,2,4,5,7,6]))) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (HS (SW 2202 0 1 0 0 [0,3,1,2,4,5,7,6]))) (SL (DF 8)) PF))) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SL (HS (SW 2203 0 1 0 0 [0,3,1,2,4,5,7,6])))) PF) PF))) PF) PF))
private theorem t207_ok : checkShortTree certSigmaS1Tbl st_1943 2 T [F,T,F,T] t207 = true := rfl
private def t204 : ShortTree := SN (some h205) t206 t207
private theorem t204_ok : checkShortTree certSigmaS1Tbl st_1943 2 T [F,T,F] t204 = true := checkShortTree_node_of h205_ok t206_ok t207_ok
private def t208 : ShortTree := (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 8)))) (PL 8 0))) (PL 3 1)) (PL 3 1))) PF) PF)
private theorem t208_ok : checkShortTree certSigmaS1Tbl st_1943 2 T [F,T,T] t208 = true := rfl
private def t202 : ShortTree := SN (some h203) t204 t208
private theorem t202_ok : checkShortTree certSigmaS1Tbl st_1943 2 T [F,T] t202 = true := checkShortTree_node_of h203_ok t204_ok t208_ok
private def t199 : ShortTree := SN (some h200) t201 t202
private theorem t199_ok : checkShortTree certSigmaS1Tbl st_1943 2 T [F] t199 = true := checkShortTree_node_of h200_ok t201_ok t202_ok
private def t209 : ShortTree := (PL 8 0)
private theorem t209_ok : checkShortTree certSigmaS1Tbl st_1943 2 T [T] t209 = true := rfl
private def t198 : ShortTree := SN none t199 t209
private theorem t198_ok : checkShortTree certSigmaS1Tbl st_1943 2 T [] t198 = true := checkShortTree_node_of rfl t199_ok t209_ok
private theorem st_1943_ok : ∃ st mv, certSigmaS1Tbl.get 1943 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1943) (mv := MF 2 T (LS (SW 2200 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t198) rfl (checkSigmaMove_freeze_of rfl rfl t198_ok)

private def st_1944 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F]] [F] []),(SF [0,0] [[F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T])] 1)
private def h212 : HereWit := (DF 4)
private theorem h212_ok : checkHereWit certSigmaS1Tbl st_1944 1 [F] h212 = true := rfl
private def t213 : ShortTree := (PL 4 1)
private theorem t213_ok : checkShortTree certSigmaS1Tbl st_1944 1 T [F,F] t213 = true := rfl
private def h215 : HereWit := (DF 5)
private theorem h215_ok : checkHereWit certSigmaS1Tbl st_1944 1 [F,T] h215 = true := rfl
private def t216 : ShortTree := (SN (some (DF 5)) (PL 5 0) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SL (HS (SW 2205 0 0 0 0 [0,1,2,4,3])))) PF) PF))) PF) PF)))
private theorem t216_ok : checkShortTree certSigmaS1Tbl st_1944 1 T [F,T,F] t216 = true := rfl
private def t217 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 6)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 6)))) (PL 6 0))) (PL 4 1)) (PL 4 1))) PF) PF)
private theorem t217_ok : checkShortTree certSigmaS1Tbl st_1944 1 T [F,T,T] t217 = true := rfl
private def t214 : ShortTree := SN (some h215) t216 t217
private theorem t214_ok : checkShortTree certSigmaS1Tbl st_1944 1 T [F,T] t214 = true := checkShortTree_node_of h215_ok t216_ok t217_ok
private def t211 : ShortTree := SN (some h212) t213 t214
private theorem t211_ok : checkShortTree certSigmaS1Tbl st_1944 1 T [F] t211 = true := checkShortTree_node_of h212_ok t213_ok t214_ok
private def t218 : ShortTree := (PL 5 0)
private theorem t218_ok : checkShortTree certSigmaS1Tbl st_1944 1 T [T] t218 = true := rfl
private def t210 : ShortTree := SN none t211 t218
private theorem t210_ok : checkShortTree certSigmaS1Tbl st_1944 1 T [] t210 = true := checkShortTree_node_of rfl t211_ok t218_ok
private theorem st_1944_ok : ∃ st mv, certSigmaS1Tbl.get 1944 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1944) (mv := MF 1 T (LS (SW 2204 0 1 0 0 [0,1,2,3,4,5,6])) t210) rfl (checkSigmaMove_freeze_of rfl rfl t210_ok)

private def sl4 : List SigmaMove := [
  (MF 1 T (LS (SW 2206 0 1 0 0 [0,1,2,3,4,5,6])) (SN none (SN (some (DF 4)) (PL 4 1) (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 6)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 5)))) (PL 6 0))) (PL 4 1)) (PL 4 1))) PF) PF))) (PL 5 0)))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS1Tbl 1945 sl4 = true := rfl

private def st_1946 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T])] 3)
private def t220 : ShortTree := (PR 8 0)
private theorem t220_ok : checkShortTree certSigmaS1Tbl st_1946 2 F [F] t220 = true := rfl
private def h222 : HereWit := (DF 8)
private theorem h222_ok : checkHereWit certSigmaS1Tbl st_1946 2 [T] h222 = true := rfl
private def t223 : ShortTree := (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (PR 8 0) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (PR 8 0) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (SL (DF 8)) PF)) PF))) (PR 8 0)) PF))) (PR 3 2))
private theorem t223_ok : checkShortTree certSigmaS1Tbl st_1946 2 F [F,T] t223 = true := rfl
private def t224 : ShortTree := (SN (some (DF 8)) (SN (some (DF 8)) (PR 8 0) (SN (some (DF 8)) (SN (some (HS (SW 2208 0 1 0 0 [0,3,1,2,4,5,7,6]))) (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 8)) (SL (HS (SW 2209 0 1 0 0 [0,1,3,2,4,5,6,7]))) PF))) PF) (PR 8 0))) PF) PF)) PF)
private theorem t224_ok : checkShortTree certSigmaS1Tbl st_1946 2 F [T,T] t224 = true := rfl
private def t221 : ShortTree := SN (some h222) t223 t224
private theorem t221_ok : checkShortTree certSigmaS1Tbl st_1946 2 F [T] t221 = true := checkShortTree_node_of h222_ok t223_ok t224_ok
private def t219 : ShortTree := SN none t220 t221
private theorem t219_ok : checkShortTree certSigmaS1Tbl st_1946 2 F [] t219 = true := checkShortTree_node_of rfl t220_ok t221_ok
private theorem st_1946_ok : ∃ st mv, certSigmaS1Tbl.get 1946 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1946) (mv := MF 2 F (LS (SW 2207 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t219) rfl (checkSigmaMove_freeze_of rfl rfl t219_ok)

private def st_1947 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F]] [F] []),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T])] 1)
private def h227 : HereWit := (DF 4)
private theorem h227_ok : checkHereWit certSigmaS1Tbl st_1947 1 [F] h227 = true := rfl
private def t228 : ShortTree := (PL 4 1)
private theorem t228_ok : checkShortTree certSigmaS1Tbl st_1947 1 T [F,F] t228 = true := rfl
private def h230 : HereWit := (DF 5)
private theorem h230_ok : checkHereWit certSigmaS1Tbl st_1947 1 [F,T] h230 = true := rfl
private def t231 : ShortTree := (SN (some (DF 5)) (PL 5 0) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SL (DF 6))) PF) PF))) PF) PF)))
private theorem t231_ok : checkShortTree certSigmaS1Tbl st_1947 1 T [F,T,F] t231 = true := rfl
private def t232 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 6)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (HS (SW 2211 0 0 0 0 [0,1,2,3,4]))))) (PL 6 0))) (PL 4 1)) (PL 4 1))) PF) PF)
private theorem t232_ok : checkShortTree certSigmaS1Tbl st_1947 1 T [F,T,T] t232 = true := rfl
private def t229 : ShortTree := SN (some h230) t231 t232
private theorem t229_ok : checkShortTree certSigmaS1Tbl st_1947 1 T [F,T] t229 = true := checkShortTree_node_of h230_ok t231_ok t232_ok
private def t226 : ShortTree := SN (some h227) t228 t229
private theorem t226_ok : checkShortTree certSigmaS1Tbl st_1947 1 T [F] t226 = true := checkShortTree_node_of h227_ok t228_ok t229_ok
private def t233 : ShortTree := (PL 5 0)
private theorem t233_ok : checkShortTree certSigmaS1Tbl st_1947 1 T [T] t233 = true := rfl
private def t225 : ShortTree := SN none t226 t233
private theorem t225_ok : checkShortTree certSigmaS1Tbl st_1947 1 T [] t225 = true := checkShortTree_node_of rfl t226_ok t233_ok
private theorem st_1947_ok : ∃ st mv, certSigmaS1Tbl.get 1947 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1947) (mv := MF 1 T (LS (SW 2210 0 1 0 0 [0,1,2,3,4,5,6])) t225) rfl (checkSigmaMove_freeze_of rfl rfl t225_ok)

private def st_1948 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T])] 0)
private def t235 : ShortTree := (PR 0 0)
private theorem t235_ok : checkShortTree certSigmaS1Tbl st_1948 0 F [F] t235 = true := rfl
private def h237 : HereWit := (DF 0)
private theorem h237_ok : checkHereWit certSigmaS1Tbl st_1948 0 [T] h237 = true := rfl
private def t238 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 1)) PF)) PF))) (PR 0 0)) PF))) (PR 0 0))
private theorem t238_ok : checkShortTree certSigmaS1Tbl st_1948 0 F [F,T] t238 = true := rfl
private def t239 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 2 0) (PR 0 0))) PF) PF)) PF)
private theorem t239_ok : checkShortTree certSigmaS1Tbl st_1948 0 F [T,T] t239 = true := rfl
private def t236 : ShortTree := SN (some h237) t238 t239
private theorem t236_ok : checkShortTree certSigmaS1Tbl st_1948 0 F [T] t236 = true := checkShortTree_node_of h237_ok t238_ok t239_ok
private def t234 : ShortTree := SN none t235 t236
private theorem t234_ok : checkShortTree certSigmaS1Tbl st_1948 0 F [] t234 = true := checkShortTree_node_of rfl t235_ok t236_ok
private theorem st_1948_ok : ∃ st mv, certSigmaS1Tbl.get 1948 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1948) (mv := MF 0 F (LS (SW 2212 0 0 0 0 [0,1,2])) t234) rfl (checkSigmaMove_freeze_of rfl rfl t234_ok)

private def st_1949 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T])] 1)
private def t241 : ShortTree := (PR 5 0)
private theorem t241_ok : checkShortTree certSigmaS1Tbl st_1949 1 F [F] t241 = true := rfl
private def h243 : HereWit := (DF 5)
private theorem h243_ok : checkHereWit certSigmaS1Tbl st_1949 1 [T] h243 = true := rfl
private def t244 : ShortTree := (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SL (DF 5)) PF)) PF))) (PR 5 0)) PF))) (PR 4 2))
private theorem t244_ok : checkShortTree certSigmaS1Tbl st_1949 1 F [F,T] t244 = true := rfl
private def t245 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (HS (SW 2214 0 0 0 0 [0,1,4,2,3]))) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 6 0) (PR 5 0))) PF) PF)) PF)
private theorem t245_ok : checkShortTree certSigmaS1Tbl st_1949 1 F [T,T] t245 = true := rfl
private def t242 : ShortTree := SN (some h243) t244 t245
private theorem t242_ok : checkShortTree certSigmaS1Tbl st_1949 1 F [T] t242 = true := checkShortTree_node_of h243_ok t244_ok t245_ok
private def t240 : ShortTree := SN none t241 t242
private theorem t240_ok : checkShortTree certSigmaS1Tbl st_1949 1 F [] t240 = true := checkShortTree_node_of rfl t241_ok t242_ok
private theorem st_1949_ok : ∃ st mv, certSigmaS1Tbl.get 1949 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1949) (mv := MF 1 F (LS (SW 2213 0 1 0 0 [0,1,2,3,4,5,6])) t240) rfl (checkSigmaMove_freeze_of rfl rfl t240_ok)

private def sl5 : List SigmaMove := [
  (MF 2 T (LS (SW 2215 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 3)) (PL 3 1) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (SL (DF 3)) (PL 8 0))) PF) PF))) (PL 8 0))) (PL 8 0)) (PL 8 0))) (PL 8 0)))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS1Tbl 1950 sl5 = true := rfl

private def sl6 : List SigmaMove := [
  (MF 2 T (LS (SW 2216 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 3)) (PL 3 1) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (PL 8 0) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SL (DF 8))) PF) PF)) PF) PF))) (PL 8 0)) (PL 8 0))) (PL 8 0)))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS1Tbl 1951 sl6 = true := rfl

private def st_1952 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T])] 3)
private def h248 : HereWit := (DF 3)
private theorem h248_ok : checkHereWit certSigmaS1Tbl st_1952 2 [F] h248 = true := rfl
private def t249 : ShortTree := (PL 3 1)
private theorem t249_ok : checkShortTree certSigmaS1Tbl st_1952 2 T [F,F] t249 = true := rfl
private def h251 : HereWit := (DF 8)
private theorem h251_ok : checkHereWit certSigmaS1Tbl st_1952 2 [F,T] h251 = true := rfl
private def t252 : ShortTree := (SN (some (DF 8)) (PL 8 0) (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (PL 8 0) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SL (HS (SW 2218 0 1 0 0 [0,1,3,2,4,5,6,7])))) PF) PF))) PF) PF)))
private theorem t252_ok : checkShortTree certSigmaS1Tbl st_1952 2 T [F,T,F] t252 = true := rfl
private def t253 : ShortTree := (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (HS (SW 2219 0 1 0 0 [0,1,3,2,4,5,6,7]))) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (HS (SW 2220 0 1 0 0 [0,1,3,2,4,5,6,7]))))) (SN (some (DF 8)) (SN (some (DF 8)) (SL (DF 3)) PF) PF))) (PL 3 1)) (PL 3 1))) PF) PF)
private theorem t253_ok : checkShortTree certSigmaS1Tbl st_1952 2 T [F,T,T] t253 = true := rfl
private def t250 : ShortTree := SN (some h251) t252 t253
private theorem t250_ok : checkShortTree certSigmaS1Tbl st_1952 2 T [F,T] t250 = true := checkShortTree_node_of h251_ok t252_ok t253_ok
private def t247 : ShortTree := SN (some h248) t249 t250
private theorem t247_ok : checkShortTree certSigmaS1Tbl st_1952 2 T [F] t247 = true := checkShortTree_node_of h248_ok t249_ok t250_ok
private def t254 : ShortTree := (PL 8 0)
private theorem t254_ok : checkShortTree certSigmaS1Tbl st_1952 2 T [T] t254 = true := rfl
private def t246 : ShortTree := SN none t247 t254
private theorem t246_ok : checkShortTree certSigmaS1Tbl st_1952 2 T [] t246 = true := checkShortTree_node_of rfl t247_ok t254_ok
private theorem st_1952_ok : ∃ st mv, certSigmaS1Tbl.get 1952 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1952) (mv := MF 2 T (LS (SW 2217 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t246) rfl (checkSigmaMove_freeze_of rfl rfl t246_ok)

private def st_1953 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F]] [F] []),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T])] 1)
private def t256 : ShortTree := (PR 5 0)
private theorem t256_ok : checkShortTree certSigmaS1Tbl st_1953 1 F [F] t256 = true := rfl
private def h258 : HereWit := (DF 5)
private theorem h258_ok : checkHereWit certSigmaS1Tbl st_1953 1 [T] h258 = true := rfl
private def t259 : ShortTree := (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (HS (SW 2222 0 0 0 0 [0,1,2,4,3]))) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 6 0) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SL (HS (SW 2223 0 0 0 0 [0,1,2,4,3]))) PF)) PF))) (PR 5 0)) PF))) (PR 4 2))
private theorem t259_ok : checkShortTree certSigmaS1Tbl st_1953 1 F [F,T] t259 = true := rfl
private def t260 : ShortTree := (SN (some (DF 5)) (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 6 0) (PR 5 0))) PF) PF)) PF)
private theorem t260_ok : checkShortTree certSigmaS1Tbl st_1953 1 F [T,T] t260 = true := rfl
private def t257 : ShortTree := SN (some h258) t259 t260
private theorem t257_ok : checkShortTree certSigmaS1Tbl st_1953 1 F [T] t257 = true := checkShortTree_node_of h258_ok t259_ok t260_ok
private def t255 : ShortTree := SN none t256 t257
private theorem t255_ok : checkShortTree certSigmaS1Tbl st_1953 1 F [] t255 = true := checkShortTree_node_of rfl t256_ok t257_ok
private theorem st_1953_ok : ∃ st mv, certSigmaS1Tbl.get 1953 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1953) (mv := MF 1 F (LS (SW 2221 0 1 0 0 [0,1,2,3,4,5,6])) t255) rfl (checkSigmaMove_freeze_of rfl rfl t255_ok)

private def st_1954 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T])] 3)
private def h263 : HereWit := (DF 3)
private theorem h263_ok : checkHereWit certSigmaS1Tbl st_1954 2 [F] h263 = true := rfl
private def t264 : ShortTree := (PL 3 1)
private theorem t264_ok : checkShortTree certSigmaS1Tbl st_1954 2 T [F,F] t264 = true := rfl
private def h266 : HereWit := (DF 8)
private theorem h266_ok : checkHereWit certSigmaS1Tbl st_1954 2 [F,T] h266 = true := rfl
private def t267 : ShortTree := (SN (some (DF 8)) (PL 8 0) (SN (some (DF 3)) PF (SN (some (HS (SW 2225 0 1 0 0 [0,3,1,2,4,5,7,6]))) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (PL 8 0) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SL (HS (SW 2226 0 1 0 0 [0,3,1,2,4,5,7,6])))) PF) PF))) PF) PF)))
private theorem t267_ok : checkShortTree certSigmaS1Tbl st_1954 2 T [F,T,F] t267 = true := rfl
private def t268 : ShortTree := (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (HS (SW 2227 0 1 0 0 [0,3,1,2,4,5,7,6]))) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (PL 8 0) (SN (some (DF 8)) (SN (some (DF 8)) (SL (DF 3)) PF) PF))) (PL 3 1)) (PL 3 1))) PF) PF)
private theorem t268_ok : checkShortTree certSigmaS1Tbl st_1954 2 T [F,T,T] t268 = true := rfl
private def t265 : ShortTree := SN (some h266) t267 t268
private theorem t265_ok : checkShortTree certSigmaS1Tbl st_1954 2 T [F,T] t265 = true := checkShortTree_node_of h266_ok t267_ok t268_ok
private def t262 : ShortTree := SN (some h263) t264 t265
private theorem t262_ok : checkShortTree certSigmaS1Tbl st_1954 2 T [F] t262 = true := checkShortTree_node_of h263_ok t264_ok t265_ok
private def t269 : ShortTree := (PL 8 0)
private theorem t269_ok : checkShortTree certSigmaS1Tbl st_1954 2 T [T] t269 = true := rfl
private def t261 : ShortTree := SN none t262 t269
private theorem t261_ok : checkShortTree certSigmaS1Tbl st_1954 2 T [] t261 = true := checkShortTree_node_of rfl t262_ok t269_ok
private theorem st_1954_ok : ∃ st mv, certSigmaS1Tbl.get 1954 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1954) (mv := MF 2 T (LS (SW 2224 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t261) rfl (checkSigmaMove_freeze_of rfl rfl t261_ok)

private def st_1955 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T])] 3)
private def t271 : ShortTree := (SN (some (DF 3)) (PL 3 1) (SN (some (DF 8)) (PL 8 0) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (HS (SW 2229 0 1 0 0 [0,1,3,2,4,5,6,7]))) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 8)))) (SN (some (DF 8)) (SN (some (DF 8)) (SL (DF 3)) PF) PF))) (PL 3 1)) (PL 3 1))) PF) PF)))
private theorem t271_ok : checkShortTree certSigmaS1Tbl st_1955 2 T [F] t271 = true := rfl
private def t272 : ShortTree := (PL 8 0)
private theorem t272_ok : checkShortTree certSigmaS1Tbl st_1955 2 T [T] t272 = true := rfl
private def t270 : ShortTree := SN none t271 t272
private theorem t270_ok : checkShortTree certSigmaS1Tbl st_1955 2 T [] t270 = true := checkShortTree_node_of rfl t271_ok t272_ok
private theorem st_1955_ok : ∃ st mv, certSigmaS1Tbl.get 1955 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1955) (mv := MF 2 T (LS (SW 2228 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t270) rfl (checkSigmaMove_freeze_of rfl rfl t270_ok)

private def st_1956 : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,3,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,3,1] [[T],[F]] [F] []),(SF [3,0,3] [[F],[T]] [T] []),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,2,3] [[F],[T]] [T] [])] 7)
private def h275 : HereWit := (HS (SW 2703 0 1 2 0 [6,2,0,1,7,3,5,4,8]))
private theorem h275_ok : checkHereWit certSigmaS1Tbl st_1956 3 [F] h275 = true := rfl
private def h277 : HereWit := (DF 2)
private theorem h277_ok : checkHereWit certSigmaS1Tbl st_1956 3 [F,F] h277 = true := rfl
private def t278 : ShortTree := PF
private theorem t278_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,F] t278 = true := rfl
private def h280_st : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,0] [[T,F,F,T,F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,1] [[T,F,F,T,F]] [F] []),(SF [0] [] [T,F,F,T,F] [T,F,F,T]),(SF [1] [] [T,F,F,T,F] [T,F,F,T]),(SF [2] [] [T,F,F,T,F] [T,F,F,T])] 7)
private def d281_tl : List DesubTree := [(DL 6),(DL 0),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 1 [(DL 3),(DL 3),(DG 5 0),(BP 0 [(DG 2 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 3),(BP 0 [(DG 2 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DG 5 0),(DL 3),(DG 5 0),(DG 5 0),(DG 5 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]
private theorem d281_tl_ok : checkDesubChildren certSigmaS1Tbl h280_st A0 0 T 6 d281_tl = true := rfl
private def d282 : DesubTree := (BP 1 [(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d282_ok : checkDesubTree certSigmaS1Tbl h280_st (A0.setS 0 5) d282 = true := rfl
private def d281_l5 : List DesubTree := d282 :: d281_tl
private theorem d281_l5_ok : checkDesubChildren certSigmaS1Tbl h280_st A0 0 T 5 d281_l5 = true := checkDesubChildren_cons_of d282_ok d281_tl_ok
private def d283 : DesubTree := (DL 0)
private theorem d283_ok : checkDesubTree certSigmaS1Tbl h280_st (A0.setS 0 4) d283 = true := rfl
private def d281_l4 : List DesubTree := d283 :: d281_l5
private theorem d281_l4_ok : checkDesubChildren certSigmaS1Tbl h280_st A0 0 T 4 d281_l4 = true := checkDesubChildren_cons_of d283_ok d281_l5_ok
private def d284 : DesubTree := (BP 1 [(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d284_ok : checkDesubTree certSigmaS1Tbl h280_st (A0.setS 0 3) d284 = true := rfl
private def d281_l3 : List DesubTree := d284 :: d281_l4
private theorem d281_l3_ok : checkDesubChildren certSigmaS1Tbl h280_st A0 0 T 3 d281_l3 = true := checkDesubChildren_cons_of d284_ok d281_l4_ok
private def d285 : DesubTree := (DL 6)
private theorem d285_ok : checkDesubTree certSigmaS1Tbl h280_st (A0.setS 0 2) d285 = true := rfl
private def d281_l2 : List DesubTree := d285 :: d281_l3
private theorem d281_l2_ok : checkDesubChildren certSigmaS1Tbl h280_st A0 0 T 2 d281_l2 = true := checkDesubChildren_cons_of d285_ok d281_l3_ok
private def d286 : DesubTree := (DL 0)
private theorem d286_ok : checkDesubTree certSigmaS1Tbl h280_st (A0.setS 0 1) d286 = true := rfl
private def d281_l1 : List DesubTree := d286 :: d281_l2
private theorem d281_l1_ok : checkDesubChildren certSigmaS1Tbl h280_st A0 0 T 1 d281_l1 = true := checkDesubChildren_cons_of d286_ok d281_l2_ok
private def d287 : DesubTree := (DL 0)
private theorem d287_ok : checkDesubTree certSigmaS1Tbl h280_st (A0.setS 0 0) d287 = true := rfl
private def d281_l0 : List DesubTree := d287 :: d281_l1
private theorem d281_l0_ok : checkDesubChildren certSigmaS1Tbl h280_st A0 0 T 0 d281_l0 = true := checkDesubChildren_cons_of d287_ok d281_l1_ok
private def d281 : DesubTree := BS 0 d281_l0
private theorem d281_ok : checkDesubTree certSigmaS1Tbl h280_st A0 d281 = true := checkDesubTree_branchS_of rfl d281_l0_ok
private def h280 : HereWit := HD d281
private theorem h280_ok : checkHereWit certSigmaS1Tbl st_1956 3 [F,F,T] h280 = true := checkHereWit_deadDesub_of (st' := h280_st) rfl d281_ok
private def h289 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(BP 1 [(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(BP 1 [(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]))
private theorem h289_ok : checkHereWit certSigmaS1Tbl st_1956 3 [F,F,T,F] h289 = true := rfl
private def h291 : HereWit := (DF 2)
private theorem h291_ok : checkHereWit certSigmaS1Tbl st_1956 3 [F,F,T,F,F] h291 = true := rfl
private def t292 : ShortTree := PF
private theorem t292_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,T,F,F,F] t292 = true := rfl
private def h294 : HereWit := (HS (SW 2231 0 1 2 0 [6,2,0,1,7,3,5,4,8]))
private theorem h294_ok : checkHereWit certSigmaS1Tbl st_1956 3 [F,F,T,F,F,T] h294 = true := rfl
private def h296 : HereWit := (DF 2)
private theorem h296_ok : checkHereWit certSigmaS1Tbl st_1956 3 [F,F,T,F,F,T,F] h296 = true := rfl
private def t297 : ShortTree := PF
private theorem t297_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,T,F,F,T,F,F] t297 = true := rfl
private def h299 : HereWit := (DF 2)
private theorem h299_ok : checkHereWit certSigmaS1Tbl st_1956 3 [F,F,T,F,F,T,F,T] h299 = true := rfl
private def t300 : ShortTree := PF
private theorem t300_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,T,F,F,T,F,T,F] t300 = true := rfl
private def h302 : HereWit := (HD (BP 0 [(DR 6),(DR 6),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0)]),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]))
private theorem h302_ok : checkHereWit certSigmaS1Tbl st_1956 3 [F,F,T,F,F,T,F,T,T] h302 = true := rfl
private def t303 : ShortTree := (SN (some (HD (BP 0 [(DR 6),(DR 6),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DL 7),(DG 0 0)]),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]))) (SN (some (DF 2)) PF (SL (HS (SW 2232 0 1 2 0 [6,2,0,1,7,3,5,4,8])))) PF)
private theorem t303_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,T,F,F,T,F,T,T,F] t303 = true := rfl
private def t304 : ShortTree := PF
private theorem t304_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,T,F,F,T,F,T,T,T] t304 = true := rfl
private def t301 : ShortTree := SN (some h302) t303 t304
private theorem t301_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,T,F,F,T,F,T,T] t301 = true := checkShortTree_node_of h302_ok t303_ok t304_ok
private def t298 : ShortTree := SN (some h299) t300 t301
private theorem t298_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,T,F,F,T,F,T] t298 = true := checkShortTree_node_of h299_ok t300_ok t301_ok
private def t295 : ShortTree := SN (some h296) t297 t298
private theorem t295_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,T,F,F,T,F] t295 = true := checkShortTree_node_of h296_ok t297_ok t298_ok
private def h306 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 6)]))
private theorem h306_ok : checkHereWit certSigmaS1Tbl st_1956 3 [F,F,T,F,F,T,T] h306 = true := rfl
private def h308 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1)]),(DL 0),(DL 6),(DL 6),(DL 6)]))
private theorem h308_ok : checkHereWit certSigmaS1Tbl st_1956 3 [F,F,T,F,F,T,T,F] h308 = true := rfl
private def h310 : HereWit := (DF 2)
private theorem h310_ok : checkHereWit certSigmaS1Tbl st_1956 3 [F,F,T,F,F,T,T,F,F] h310 = true := rfl
private def t311 : ShortTree := PF
private theorem t311_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,T,F,F,T,T,F,F,F] t311 = true := rfl
private def h313 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(BP 1 [(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 6)]))
private theorem h313_ok : checkHereWit certSigmaS1Tbl st_1956 3 [F,F,T,F,F,T,T,F,F,T] h313 = true := rfl
private def t314 : ShortTree := (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(BP 1 [(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6)]))) (SL (DF 2)) PF)
private theorem t314_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,T,F,F,T,T,F,F,T,F] t314 = true := rfl
private def t315 : ShortTree := PF
private theorem t315_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,T,F,F,T,T,F,F,T,T] t315 = true := rfl
private def t312 : ShortTree := SN (some h313) t314 t315
private theorem t312_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,T,F,F,T,T,F,F,T] t312 = true := checkShortTree_node_of h313_ok t314_ok t315_ok
private def t309 : ShortTree := SN (some h310) t311 t312
private theorem t309_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,T,F,F,T,T,F,F] t309 = true := checkShortTree_node_of h310_ok t311_ok t312_ok
private def t316 : ShortTree := PF
private theorem t316_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,T,F,F,T,T,F,T] t316 = true := rfl
private def t307 : ShortTree := SN (some h308) t309 t316
private theorem t307_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,T,F,F,T,T,F] t307 = true := checkShortTree_node_of h308_ok t309_ok t316_ok
private def t317 : ShortTree := PF
private theorem t317_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,T,F,F,T,T,T] t317 = true := rfl
private def t305 : ShortTree := SN (some h306) t307 t317
private theorem t305_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,T,F,F,T,T] t305 = true := checkShortTree_node_of h306_ok t307_ok t317_ok
private def t293 : ShortTree := SN (some h294) t295 t305
private theorem t293_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,T,F,F,T] t293 = true := checkShortTree_node_of h294_ok t295_ok t305_ok
private def t290 : ShortTree := SN (some h291) t292 t293
private theorem t290_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,T,F,F] t290 = true := checkShortTree_node_of h291_ok t292_ok t293_ok
private def h319 : HereWit := (DF 2)
private theorem h319_ok : checkHereWit certSigmaS1Tbl st_1956 3 [F,F,T,F,T] h319 = true := rfl
private def t320 : ShortTree := PF
private theorem t320_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,T,F,T,F] t320 = true := rfl
private def h322 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(BP 1 [(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(BP 1 [(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 6),(DL 6),(DL 6)]))
private theorem h322_ok : checkHereWit certSigmaS1Tbl st_1956 3 [F,F,T,F,T,T] h322 = true := rfl
private def h324 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(BP 1 [(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(BP 1 [(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]))
private theorem h324_ok : checkHereWit certSigmaS1Tbl st_1956 3 [F,F,T,F,T,T,F] h324 = true := rfl
private def h326 : HereWit := (DF 2)
private theorem h326_ok : checkHereWit certSigmaS1Tbl st_1956 3 [F,F,T,F,T,T,F,F] h326 = true := rfl
private def t327 : ShortTree := PF
private theorem t327_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,T,F,T,T,F,F,F] t327 = true := rfl
private def h329 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]))
private theorem h329_ok : checkHereWit certSigmaS1Tbl st_1956 3 [F,F,T,F,T,T,F,F,T] h329 = true := rfl
private def t330 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(BP 1 [(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 6),(DL 6),(DL 6)])))))
private theorem t330_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,T,F,T,T,F,F,T,F] t330 = true := rfl
private def h332 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 6)]))
private theorem h332_ok : checkHereWit certSigmaS1Tbl st_1956 3 [F,F,T,F,T,T,F,F,T,T] h332 = true := rfl
private def t333 : ShortTree := (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1)]),(DL 0),(DL 6),(DL 6),(DL 6)]))) (SL (DF 2)) PF)
private theorem t333_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,T,F,T,T,F,F,T,T,F] t333 = true := rfl
private def t334 : ShortTree := PF
private theorem t334_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,T,F,T,T,F,F,T,T,T] t334 = true := rfl
private def t331 : ShortTree := SN (some h332) t333 t334
private theorem t331_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,T,F,T,T,F,F,T,T] t331 = true := checkShortTree_node_of h332_ok t333_ok t334_ok
private def t328 : ShortTree := SN (some h329) t330 t331
private theorem t328_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,T,F,T,T,F,F,T] t328 = true := checkShortTree_node_of h329_ok t330_ok t331_ok
private def t325 : ShortTree := SN (some h326) t327 t328
private theorem t325_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,T,F,T,T,F,F] t325 = true := checkShortTree_node_of h326_ok t327_ok t328_ok
private def t335 : ShortTree := PF
private theorem t335_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,T,F,T,T,F,T] t335 = true := rfl
private def t323 : ShortTree := SN (some h324) t325 t335
private theorem t323_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,T,F,T,T,F] t323 = true := checkShortTree_node_of h324_ok t325_ok t335_ok
private def t336 : ShortTree := PF
private theorem t336_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,T,F,T,T,T] t336 = true := rfl
private def t321 : ShortTree := SN (some h322) t323 t336
private theorem t321_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,T,F,T,T] t321 = true := checkShortTree_node_of h322_ok t323_ok t336_ok
private def t318 : ShortTree := SN (some h319) t320 t321
private theorem t318_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,T,F,T] t318 = true := checkShortTree_node_of h319_ok t320_ok t321_ok
private def t288 : ShortTree := SN (some h289) t290 t318
private theorem t288_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,T,F] t288 = true := checkShortTree_node_of h289_ok t290_ok t318_ok
private def h338 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 6)]))
private theorem h338_ok : checkHereWit certSigmaS1Tbl st_1956 3 [F,F,T,T] h338 = true := rfl
private def h340 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1)]),(DL 0),(DL 6),(DL 6),(DL 6)]))
private theorem h340_ok : checkHereWit certSigmaS1Tbl st_1956 3 [F,F,T,T,F] h340 = true := rfl
private def h342 : HereWit := (DF 2)
private theorem h342_ok : checkHereWit certSigmaS1Tbl st_1956 3 [F,F,T,T,F,F] h342 = true := rfl
private def t343 : ShortTree := PF
private theorem t343_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,T,T,F,F,F] t343 = true := rfl
private def h345 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(BP 1 [(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(BP 1 [(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 6),(DL 6),(DL 6)]))
private theorem h345_ok : checkHereWit certSigmaS1Tbl st_1956 3 [F,F,T,T,F,F,T] h345 = true := rfl
private def h347 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(BP 1 [(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(BP 1 [(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]))
private theorem h347_ok : checkHereWit certSigmaS1Tbl st_1956 3 [F,F,T,T,F,F,T,F] h347 = true := rfl
private def h349 : HereWit := (DF 2)
private theorem h349_ok : checkHereWit certSigmaS1Tbl st_1956 3 [F,F,T,T,F,F,T,F,F] h349 = true := rfl
private def t350 : ShortTree := PF
private theorem t350_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,T,T,F,F,T,F,F,F] t350 = true := rfl
private def h352 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]))
private theorem h352_ok : checkHereWit certSigmaS1Tbl st_1956 3 [F,F,T,T,F,F,T,F,F,T] h352 = true := rfl
private def t353 : ShortTree := (SN (some (DF 2)) PF (SL (DF 2)))
private theorem t353_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,T,T,F,F,T,F,F,T,F] t353 = true := rfl
private def h355 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 6)]))
private theorem h355_ok : checkHereWit certSigmaS1Tbl st_1956 3 [F,F,T,T,F,F,T,F,F,T,T] h355 = true := rfl
private def t356 : ShortTree := (SL (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1)]),(DL 0),(DL 6),(DL 6),(DL 6)])))
private theorem t356_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,T,T,F,F,T,F,F,T,T,F] t356 = true := rfl
private def t357 : ShortTree := PF
private theorem t357_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,T,T,F,F,T,F,F,T,T,T] t357 = true := rfl
private def t354 : ShortTree := SN (some h355) t356 t357
private theorem t354_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,T,T,F,F,T,F,F,T,T] t354 = true := checkShortTree_node_of h355_ok t356_ok t357_ok
private def t351 : ShortTree := SN (some h352) t353 t354
private theorem t351_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,T,T,F,F,T,F,F,T] t351 = true := checkShortTree_node_of h352_ok t353_ok t354_ok
private def t348 : ShortTree := SN (some h349) t350 t351
private theorem t348_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,T,T,F,F,T,F,F] t348 = true := checkShortTree_node_of h349_ok t350_ok t351_ok
private def t358 : ShortTree := PF
private theorem t358_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,T,T,F,F,T,F,T] t358 = true := rfl
private def t346 : ShortTree := SN (some h347) t348 t358
private theorem t346_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,T,T,F,F,T,F] t346 = true := checkShortTree_node_of h347_ok t348_ok t358_ok
private def t359 : ShortTree := PF
private theorem t359_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,T,T,F,F,T,T] t359 = true := rfl
private def t344 : ShortTree := SN (some h345) t346 t359
private theorem t344_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,T,T,F,F,T] t344 = true := checkShortTree_node_of h345_ok t346_ok t359_ok
private def t341 : ShortTree := SN (some h342) t343 t344
private theorem t341_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,T,T,F,F] t341 = true := checkShortTree_node_of h342_ok t343_ok t344_ok
private def t360 : ShortTree := PF
private theorem t360_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,T,T,F,T] t360 = true := rfl
private def t339 : ShortTree := SN (some h340) t341 t360
private theorem t339_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,T,T,F] t339 = true := checkShortTree_node_of h340_ok t341_ok t360_ok
private def t361 : ShortTree := PF
private theorem t361_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,T,T,T] t361 = true := rfl
private def t337 : ShortTree := SN (some h338) t339 t361
private theorem t337_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,T,T] t337 = true := checkShortTree_node_of h338_ok t339_ok t361_ok
private def t279 : ShortTree := SN (some h280) t288 t337
private theorem t279_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F,T] t279 = true := checkShortTree_node_of h280_ok t288_ok t337_ok
private def t276 : ShortTree := SN (some h277) t278 t279
private theorem t276_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,F] t276 = true := checkShortTree_node_of h277_ok t278_ok t279_ok
private def h363 : HereWit := (DF 2)
private theorem h363_ok : checkHereWit certSigmaS1Tbl st_1956 3 [F,T] h363 = true := rfl
private def t364 : ShortTree := (PL 2 1)
private theorem t364_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,T,F] t364 = true := rfl
private def h366 : HereWit := (HD (BP 0 [(DR 6),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]))
private theorem h366_ok : checkHereWit certSigmaS1Tbl st_1956 3 [F,T,T] h366 = true := rfl
private def h368 : HereWit := (HD (BP 0 [(DR 6),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]))
private theorem h368_ok : checkHereWit certSigmaS1Tbl st_1956 3 [F,T,T,F] h368 = true := rfl
private def h370 : HereWit := (DF 2)
private theorem h370_ok : checkHereWit certSigmaS1Tbl st_1956 3 [F,T,T,F,F] h370 = true := rfl
private def t371 : ShortTree := PF
private theorem t371_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,T,T,F,F,F] t371 = true := rfl
private def h373 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]))
private theorem h373_ok : checkHereWit certSigmaS1Tbl st_1956 3 [F,T,T,F,F,T] h373 = true := rfl
private def h375 : HereWit := (DF 2)
private theorem h375_ok : checkHereWit certSigmaS1Tbl st_1956 3 [F,T,T,F,F,T,F] h375 = true := rfl
private def t376 : ShortTree := (PL 2 1)
private theorem t376_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,T,T,F,F,T,F,F] t376 = true := rfl
private def h378 : HereWit := (DF 2)
private theorem h378_ok : checkHereWit certSigmaS1Tbl st_1956 3 [F,T,T,F,F,T,F,T] h378 = true := rfl
private def t379 : ShortTree := PF
private theorem t379_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,T,T,F,F,T,F,T,F] t379 = true := rfl
private def h381 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(BP 1 [(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 6),(DL 6),(DL 6)]))
private theorem h381_ok : checkHereWit certSigmaS1Tbl st_1956 3 [F,T,T,F,F,T,F,T,T] h381 = true := rfl
private def t382 : ShortTree := (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]))) (SN (some (DF 2)) PF (SL (DF 2))) PF)
private theorem t382_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,T,T,F,F,T,F,T,T,F] t382 = true := rfl
private def t383 : ShortTree := PF
private theorem t383_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,T,T,F,F,T,F,T,T,T] t383 = true := rfl
private def t380 : ShortTree := SN (some h381) t382 t383
private theorem t380_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,T,T,F,F,T,F,T,T] t380 = true := checkShortTree_node_of h381_ok t382_ok t383_ok
private def t377 : ShortTree := SN (some h378) t379 t380
private theorem t377_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,T,T,F,F,T,F,T] t377 = true := checkShortTree_node_of h378_ok t379_ok t380_ok
private def t374 : ShortTree := SN (some h375) t376 t377
private theorem t374_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,T,T,F,F,T,F] t374 = true := checkShortTree_node_of h375_ok t376_ok t377_ok
private def h385 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 6)]))
private theorem h385_ok : checkHereWit certSigmaS1Tbl st_1956 3 [F,T,T,F,F,T,T] h385 = true := rfl
private def h387 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1)]),(DL 0),(DL 6),(DL 6),(DL 6)]))
private theorem h387_ok : checkHereWit certSigmaS1Tbl st_1956 3 [F,T,T,F,F,T,T,F] h387 = true := rfl
private def h389 : HereWit := (DF 2)
private theorem h389_ok : checkHereWit certSigmaS1Tbl st_1956 3 [F,T,T,F,F,T,T,F,F] h389 = true := rfl
private def t390 : ShortTree := PF
private theorem t390_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,T,T,F,F,T,T,F,F,F] t390 = true := rfl
private def h392 : HereWit := (HD (BP 0 [(DR 6),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]))
private theorem h392_ok : checkHereWit certSigmaS1Tbl st_1956 3 [F,T,T,F,F,T,T,F,F,T] h392 = true := rfl
private def t393 : ShortTree := (SN (some (HD (BP 0 [(DR 6),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]))) (SL (DF 2)) PF)
private theorem t393_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,T,T,F,F,T,T,F,F,T,F] t393 = true := rfl
private def t394 : ShortTree := PF
private theorem t394_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,T,T,F,F,T,T,F,F,T,T] t394 = true := rfl
private def t391 : ShortTree := SN (some h392) t393 t394
private theorem t391_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,T,T,F,F,T,T,F,F,T] t391 = true := checkShortTree_node_of h392_ok t393_ok t394_ok
private def t388 : ShortTree := SN (some h389) t390 t391
private theorem t388_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,T,T,F,F,T,T,F,F] t388 = true := checkShortTree_node_of h389_ok t390_ok t391_ok
private def t395 : ShortTree := PF
private theorem t395_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,T,T,F,F,T,T,F,T] t395 = true := rfl
private def t386 : ShortTree := SN (some h387) t388 t395
private theorem t386_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,T,T,F,F,T,T,F] t386 = true := checkShortTree_node_of h387_ok t388_ok t395_ok
private def t396 : ShortTree := PF
private theorem t396_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,T,T,F,F,T,T,T] t396 = true := rfl
private def t384 : ShortTree := SN (some h385) t386 t396
private theorem t384_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,T,T,F,F,T,T] t384 = true := checkShortTree_node_of h385_ok t386_ok t396_ok
private def t372 : ShortTree := SN (some h373) t374 t384
private theorem t372_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,T,T,F,F,T] t372 = true := checkShortTree_node_of h373_ok t374_ok t384_ok
private def t369 : ShortTree := SN (some h370) t371 t372
private theorem t369_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,T,T,F,F] t369 = true := checkShortTree_node_of h370_ok t371_ok t372_ok
private def t397 : ShortTree := PF
private theorem t397_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,T,T,F,T] t397 = true := rfl
private def t367 : ShortTree := SN (some h368) t369 t397
private theorem t367_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,T,T,F] t367 = true := checkShortTree_node_of h368_ok t369_ok t397_ok
private def t398 : ShortTree := PF
private theorem t398_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,T,T,T] t398 = true := rfl
private def t365 : ShortTree := SN (some h366) t367 t398
private theorem t365_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,T,T] t365 = true := checkShortTree_node_of h366_ok t367_ok t398_ok
private def t362 : ShortTree := SN (some h363) t364 t365
private theorem t362_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F,T] t362 = true := checkShortTree_node_of h363_ok t364_ok t365_ok
private def t274 : ShortTree := SN (some h275) t276 t362
private theorem t274_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [F] t274 = true := checkShortTree_node_of h275_ok t276_ok t362_ok
private def h400 : HereWit := (HD (BP 0 [(DR 6),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6),(DR 6),(DR 6)]))
private theorem h400_ok : checkHereWit certSigmaS1Tbl st_1956 3 [T] h400 = true := rfl
private def h402 : HereWit := (HD (BP 0 [(DR 6),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6),(DR 6),(DR 6)]))
private theorem h402_ok : checkHereWit certSigmaS1Tbl st_1956 3 [T,F] h402 = true := rfl
private def h404 : HereWit := (DF 2)
private theorem h404_ok : checkHereWit certSigmaS1Tbl st_1956 3 [T,F,F] h404 = true := rfl
private def t405 : ShortTree := PF
private theorem t405_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,F,F] t405 = true := rfl
private def h407 : HereWit := (HD (BP 0 [(DR 6),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6),(DR 6),(DR 6)]))
private theorem h407_ok : checkHereWit certSigmaS1Tbl st_1956 3 [T,F,F,T] h407 = true := rfl
private def h409 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(BP 1 [(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(BP 1 [(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]))
private theorem h409_ok : checkHereWit certSigmaS1Tbl st_1956 3 [T,F,F,T,F] h409 = true := rfl
private def h411 : HereWit := (DF 2)
private theorem h411_ok : checkHereWit certSigmaS1Tbl st_1956 3 [T,F,F,T,F,F] h411 = true := rfl
private def t412 : ShortTree := PF
private theorem t412_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,F,T,F,F,F] t412 = true := rfl
private def h414 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]))
private theorem h414_ok : checkHereWit certSigmaS1Tbl st_1956 3 [T,F,F,T,F,F,T] h414 = true := rfl
private def h416 : HereWit := (DF 2)
private theorem h416_ok : checkHereWit certSigmaS1Tbl st_1956 3 [T,F,F,T,F,F,T,F] h416 = true := rfl
private def t417 : ShortTree := PF
private theorem t417_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,F,T,F,F,T,F,F] t417 = true := rfl
private def h419 : HereWit := (DF 2)
private theorem h419_ok : checkHereWit certSigmaS1Tbl st_1956 3 [T,F,F,T,F,F,T,F,T] h419 = true := rfl
private def t420 : ShortTree := PF
private theorem t420_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,F,T,F,F,T,F,T,F] t420 = true := rfl
private def h422 : HereWit := (HD (BP 0 [(DR 6),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]))
private theorem h422_ok : checkHereWit certSigmaS1Tbl st_1956 3 [T,F,F,T,F,F,T,F,T,T] h422 = true := rfl
private def t423 : ShortTree := (SN (some (HD (BP 0 [(DR 6),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6),(DR 6)]))) (SL (DF 2)) PF)
private theorem t423_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,F,T,F,F,T,F,T,T,F] t423 = true := rfl
private def t424 : ShortTree := PF
private theorem t424_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,F,T,F,F,T,F,T,T,T] t424 = true := rfl
private def t421 : ShortTree := SN (some h422) t423 t424
private theorem t421_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,F,T,F,F,T,F,T,T] t421 = true := checkShortTree_node_of h422_ok t423_ok t424_ok
private def t418 : ShortTree := SN (some h419) t420 t421
private theorem t418_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,F,T,F,F,T,F,T] t418 = true := checkShortTree_node_of h419_ok t420_ok t421_ok
private def t415 : ShortTree := SN (some h416) t417 t418
private theorem t415_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,F,T,F,F,T,F] t415 = true := checkShortTree_node_of h416_ok t417_ok t418_ok
private def h426 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 6)]))
private theorem h426_ok : checkHereWit certSigmaS1Tbl st_1956 3 [T,F,F,T,F,F,T,T] h426 = true := rfl
private def h428 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1)]),(DL 0),(DL 6),(DL 6),(DL 6)]))
private theorem h428_ok : checkHereWit certSigmaS1Tbl st_1956 3 [T,F,F,T,F,F,T,T,F] h428 = true := rfl
private def h430 : HereWit := (DF 2)
private theorem h430_ok : checkHereWit certSigmaS1Tbl st_1956 3 [T,F,F,T,F,F,T,T,F,F] h430 = true := rfl
private def t431 : ShortTree := PF
private theorem t431_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,F,T,F,F,T,T,F,F,F] t431 = true := rfl
private def h433 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(BP 1 [(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 6)]))
private theorem h433_ok : checkHereWit certSigmaS1Tbl st_1956 3 [T,F,F,T,F,F,T,T,F,F,T] h433 = true := rfl
private def t434 : ShortTree := (SL (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(BP 1 [(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 6)])))
private theorem t434_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,F,T,F,F,T,T,F,F,T,F] t434 = true := rfl
private def t435 : ShortTree := PF
private theorem t435_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,F,T,F,F,T,T,F,F,T,T] t435 = true := rfl
private def t432 : ShortTree := SN (some h433) t434 t435
private theorem t432_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,F,T,F,F,T,T,F,F,T] t432 = true := checkShortTree_node_of h433_ok t434_ok t435_ok
private def t429 : ShortTree := SN (some h430) t431 t432
private theorem t429_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,F,T,F,F,T,T,F,F] t429 = true := checkShortTree_node_of h430_ok t431_ok t432_ok
private def t436 : ShortTree := PF
private theorem t436_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,F,T,F,F,T,T,F,T] t436 = true := rfl
private def t427 : ShortTree := SN (some h428) t429 t436
private theorem t427_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,F,T,F,F,T,T,F] t427 = true := checkShortTree_node_of h428_ok t429_ok t436_ok
private def t437 : ShortTree := PF
private theorem t437_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,F,T,F,F,T,T,T] t437 = true := rfl
private def t425 : ShortTree := SN (some h426) t427 t437
private theorem t425_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,F,T,F,F,T,T] t425 = true := checkShortTree_node_of h426_ok t427_ok t437_ok
private def t413 : ShortTree := SN (some h414) t415 t425
private theorem t413_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,F,T,F,F,T] t413 = true := checkShortTree_node_of h414_ok t415_ok t425_ok
private def t410 : ShortTree := SN (some h411) t412 t413
private theorem t410_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,F,T,F,F] t410 = true := checkShortTree_node_of h411_ok t412_ok t413_ok
private def h439 : HereWit := (DF 2)
private theorem h439_ok : checkHereWit certSigmaS1Tbl st_1956 3 [T,F,F,T,F,T] h439 = true := rfl
private def t440 : ShortTree := PF
private theorem t440_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,F,T,F,T,F] t440 = true := rfl
private def h442 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(BP 1 [(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 6),(DL 6),(DL 6)]))
private theorem h442_ok : checkHereWit certSigmaS1Tbl st_1956 3 [T,F,F,T,F,T,T] h442 = true := rfl
private def h444 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(BP 1 [(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])]))
private theorem h444_ok : checkHereWit certSigmaS1Tbl st_1956 3 [T,F,F,T,F,T,T,F] h444 = true := rfl
private def h446 : HereWit := (DF 2)
private theorem h446_ok : checkHereWit certSigmaS1Tbl st_1956 3 [T,F,F,T,F,T,T,F,F] h446 = true := rfl
private def t447 : ShortTree := PF
private theorem t447_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,F,T,F,T,T,F,F,F] t447 = true := rfl
private def h449 : HereWit := (DF 2)
private theorem h449_ok : checkHereWit certSigmaS1Tbl st_1956 3 [T,F,F,T,F,T,T,F,F,T] h449 = true := rfl
private def t450 : ShortTree := (PL 2 1)
private theorem t450_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,F,T,F,T,T,F,F,T,F] t450 = true := rfl
private def h452 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 6)]))
private theorem h452_ok : checkHereWit certSigmaS1Tbl st_1956 3 [T,F,F,T,F,T,T,F,F,T,T] h452 = true := rfl
private def t453 : ShortTree := (SL (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1)]),(DL 0),(DL 6),(DL 6),(DL 6)])))
private theorem t453_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,F,T,F,T,T,F,F,T,T,F] t453 = true := rfl
private def t454 : ShortTree := PF
private theorem t454_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,F,T,F,T,T,F,F,T,T,T] t454 = true := rfl
private def t451 : ShortTree := SN (some h452) t453 t454
private theorem t451_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,F,T,F,T,T,F,F,T,T] t451 = true := checkShortTree_node_of h452_ok t453_ok t454_ok
private def t448 : ShortTree := SN (some h449) t450 t451
private theorem t448_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,F,T,F,T,T,F,F,T] t448 = true := checkShortTree_node_of h449_ok t450_ok t451_ok
private def t445 : ShortTree := SN (some h446) t447 t448
private theorem t445_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,F,T,F,T,T,F,F] t445 = true := checkShortTree_node_of h446_ok t447_ok t448_ok
private def t455 : ShortTree := PF
private theorem t455_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,F,T,F,T,T,F,T] t455 = true := rfl
private def t443 : ShortTree := SN (some h444) t445 t455
private theorem t443_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,F,T,F,T,T,F] t443 = true := checkShortTree_node_of h444_ok t445_ok t455_ok
private def t456 : ShortTree := PF
private theorem t456_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,F,T,F,T,T,T] t456 = true := rfl
private def t441 : ShortTree := SN (some h442) t443 t456
private theorem t441_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,F,T,F,T,T] t441 = true := checkShortTree_node_of h442_ok t443_ok t456_ok
private def t438 : ShortTree := SN (some h439) t440 t441
private theorem t438_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,F,T,F,T] t438 = true := checkShortTree_node_of h439_ok t440_ok t441_ok
private def t408 : ShortTree := SN (some h409) t410 t438
private theorem t408_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,F,T,F] t408 = true := checkShortTree_node_of h409_ok t410_ok t438_ok
private def h458 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 6)]))
private theorem h458_ok : checkHereWit certSigmaS1Tbl st_1956 3 [T,F,F,T,T] h458 = true := rfl
private def h460 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1)]),(DL 0),(DL 6),(DL 6),(DL 6)]))
private theorem h460_ok : checkHereWit certSigmaS1Tbl st_1956 3 [T,F,F,T,T,F] h460 = true := rfl
private def h462 : HereWit := (DF 2)
private theorem h462_ok : checkHereWit certSigmaS1Tbl st_1956 3 [T,F,F,T,T,F,F] h462 = true := rfl
private def t463 : ShortTree := PF
private theorem t463_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,F,T,T,F,F,F] t463 = true := rfl
private def h465 : HereWit := (HD (BP 0 [(DR 6),(DR 6),(DR 6),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6),(DR 6),(DR 6)]))
private theorem h465_ok : checkHereWit certSigmaS1Tbl st_1956 3 [T,F,F,T,T,F,F,T] h465 = true := rfl
private def h467 : HereWit := (HD (BP 0 [(DR 6),(DR 6),(DR 6),(DR 6),(BS 1 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DR 6),(DR 6),(DR 6),(DR 6)]))
private theorem h467_ok : checkHereWit certSigmaS1Tbl st_1956 3 [T,F,F,T,T,F,F,T,F] h467 = true := rfl
private def h469 : HereWit := (DF 2)
private theorem h469_ok : checkHereWit certSigmaS1Tbl st_1956 3 [T,F,F,T,T,F,F,T,F,F] h469 = true := rfl
private def t470 : ShortTree := PF
private theorem t470_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,F,T,T,F,F,T,F,F,F] t470 = true := rfl
private def h472 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 6)]))
private theorem h472_ok : checkHereWit certSigmaS1Tbl st_1956 3 [T,F,F,T,T,F,F,T,F,F,T] h472 = true := rfl
private def t473 : ShortTree := (SL (DF 2))
private theorem t473_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,F,T,T,F,F,T,F,F,T,F] t473 = true := rfl
private def t474 : ShortTree := (SL (HD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DR 7),(DG 0 1),(DG 0 1)]),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 6)])))
private theorem t474_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,F,T,T,F,F,T,F,F,T,T] t474 = true := rfl
private def t471 : ShortTree := SN (some h472) t473 t474
private theorem t471_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,F,T,T,F,F,T,F,F,T] t471 = true := checkShortTree_node_of h472_ok t473_ok t474_ok
private def t468 : ShortTree := SN (some h469) t470 t471
private theorem t468_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,F,T,T,F,F,T,F,F] t468 = true := checkShortTree_node_of h469_ok t470_ok t471_ok
private def t475 : ShortTree := PF
private theorem t475_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,F,T,T,F,F,T,F,T] t475 = true := rfl
private def t466 : ShortTree := SN (some h467) t468 t475
private theorem t466_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,F,T,T,F,F,T,F] t466 = true := checkShortTree_node_of h467_ok t468_ok t475_ok
private def t476 : ShortTree := PF
private theorem t476_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,F,T,T,F,F,T,T] t476 = true := rfl
private def t464 : ShortTree := SN (some h465) t466 t476
private theorem t464_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,F,T,T,F,F,T] t464 = true := checkShortTree_node_of h465_ok t466_ok t476_ok
private def t461 : ShortTree := SN (some h462) t463 t464
private theorem t461_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,F,T,T,F,F] t461 = true := checkShortTree_node_of h462_ok t463_ok t464_ok
private def t477 : ShortTree := PF
private theorem t477_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,F,T,T,F,T] t477 = true := rfl
private def t459 : ShortTree := SN (some h460) t461 t477
private theorem t459_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,F,T,T,F] t459 = true := checkShortTree_node_of h460_ok t461_ok t477_ok
private def t478 : ShortTree := PF
private theorem t478_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,F,T,T,T] t478 = true := rfl
private def t457 : ShortTree := SN (some h458) t459 t478
private theorem t457_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,F,T,T] t457 = true := checkShortTree_node_of h458_ok t459_ok t478_ok
private def t406 : ShortTree := SN (some h407) t408 t457
private theorem t406_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,F,T] t406 = true := checkShortTree_node_of h407_ok t408_ok t457_ok
private def t403 : ShortTree := SN (some h404) t405 t406
private theorem t403_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,F] t403 = true := checkShortTree_node_of h404_ok t405_ok t406_ok
private def t479 : ShortTree := (PL 2 1)
private theorem t479_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F,T] t479 = true := rfl
private def t401 : ShortTree := SN (some h402) t403 t479
private theorem t401_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,F] t401 = true := checkShortTree_node_of h402_ok t403_ok t479_ok
private def t480 : ShortTree := (PL 2 1)
private theorem t480_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T,T] t480 = true := rfl
private def t399 : ShortTree := SN (some h400) t401 t480
private theorem t399_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [T] t399 = true := checkShortTree_node_of h400_ok t401_ok t480_ok
private def t273 : ShortTree := SN none t274 t399
private theorem t273_ok : checkShortTree certSigmaS1Tbl st_1956 3 T [] t273 = true := checkShortTree_node_of rfl t274_ok t399_ok
private theorem st_1956_ok : ∃ st mv, certSigmaS1Tbl.get 1956 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1956) (mv := MF 3 T (LS (SW 2230 0 1 2 3 [0,1,2,3,4,5,6,7,8])) t273) rfl (checkSigmaMove_freeze_of rfl rfl t273_ok)

private def st_1957 : SState := (SS [(SF [0,0] [[F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,F,T]] [T] [])] 3)
private def lst_1957 : SState := ⟨st_1957.frags, setBit4 st_1957.lmask 2⟩
private def d481_tl : List DesubTree := [(BP 0 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(BP 0 [(DG 2 0),(DG 2 0),(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DL 6),(DL 6),(DL 6)]
private theorem d481_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1957 A0 2 T 6 d481_tl = true := rfl
private def d482 : DesubTree := (DL 6)
private theorem d482_ok : checkDesubTree certSigmaS1Tbl lst_1957 (A0.setS 2 5) d482 = true := rfl
private def d481_l5 : List DesubTree := d482 :: d481_tl
private theorem d481_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1957 A0 2 T 5 d481_l5 = true := checkDesubChildren_cons_of d482_ok d481_tl_ok
private def d483 : DesubTree := (BP 0 [(DG 2 0),(DG 2 0),(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d483_ok : checkDesubTree certSigmaS1Tbl lst_1957 (A0.setS 2 4) d483 = true := rfl
private def d481_l4 : List DesubTree := d483 :: d481_l5
private theorem d481_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1957 A0 2 T 4 d481_l4 = true := checkDesubChildren_cons_of d483_ok d481_l5_ok
private def d484 : DesubTree := (DL 6)
private theorem d484_ok : checkDesubTree certSigmaS1Tbl lst_1957 (A0.setS 2 3) d484 = true := rfl
private def d481_l3 : List DesubTree := d484 :: d481_l4
private theorem d481_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1957 A0 2 T 3 d481_l3 = true := checkDesubChildren_cons_of d484_ok d481_l4_ok
private def d485 : DesubTree := (DL 6)
private theorem d485_ok : checkDesubTree certSigmaS1Tbl lst_1957 (A0.setS 2 2) d485 = true := rfl
private def d481_l2 : List DesubTree := d485 :: d481_l3
private theorem d481_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1957 A0 2 T 2 d481_l2 = true := checkDesubChildren_cons_of d485_ok d481_l3_ok
private def d486 : DesubTree := (BP 0 [(DG 2 0),(DG 2 0),(DG 2 0),(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(BP 1 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 1 0)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d486_ok : checkDesubTree certSigmaS1Tbl lst_1957 (A0.setS 2 1) d486 = true := rfl
private def d481_l1 : List DesubTree := d486 :: d481_l2
private theorem d481_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1957 A0 2 T 1 d481_l1 = true := checkDesubChildren_cons_of d486_ok d481_l2_ok
private def d487 : DesubTree := (BP 0 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 2 0),(DG 2 0),(BS 1 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)])])
private theorem d487_ok : checkDesubTree certSigmaS1Tbl lst_1957 (A0.setS 2 0) d487 = true := rfl
private def d481_l0 : List DesubTree := d487 :: d481_l1
private theorem d481_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1957 A0 2 T 0 d481_l0 = true := checkDesubChildren_cons_of d487_ok d481_l1_ok
private def d481 : DesubTree := BS 2 d481_l0
private theorem d481_ok : checkDesubTree certSigmaS1Tbl lst_1957 A0 d481 = true := checkDesubTree_branchS_of rfl d481_l0_ok
private def t489 : ShortTree := (PL 8 1)
private theorem t489_ok : checkShortTree certSigmaS1Tbl st_1957 2 T [F] t489 = true := rfl
private def h491 : HereWit := (DF 8)
private theorem h491_ok : checkHereWit certSigmaS1Tbl st_1957 2 [T] h491 = true := rfl
private def h493 : HereWit := (DF 8)
private theorem h493_ok : checkHereWit certSigmaS1Tbl st_1957 2 [T,F] h493 = true := rfl
private def h495 : HereWit := (DF 2)
private theorem h495_ok : checkHereWit certSigmaS1Tbl st_1957 2 [T,F,F] h495 = true := rfl
private def t496 : ShortTree := PF
private theorem t496_ok : checkShortTree certSigmaS1Tbl st_1957 2 T [T,F,F,F] t496 = true := rfl
private def h498 : HereWit := (DF 8)
private theorem h498_ok : checkHereWit certSigmaS1Tbl st_1957 2 [T,F,F,T] h498 = true := rfl
private def t499 : ShortTree := (PL 8 1)
private theorem t499_ok : checkShortTree certSigmaS1Tbl st_1957 2 T [T,F,F,T,F] t499 = true := rfl
private def h501 : HereWit := (DF 8)
private theorem h501_ok : checkHereWit certSigmaS1Tbl st_1957 2 [T,F,F,T,T] h501 = true := rfl
private def t502 : ShortTree := (SN (some (DF 8)) (SN (some (DF 2)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 2)) PF (SN (some (HD (BS 0 [(DL 0),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(DL 6),(DL 0),(DL 6),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 6)]))) (SL (DF 2)) (SL (DF 8)))) PF) PF)) PF)
private theorem t502_ok : checkShortTree certSigmaS1Tbl st_1957 2 T [T,F,F,T,T,F] t502 = true := rfl
private def t503 : ShortTree := PF
private theorem t503_ok : checkShortTree certSigmaS1Tbl st_1957 2 T [T,F,F,T,T,T] t503 = true := rfl
private def t500 : ShortTree := SN (some h501) t502 t503
private theorem t500_ok : checkShortTree certSigmaS1Tbl st_1957 2 T [T,F,F,T,T] t500 = true := checkShortTree_node_of h501_ok t502_ok t503_ok
private def t497 : ShortTree := SN (some h498) t499 t500
private theorem t497_ok : checkShortTree certSigmaS1Tbl st_1957 2 T [T,F,F,T] t497 = true := checkShortTree_node_of h498_ok t499_ok t500_ok
private def t494 : ShortTree := SN (some h495) t496 t497
private theorem t494_ok : checkShortTree certSigmaS1Tbl st_1957 2 T [T,F,F] t494 = true := checkShortTree_node_of h495_ok t496_ok t497_ok
private def t504 : ShortTree := (PL 2 1)
private theorem t504_ok : checkShortTree certSigmaS1Tbl st_1957 2 T [T,F,T] t504 = true := rfl
private def t492 : ShortTree := SN (some h493) t494 t504
private theorem t492_ok : checkShortTree certSigmaS1Tbl st_1957 2 T [T,F] t492 = true := checkShortTree_node_of h493_ok t494_ok t504_ok
private def t505 : ShortTree := (PL 2 1)
private theorem t505_ok : checkShortTree certSigmaS1Tbl st_1957 2 T [T,T] t505 = true := rfl
private def t490 : ShortTree := SN (some h491) t492 t505
private theorem t490_ok : checkShortTree certSigmaS1Tbl st_1957 2 T [T] t490 = true := checkShortTree_node_of h491_ok t492_ok t505_ok
private def t488 : ShortTree := SN none t489 t490
private theorem t488_ok : checkShortTree certSigmaS1Tbl st_1957 2 T [] t488 = true := checkShortTree_node_of rfl t489_ok t490_ok
private theorem st_1957_ok : ∃ st mv, certSigmaS1Tbl.get 1957 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1957) (mv := MF 2 T (LD d481) t488) rfl (checkSigmaMove_freeze_of rfl d481_ok t488_ok)

private def st_1958 : SState := (SS [(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 3)
private def h508 : HereWit := (DF 8)
private theorem h508_ok : checkHereWit certSigmaS1Tbl st_1958 2 [F] h508 = true := rfl
private def h510 : HereWit := (DF 2)
private theorem h510_ok : checkHereWit certSigmaS1Tbl st_1958 2 [F,F] h510 = true := rfl
private def t511 : ShortTree := PF
private theorem t511_ok : checkShortTree certSigmaS1Tbl st_1958 2 T [F,F,F] t511 = true := rfl
private def h513 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 0),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 6),(DL 0),(DL 6),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 2 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 6)]))
private theorem h513_ok : checkHereWit certSigmaS1Tbl st_1958 2 [F,F,T] h513 = true := rfl
private def t514 : ShortTree := (SN (some (DF 8)) (SN (some (DF 2)) PF (SN (some (HS (SW 2234 0 1 0 0 [6,0,2,1,7,3,4,5]))) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 2)) PF (SL (HS (SW 2235 0 1 0 0 [6,0,2,1,7,3,4,5])))) PF) PF))) (PL 8 1))) (PL 8 1))
private theorem t514_ok : checkShortTree certSigmaS1Tbl st_1958 2 T [F,F,T,F] t514 = true := rfl
private def t515 : ShortTree := (PL 8 1)
private theorem t515_ok : checkShortTree certSigmaS1Tbl st_1958 2 T [F,F,T,T] t515 = true := rfl
private def t512 : ShortTree := SN (some h513) t514 t515
private theorem t512_ok : checkShortTree certSigmaS1Tbl st_1958 2 T [F,F,T] t512 = true := checkShortTree_node_of h513_ok t514_ok t515_ok
private def t509 : ShortTree := SN (some h510) t511 t512
private theorem t509_ok : checkShortTree certSigmaS1Tbl st_1958 2 T [F,F] t509 = true := checkShortTree_node_of h510_ok t511_ok t512_ok
private def t516 : ShortTree := (PL 8 1)
private theorem t516_ok : checkShortTree certSigmaS1Tbl st_1958 2 T [F,T] t516 = true := rfl
private def t507 : ShortTree := SN (some h508) t509 t516
private theorem t507_ok : checkShortTree certSigmaS1Tbl st_1958 2 T [F] t507 = true := checkShortTree_node_of h508_ok t509_ok t516_ok
private def t517 : ShortTree := (PL 8 1)
private theorem t517_ok : checkShortTree certSigmaS1Tbl st_1958 2 T [T] t517 = true := rfl
private def t506 : ShortTree := SN none t507 t517
private theorem t506_ok : checkShortTree certSigmaS1Tbl st_1958 2 T [] t506 = true := checkShortTree_node_of rfl t507_ok t517_ok
private theorem st_1958_ok : ∃ st mv, certSigmaS1Tbl.get 1958 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1958) (mv := MF 2 T (LS (SW 2233 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t506) rfl (checkSigmaMove_freeze_of rfl rfl t506_ok)

private def st_1959 : SState := (SS [(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,T]] [T] [])] 3)
private def h520 : HereWit := (DF 8)
private theorem h520_ok : checkHereWit certSigmaS1Tbl st_1959 2 [F] h520 = true := rfl
private def h522 : HereWit := (DF 2)
private theorem h522_ok : checkHereWit certSigmaS1Tbl st_1959 2 [F,F] h522 = true := rfl
private def t523 : ShortTree := PF
private theorem t523_ok : checkShortTree certSigmaS1Tbl st_1959 2 T [F,F,F] t523 = true := rfl
private def h525 : HereWit := (HD (BS 0 [(DL 0),(DL 0),(DL 6),(BP 0 [(DG 0 0),(DG 2 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 0),(BP 0 [(DG 0 0),(DG 2 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 6),(DL 0),(DL 6),(BP 0 [(DG 0 0),(DG 0 0),(DG 0 0),(DG 2 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0),(DG 0 0)]),(DL 6)]))
private theorem h525_ok : checkHereWit certSigmaS1Tbl st_1959 2 [F,F,T] h525 = true := rfl
private def h527 : HereWit := (DF 8)
private theorem h527_ok : checkHereWit certSigmaS1Tbl st_1959 2 [F,F,T,F] h527 = true := rfl
private def t528 : ShortTree := (SN (some (DF 2)) PF (SN (some (HS (SW 2237 0 1 0 0 [6,0,2,1,7,3,4,5]))) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 2)) PF (SL (HS (SW 2238 0 1 0 0 [6,0,2,1,7,3,4,5])))) PF) PF))) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 2)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SL (DF 2)) PF) PF)) PF) PF)))
private theorem t528_ok : checkShortTree certSigmaS1Tbl st_1959 2 T [F,F,T,F,F] t528 = true := rfl
private def t529 : ShortTree := (PL 8 1)
private theorem t529_ok : checkShortTree certSigmaS1Tbl st_1959 2 T [F,F,T,F,T] t529 = true := rfl
private def t526 : ShortTree := SN (some h527) t528 t529
private theorem t526_ok : checkShortTree certSigmaS1Tbl st_1959 2 T [F,F,T,F] t526 = true := checkShortTree_node_of h527_ok t528_ok t529_ok
private def t530 : ShortTree := (PL 8 1)
private theorem t530_ok : checkShortTree certSigmaS1Tbl st_1959 2 T [F,F,T,T] t530 = true := rfl
private def t524 : ShortTree := SN (some h525) t526 t530
private theorem t524_ok : checkShortTree certSigmaS1Tbl st_1959 2 T [F,F,T] t524 = true := checkShortTree_node_of h525_ok t526_ok t530_ok
private def t521 : ShortTree := SN (some h522) t523 t524
private theorem t521_ok : checkShortTree certSigmaS1Tbl st_1959 2 T [F,F] t521 = true := checkShortTree_node_of h522_ok t523_ok t524_ok
private def t531 : ShortTree := (PL 8 1)
private theorem t531_ok : checkShortTree certSigmaS1Tbl st_1959 2 T [F,T] t531 = true := rfl
private def t519 : ShortTree := SN (some h520) t521 t531
private theorem t519_ok : checkShortTree certSigmaS1Tbl st_1959 2 T [F] t519 = true := checkShortTree_node_of h520_ok t521_ok t531_ok
private def t532 : ShortTree := (PL 8 1)
private theorem t532_ok : checkShortTree certSigmaS1Tbl st_1959 2 T [T] t532 = true := rfl
private def t518 : ShortTree := SN none t519 t532
private theorem t518_ok : checkShortTree certSigmaS1Tbl st_1959 2 T [] t518 = true := checkShortTree_node_of rfl t519_ok t532_ok
private theorem st_1959_ok : ∃ st mv, certSigmaS1Tbl.get 1959 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1959) (mv := MF 2 T (LS (SW 2236 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t518) rfl (checkSigmaMove_freeze_of rfl rfl t518_ok)

private def st_1960 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T])] 3)
private def t534 : ShortTree := (PL 8 0)
private theorem t534_ok : checkShortTree certSigmaS1Tbl st_1960 2 T [F] t534 = true := rfl
private def h536 : HereWit := (DF 8)
private theorem h536_ok : checkHereWit certSigmaS1Tbl st_1960 2 [T] h536 = true := rfl
private def t537 : ShortTree := (PL 8 0)
private theorem t537_ok : checkShortTree certSigmaS1Tbl st_1960 2 T [T,F] t537 = true := rfl
private def h539 : HereWit := (DF 7)
private theorem h539_ok : checkHereWit certSigmaS1Tbl st_1960 2 [T,T] h539 = true := rfl
private def h541 : HereWit := (DF 7)
private theorem h541_ok : checkHereWit certSigmaS1Tbl st_1960 2 [T,T,F] h541 = true := rfl
private def h543 : HereWit := (DF 3)
private theorem h543_ok : checkHereWit certSigmaS1Tbl st_1960 2 [T,T,F,F] h543 = true := rfl
private def t544 : ShortTree := PF
private theorem t544_ok : checkShortTree certSigmaS1Tbl st_1960 2 T [T,T,F,F,F] t544 = true := rfl
private def t545 : ShortTree := (SN (some (HS (SW 2240 0 1 0 0 [0,3,1,2,4,5,7,6]))) (SN (some (DF 8)) (PL 8 0) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 7)))) PF) PF))) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (DF 8))) PF) PF)) PF) PF))
private theorem t545_ok : checkShortTree certSigmaS1Tbl st_1960 2 T [T,T,F,F,T] t545 = true := rfl
private def t542 : ShortTree := SN (some h543) t544 t545
private theorem t542_ok : checkShortTree certSigmaS1Tbl st_1960 2 T [T,T,F,F] t542 = true := checkShortTree_node_of h543_ok t544_ok t545_ok
private def t546 : ShortTree := PF
private theorem t546_ok : checkShortTree certSigmaS1Tbl st_1960 2 T [T,T,F,T] t546 = true := rfl
private def t540 : ShortTree := SN (some h541) t542 t546
private theorem t540_ok : checkShortTree certSigmaS1Tbl st_1960 2 T [T,T,F] t540 = true := checkShortTree_node_of h541_ok t542_ok t546_ok
private def t547 : ShortTree := PF
private theorem t547_ok : checkShortTree certSigmaS1Tbl st_1960 2 T [T,T,T] t547 = true := rfl
private def t538 : ShortTree := SN (some h539) t540 t547
private theorem t538_ok : checkShortTree certSigmaS1Tbl st_1960 2 T [T,T] t538 = true := checkShortTree_node_of h539_ok t540_ok t547_ok
private def t535 : ShortTree := SN (some h536) t537 t538
private theorem t535_ok : checkShortTree certSigmaS1Tbl st_1960 2 T [T] t535 = true := checkShortTree_node_of h536_ok t537_ok t538_ok
private def t533 : ShortTree := SN none t534 t535
private theorem t533_ok : checkShortTree certSigmaS1Tbl st_1960 2 T [] t533 = true := checkShortTree_node_of rfl t534_ok t535_ok
private theorem st_1960_ok : ∃ st mv, certSigmaS1Tbl.get 1960 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1960) (mv := MF 2 T (LS (SW 2239 0 2 1 0 [0,1,3,2,8,4,5,7,6])) t533) rfl (checkSigmaMove_freeze_of rfl rfl t533_ok)

private def st_1961 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T])] 1)
private def t548 : ShortTree := (SN none (PL 5 0) (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (HS (SW 2242 0 0 0 0 [0,1,4,2,3]))) (PL 6 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SL (DF 5))) PF) PF)) PF) PF))) PF) PF)))
private theorem t548_ok : checkShortTree certSigmaS1Tbl st_1961 1 T [] t548 = true := rfl
private theorem st_1961_ok : ∃ st mv, certSigmaS1Tbl.get 1961 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1961) (mv := MF 1 T (LS (SW 2241 0 1 0 0 [0,1,2,3,4,5,6])) t548) rfl (checkSigmaMove_freeze_of rfl rfl t548_ok)

private def st_1962 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 1)
private def t549 : ShortTree := (SN none (SN (some (DF 2)) (SN (some (DF 2)) PF (SN (some (DF 2)) (SN (some (DF 3)) (SN (some (DF 2)) PF (SN (some (DF 3)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 2)) (SN (some (DF 3)) (SN (some (DF 2)) PF (SL (HS (SW 2244 0 0 0 0 [0,1,2])))) PF) PF))) (PL 3 0))) (PL 2 0)) (PL 2 0))) (PL 2 0)) (PL 2 0))
private theorem t549_ok : checkShortTree certSigmaS1Tbl st_1962 1 T [] t549 = true := rfl
private theorem st_1962_ok : ∃ st mv, certSigmaS1Tbl.get 1962 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1962) (mv := MF 1 T (LS (SW 2243 0 1 0 0 [0,1,2,3,4,5,6])) t549) rfl (checkSigmaMove_freeze_of rfl rfl t549_ok)

private def st_1963 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T])] 3)
private def t551 : ShortTree := (SN (some (DF 3)) (PR 3 2) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SN (some (DF 8)) (SN (some (DF 7)) (PR 7 2) (PR 3 2)) PF))) PF) (PR 7 2)))
private theorem t551_ok : checkShortTree certSigmaS1Tbl st_1963 2 F [F] t551 = true := rfl
private def h553 : HereWit := (DF 8)
private theorem h553_ok : checkHereWit certSigmaS1Tbl st_1963 2 [T] h553 = true := rfl
private def h555 : HereWit := (HD (BS 1 [(DL 4),(BP 0 [(DR 0),(DG 2 0),(DR 0),(BP 1 [(DR 4),(DG 6 0),(DR 4),(DG 7 0),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]))
private theorem h555_ok : checkHereWit certSigmaS1Tbl st_1963 2 [F,T] h555 = true := rfl
private def h557 : HereWit := (DF 3)
private theorem h557_ok : checkHereWit certSigmaS1Tbl st_1963 2 [F,F,T] h557 = true := rfl
private def t558 : ShortTree := PF
private theorem t558_ok : checkShortTree certSigmaS1Tbl st_1963 2 F [F,F,F,T] t558 = true := rfl
private def h560 : HereWit := (DF 8)
private theorem h560_ok : checkHereWit certSigmaS1Tbl st_1963 2 [T,F,F,T] h560 = true := rfl
private def h562 : HereWit := (DF 8)
private theorem h562_ok : checkHereWit certSigmaS1Tbl st_1963 2 [F,T,F,F,T] h562 = true := rfl
private def h564 : HereWit := (DF 3)
private theorem h564_ok : checkHereWit certSigmaS1Tbl st_1963 2 [F,F,T,F,F,T] h564 = true := rfl
private def t565 : ShortTree := PF
private theorem t565_ok : checkShortTree certSigmaS1Tbl st_1963 2 F [F,F,F,T,F,F,T] t565 = true := rfl
private def h567 : HereWit := (DF 3)
private theorem h567_ok : checkHereWit certSigmaS1Tbl st_1963 2 [T,F,F,T,F,F,T] h567 = true := rfl
private def t568 : ShortTree := PF
private theorem t568_ok : checkShortTree certSigmaS1Tbl st_1963 2 F [F,T,F,F,T,F,F,T] t568 = true := rfl
private def h570 : HereWit := (DF 8)
private theorem h570_ok : checkHereWit certSigmaS1Tbl st_1963 2 [T,T,F,F,T,F,F,T] h570 = true := rfl
private def h572 : HereWit := (HD (BS 1 [(DL 4),(BP 0 [(DR 0),(DG 2 0),(DR 0),(BP 1 [(DR 4),(DG 6 0),(DR 4),(DG 7 0),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]))
private theorem h572_ok : checkHereWit certSigmaS1Tbl st_1963 2 [F,T,T,F,F,T,F,F,T] h572 = true := rfl
private def t573 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 7)) (PR 7 2) (SL (HS (SW 2246 0 1 0 0 [0,1,3,2,4,5,6,7])))))
private theorem t573_ok : checkShortTree certSigmaS1Tbl st_1963 2 F [F,F,T,T,F,F,T,F,F,T] t573 = true := rfl
private def t574 : ShortTree := PF
private theorem t574_ok : checkShortTree certSigmaS1Tbl st_1963 2 F [T,F,T,T,F,F,T,F,F,T] t574 = true := rfl
private def t571 : ShortTree := SN (some h572) t573 t574
private theorem t571_ok : checkShortTree certSigmaS1Tbl st_1963 2 F [F,T,T,F,F,T,F,F,T] t571 = true := checkShortTree_node_of h572_ok t573_ok t574_ok
private def t575 : ShortTree := PF
private theorem t575_ok : checkShortTree certSigmaS1Tbl st_1963 2 F [T,T,T,F,F,T,F,F,T] t575 = true := rfl
private def t569 : ShortTree := SN (some h570) t571 t575
private theorem t569_ok : checkShortTree certSigmaS1Tbl st_1963 2 F [T,T,F,F,T,F,F,T] t569 = true := checkShortTree_node_of h570_ok t571_ok t575_ok
private def t566 : ShortTree := SN (some h567) t568 t569
private theorem t566_ok : checkShortTree certSigmaS1Tbl st_1963 2 F [T,F,F,T,F,F,T] t566 = true := checkShortTree_node_of h567_ok t568_ok t569_ok
private def t563 : ShortTree := SN (some h564) t565 t566
private theorem t563_ok : checkShortTree certSigmaS1Tbl st_1963 2 F [F,F,T,F,F,T] t563 = true := checkShortTree_node_of h564_ok t565_ok t566_ok
private def t576 : ShortTree := PF
private theorem t576_ok : checkShortTree certSigmaS1Tbl st_1963 2 F [T,F,T,F,F,T] t576 = true := rfl
private def t561 : ShortTree := SN (some h562) t563 t576
private theorem t561_ok : checkShortTree certSigmaS1Tbl st_1963 2 F [F,T,F,F,T] t561 = true := checkShortTree_node_of h562_ok t563_ok t576_ok
private def h578 : HereWit := (DF 8)
private theorem h578_ok : checkHereWit certSigmaS1Tbl st_1963 2 [T,T,F,F,T] h578 = true := rfl
private def h580 : HereWit := (DF 7)
private theorem h580_ok : checkHereWit certSigmaS1Tbl st_1963 2 [F,T,T,F,F,T] h580 = true := rfl
private def t581 : ShortTree := (PR 7 2)
private theorem t581_ok : checkShortTree certSigmaS1Tbl st_1963 2 F [F,F,T,T,F,F,T] t581 = true := rfl
private def h583 : HereWit := (DF 8)
private theorem h583_ok : checkHereWit certSigmaS1Tbl st_1963 2 [T,F,T,T,F,F,T] h583 = true := rfl
private def h585 : HereWit := (HD (BS 1 [(DL 4),(BP 0 [(DR 0),(DG 2 0),(DR 0),(BP 1 [(DR 4),(DG 6 0),(DR 4),(DG 7 0),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4)]))
private theorem h585_ok : checkHereWit certSigmaS1Tbl st_1963 2 [F,T,F,T,T,F,F,T] h585 = true := rfl
private def t586 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SL (DF 3)) PF) (PR 3 2)))
private theorem t586_ok : checkShortTree certSigmaS1Tbl st_1963 2 F [F,F,T,F,T,T,F,F,T] t586 = true := rfl
private def t587 : ShortTree := PF
private theorem t587_ok : checkShortTree certSigmaS1Tbl st_1963 2 F [T,F,T,F,T,T,F,F,T] t587 = true := rfl
private def t584 : ShortTree := SN (some h585) t586 t587
private theorem t584_ok : checkShortTree certSigmaS1Tbl st_1963 2 F [F,T,F,T,T,F,F,T] t584 = true := checkShortTree_node_of h585_ok t586_ok t587_ok
private def t588 : ShortTree := PF
private theorem t588_ok : checkShortTree certSigmaS1Tbl st_1963 2 F [T,T,F,T,T,F,F,T] t588 = true := rfl
private def t582 : ShortTree := SN (some h583) t584 t588
private theorem t582_ok : checkShortTree certSigmaS1Tbl st_1963 2 F [T,F,T,T,F,F,T] t582 = true := checkShortTree_node_of h583_ok t584_ok t588_ok
private def t579 : ShortTree := SN (some h580) t581 t582
private theorem t579_ok : checkShortTree certSigmaS1Tbl st_1963 2 F [F,T,T,F,F,T] t579 = true := checkShortTree_node_of h580_ok t581_ok t582_ok
private def t589 : ShortTree := PF
private theorem t589_ok : checkShortTree certSigmaS1Tbl st_1963 2 F [T,T,T,F,F,T] t589 = true := rfl
private def t577 : ShortTree := SN (some h578) t579 t589
private theorem t577_ok : checkShortTree certSigmaS1Tbl st_1963 2 F [T,T,F,F,T] t577 = true := checkShortTree_node_of h578_ok t579_ok t589_ok
private def t559 : ShortTree := SN (some h560) t561 t577
private theorem t559_ok : checkShortTree certSigmaS1Tbl st_1963 2 F [T,F,F,T] t559 = true := checkShortTree_node_of h560_ok t561_ok t577_ok
private def t556 : ShortTree := SN (some h557) t558 t559
private theorem t556_ok : checkShortTree certSigmaS1Tbl st_1963 2 F [F,F,T] t556 = true := checkShortTree_node_of h557_ok t558_ok t559_ok
private def t590 : ShortTree := (PR 3 2)
private theorem t590_ok : checkShortTree certSigmaS1Tbl st_1963 2 F [T,F,T] t590 = true := rfl
private def t554 : ShortTree := SN (some h555) t556 t590
private theorem t554_ok : checkShortTree certSigmaS1Tbl st_1963 2 F [F,T] t554 = true := checkShortTree_node_of h555_ok t556_ok t590_ok
private def t591 : ShortTree := (PR 7 2)
private theorem t591_ok : checkShortTree certSigmaS1Tbl st_1963 2 F [T,T] t591 = true := rfl
private def t552 : ShortTree := SN (some h553) t554 t591
private theorem t552_ok : checkShortTree certSigmaS1Tbl st_1963 2 F [T] t552 = true := checkShortTree_node_of h553_ok t554_ok t591_ok
private def t550 : ShortTree := SN none t551 t552
private theorem t550_ok : checkShortTree certSigmaS1Tbl st_1963 2 F [] t550 = true := checkShortTree_node_of rfl t551_ok t552_ok
private theorem st_1963_ok : ∃ st mv, certSigmaS1Tbl.get 1963 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1963) (mv := MF 2 F (LS (SW 2245 0 2 1 0 [0,1,3,2,8,4,5,7,6])) t550) rfl (checkSigmaMove_freeze_of rfl rfl t550_ok)

private def st_1964 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T])] 1)
private def t592 : ShortTree := (SN none (PL 6 0) (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SL (HS (SW 2248 0 0 0 0 [0,1,2,4,3])))) PF) PF)) PF) PF))) PF) PF)))
private theorem t592_ok : checkShortTree certSigmaS1Tbl st_1964 1 T [] t592 = true := rfl
private theorem st_1964_ok : ∃ st mv, certSigmaS1Tbl.get 1964 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1964) (mv := MF 1 T (LS (SW 2247 0 1 0 0 [0,1,2,3,4,5,6])) t592) rfl (checkSigmaMove_freeze_of rfl rfl t592_ok)

private def st_1965 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T])] 1)
private def t593 : ShortTree := (SN none (PL 6 0) (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PL 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (SN (some (DF 6)) (SN (some (DF 4)) PF (SL (HS (SW 2250 0 0 0 0 [0,1,2,4,3])))) PF) PF)) PF) PF))) PF) PF)))
private theorem t593_ok : checkShortTree certSigmaS1Tbl st_1965 1 T [] t593 = true := rfl
private theorem st_1965_ok : ∃ st mv, certSigmaS1Tbl.get 1965 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1965) (mv := MF 1 T (LS (SW 2249 0 1 0 0 [0,1,2,3,4,5,6])) t593) rfl (checkSigmaMove_freeze_of rfl rfl t593_ok)

private def st_1966 : SState := (SS [(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,3,0] [[F],[T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [1,3,1] [[F],[F]] [F] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,3,2] [[F],[T]] [T] [])] 7)
private def h596 : HereWit := (DF 5)
private theorem h596_ok : checkHereWit certSigmaS1Tbl st_1966 3 [F] h596 = true := rfl
private def t597 : ShortTree := (PR 5 2)
private theorem t597_ok : checkShortTree certSigmaS1Tbl st_1966 3 F [F,F] t597 = true := rfl
private def h599_st : SState := (SS [(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,T,F,T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [1,1] [[F,T,F,F]] [F] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,F,T]] [T] [])] 7)
private def d600_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d600_tl_ok : checkDesubChildren certSigmaS1Tbl h599_st A0 0 T 7 d600_tl = true := rfl
private def d601 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d601_ok : checkDesubTree certSigmaS1Tbl h599_st (A0.setS 0 6) d601 = true := rfl
private def d600_l6 : List DesubTree := d601 :: d600_tl
private theorem d600_l6_ok : checkDesubChildren certSigmaS1Tbl h599_st A0 0 T 6 d600_l6 = true := checkDesubChildren_cons_of d601_ok d600_tl_ok
private def d602 : DesubTree := (DL 0)
private theorem d602_ok : checkDesubTree certSigmaS1Tbl h599_st (A0.setS 0 5) d602 = true := rfl
private def d600_l5 : List DesubTree := d602 :: d600_l6
private theorem d600_l5_ok : checkDesubChildren certSigmaS1Tbl h599_st A0 0 T 5 d600_l5 = true := checkDesubChildren_cons_of d602_ok d600_l6_ok
private def d603 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d603_ok : checkDesubTree certSigmaS1Tbl h599_st (A0.setS 0 4) d603 = true := rfl
private def d600_l4 : List DesubTree := d603 :: d600_l5
private theorem d600_l4_ok : checkDesubChildren certSigmaS1Tbl h599_st A0 0 T 4 d600_l4 = true := checkDesubChildren_cons_of d603_ok d600_l5_ok
private def d604 : DesubTree := (DL 0)
private theorem d604_ok : checkDesubTree certSigmaS1Tbl h599_st (A0.setS 0 3) d604 = true := rfl
private def d600_l3 : List DesubTree := d604 :: d600_l4
private theorem d600_l3_ok : checkDesubChildren certSigmaS1Tbl h599_st A0 0 T 3 d600_l3 = true := checkDesubChildren_cons_of d604_ok d600_l4_ok
private def d605 : DesubTree := (DL 0)
private theorem d605_ok : checkDesubTree certSigmaS1Tbl h599_st (A0.setS 0 2) d605 = true := rfl
private def d600_l2 : List DesubTree := d605 :: d600_l3
private theorem d600_l2_ok : checkDesubChildren certSigmaS1Tbl h599_st A0 0 T 2 d600_l2 = true := checkDesubChildren_cons_of d605_ok d600_l3_ok
private def d606 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d606_ok : checkDesubTree certSigmaS1Tbl h599_st (A0.setS 0 1) d606 = true := rfl
private def d600_l1 : List DesubTree := d606 :: d600_l2
private theorem d600_l1_ok : checkDesubChildren certSigmaS1Tbl h599_st A0 0 T 1 d600_l1 = true := checkDesubChildren_cons_of d606_ok d600_l2_ok
private def d607_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d607_tl_ok : checkDesubChildren certSigmaS1Tbl h599_st (A0.setS 0 0) 1 F 4 d607_tl = true := rfl
private def d608 : DesubTree := (DG 0 1)
private theorem d608_ok : checkDesubTree certSigmaS1Tbl h599_st ((A0.setS 0 0).setP 1 3) d608 = true := rfl
private def d607_l3 : List DesubTree := d608 :: d607_tl
private theorem d607_l3_ok : checkDesubChildren certSigmaS1Tbl h599_st (A0.setS 0 0) 1 F 3 d607_l3 = true := checkDesubChildren_cons_of d608_ok d607_tl_ok
private def d609 : DesubTree := (DG 0 1)
private theorem d609_ok : checkDesubTree certSigmaS1Tbl h599_st ((A0.setS 0 0).setP 1 2) d609 = true := rfl
private def d607_l2 : List DesubTree := d609 :: d607_l3
private theorem d607_l2_ok : checkDesubChildren certSigmaS1Tbl h599_st (A0.setS 0 0) 1 F 2 d607_l2 = true := checkDesubChildren_cons_of d609_ok d607_l3_ok
private def d610 : DesubTree := (DG 0 1)
private theorem d610_ok : checkDesubTree certSigmaS1Tbl h599_st ((A0.setS 0 0).setP 1 1) d610 = true := rfl
private def d607_l1 : List DesubTree := d610 :: d607_l2
private theorem d607_l1_ok : checkDesubChildren certSigmaS1Tbl h599_st (A0.setS 0 0) 1 F 1 d607_l1 = true := checkDesubChildren_cons_of d610_ok d607_l2_ok
private def d611 : DesubTree := (DG 0 1)
private theorem d611_ok : checkDesubTree certSigmaS1Tbl h599_st ((A0.setS 0 0).setP 1 0) d611 = true := rfl
private def d607_l0 : List DesubTree := d611 :: d607_l1
private theorem d607_l0_ok : checkDesubChildren certSigmaS1Tbl h599_st (A0.setS 0 0) 1 F 0 d607_l0 = true := checkDesubChildren_cons_of d611_ok d607_l1_ok
private def d607 : DesubTree := BP 1 d607_l0
private theorem d607_ok : checkDesubTree certSigmaS1Tbl h599_st (A0.setS 0 0) d607 = true := checkDesubTree_branchP_of rfl d607_l0_ok
private def d600_l0 : List DesubTree := d607 :: d600_l1
private theorem d600_l0_ok : checkDesubChildren certSigmaS1Tbl h599_st A0 0 T 0 d600_l0 = true := checkDesubChildren_cons_of d607_ok d600_l1_ok
private def d600 : DesubTree := BS 0 d600_l0
private theorem d600_ok : checkDesubTree certSigmaS1Tbl h599_st A0 d600 = true := checkDesubTree_branchS_of rfl d600_l0_ok
private def h599 : HereWit := HD d600
private theorem h599_ok : checkHereWit certSigmaS1Tbl st_1966 3 [T,F] h599 = true := checkHereWit_deadDesub_of (st' := h599_st) rfl d600_ok
private def h613_st : SState := (SS [(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,F,T,F,T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [1,1] [[F,F,T,F,F]] [F] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,F,T,F,T]] [T] [])] 7)
private def d614_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d614_tl_ok : checkDesubChildren certSigmaS1Tbl h613_st A0 0 T 7 d614_tl = true := rfl
private def d615 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d615_ok : checkDesubTree certSigmaS1Tbl h613_st (A0.setS 0 6) d615 = true := rfl
private def d614_l6 : List DesubTree := d615 :: d614_tl
private theorem d614_l6_ok : checkDesubChildren certSigmaS1Tbl h613_st A0 0 T 6 d614_l6 = true := checkDesubChildren_cons_of d615_ok d614_tl_ok
private def d616 : DesubTree := (DL 0)
private theorem d616_ok : checkDesubTree certSigmaS1Tbl h613_st (A0.setS 0 5) d616 = true := rfl
private def d614_l5 : List DesubTree := d616 :: d614_l6
private theorem d614_l5_ok : checkDesubChildren certSigmaS1Tbl h613_st A0 0 T 5 d614_l5 = true := checkDesubChildren_cons_of d616_ok d614_l6_ok
private def d617 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d617_ok : checkDesubTree certSigmaS1Tbl h613_st (A0.setS 0 4) d617 = true := rfl
private def d614_l4 : List DesubTree := d617 :: d614_l5
private theorem d614_l4_ok : checkDesubChildren certSigmaS1Tbl h613_st A0 0 T 4 d614_l4 = true := checkDesubChildren_cons_of d617_ok d614_l5_ok
private def d618 : DesubTree := (DL 0)
private theorem d618_ok : checkDesubTree certSigmaS1Tbl h613_st (A0.setS 0 3) d618 = true := rfl
private def d614_l3 : List DesubTree := d618 :: d614_l4
private theorem d614_l3_ok : checkDesubChildren certSigmaS1Tbl h613_st A0 0 T 3 d614_l3 = true := checkDesubChildren_cons_of d618_ok d614_l4_ok
private def d619 : DesubTree := (DL 0)
private theorem d619_ok : checkDesubTree certSigmaS1Tbl h613_st (A0.setS 0 2) d619 = true := rfl
private def d614_l2 : List DesubTree := d619 :: d614_l3
private theorem d614_l2_ok : checkDesubChildren certSigmaS1Tbl h613_st A0 0 T 2 d614_l2 = true := checkDesubChildren_cons_of d619_ok d614_l3_ok
private def d620 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d620_ok : checkDesubTree certSigmaS1Tbl h613_st (A0.setS 0 1) d620 = true := rfl
private def d614_l1 : List DesubTree := d620 :: d614_l2
private theorem d614_l1_ok : checkDesubChildren certSigmaS1Tbl h613_st A0 0 T 1 d614_l1 = true := checkDesubChildren_cons_of d620_ok d614_l2_ok
private def d621_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d621_tl_ok : checkDesubChildren certSigmaS1Tbl h613_st (A0.setS 0 0) 1 F 4 d621_tl = true := rfl
private def d622 : DesubTree := (DG 0 1)
private theorem d622_ok : checkDesubTree certSigmaS1Tbl h613_st ((A0.setS 0 0).setP 1 3) d622 = true := rfl
private def d621_l3 : List DesubTree := d622 :: d621_tl
private theorem d621_l3_ok : checkDesubChildren certSigmaS1Tbl h613_st (A0.setS 0 0) 1 F 3 d621_l3 = true := checkDesubChildren_cons_of d622_ok d621_tl_ok
private def d623 : DesubTree := (DG 0 1)
private theorem d623_ok : checkDesubTree certSigmaS1Tbl h613_st ((A0.setS 0 0).setP 1 2) d623 = true := rfl
private def d621_l2 : List DesubTree := d623 :: d621_l3
private theorem d621_l2_ok : checkDesubChildren certSigmaS1Tbl h613_st (A0.setS 0 0) 1 F 2 d621_l2 = true := checkDesubChildren_cons_of d623_ok d621_l3_ok
private def d624 : DesubTree := (DG 0 1)
private theorem d624_ok : checkDesubTree certSigmaS1Tbl h613_st ((A0.setS 0 0).setP 1 1) d624 = true := rfl
private def d621_l1 : List DesubTree := d624 :: d621_l2
private theorem d621_l1_ok : checkDesubChildren certSigmaS1Tbl h613_st (A0.setS 0 0) 1 F 1 d621_l1 = true := checkDesubChildren_cons_of d624_ok d621_l2_ok
private def d625 : DesubTree := (DG 0 1)
private theorem d625_ok : checkDesubTree certSigmaS1Tbl h613_st ((A0.setS 0 0).setP 1 0) d625 = true := rfl
private def d621_l0 : List DesubTree := d625 :: d621_l1
private theorem d621_l0_ok : checkDesubChildren certSigmaS1Tbl h613_st (A0.setS 0 0) 1 F 0 d621_l0 = true := checkDesubChildren_cons_of d625_ok d621_l1_ok
private def d621 : DesubTree := BP 1 d621_l0
private theorem d621_ok : checkDesubTree certSigmaS1Tbl h613_st (A0.setS 0 0) d621 = true := checkDesubTree_branchP_of rfl d621_l0_ok
private def d614_l0 : List DesubTree := d621 :: d614_l1
private theorem d614_l0_ok : checkDesubChildren certSigmaS1Tbl h613_st A0 0 T 0 d614_l0 = true := checkDesubChildren_cons_of d621_ok d614_l1_ok
private def d614 : DesubTree := BS 0 d614_l0
private theorem d614_ok : checkDesubTree certSigmaS1Tbl h613_st A0 d614 = true := checkDesubTree_branchS_of rfl d614_l0_ok
private def h613 : HereWit := HD d614
private theorem h613_ok : checkHereWit certSigmaS1Tbl st_1966 3 [F,T,F] h613 = true := checkHereWit_deadDesub_of (st' := h613_st) rfl d614_ok
private def h627 : HereWit := (DF 2)
private theorem h627_ok : checkHereWit certSigmaS1Tbl st_1966 3 [F,F,T,F] h627 = true := rfl
private def t628 : ShortTree := PF
private theorem t628_ok : checkShortTree certSigmaS1Tbl st_1966 3 F [F,F,F,T,F] t628 = true := rfl
private def h630 : HereWit := (DF 5)
private theorem h630_ok : checkHereWit certSigmaS1Tbl st_1966 3 [T,F,F,T,F] h630 = true := rfl
private def t631 : ShortTree := (PR 5 2)
private theorem t631_ok : checkShortTree certSigmaS1Tbl st_1966 3 F [F,T,F,F,T,F] t631 = true := rfl
private def h633_st : SState := (SS [(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,T,T,F,F,T,F,T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F]] [F] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,F,T]] [T] [])] 7)
private def d634_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d634_tl_ok : checkDesubChildren certSigmaS1Tbl h633_st A0 0 T 7 d634_tl = true := rfl
private def d635 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d635_ok : checkDesubTree certSigmaS1Tbl h633_st (A0.setS 0 6) d635 = true := rfl
private def d634_l6 : List DesubTree := d635 :: d634_tl
private theorem d634_l6_ok : checkDesubChildren certSigmaS1Tbl h633_st A0 0 T 6 d634_l6 = true := checkDesubChildren_cons_of d635_ok d634_tl_ok
private def d636 : DesubTree := (DL 0)
private theorem d636_ok : checkDesubTree certSigmaS1Tbl h633_st (A0.setS 0 5) d636 = true := rfl
private def d634_l5 : List DesubTree := d636 :: d634_l6
private theorem d634_l5_ok : checkDesubChildren certSigmaS1Tbl h633_st A0 0 T 5 d634_l5 = true := checkDesubChildren_cons_of d636_ok d634_l6_ok
private def d637 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d637_ok : checkDesubTree certSigmaS1Tbl h633_st (A0.setS 0 4) d637 = true := rfl
private def d634_l4 : List DesubTree := d637 :: d634_l5
private theorem d634_l4_ok : checkDesubChildren certSigmaS1Tbl h633_st A0 0 T 4 d634_l4 = true := checkDesubChildren_cons_of d637_ok d634_l5_ok
private def d638 : DesubTree := (DL 0)
private theorem d638_ok : checkDesubTree certSigmaS1Tbl h633_st (A0.setS 0 3) d638 = true := rfl
private def d634_l3 : List DesubTree := d638 :: d634_l4
private theorem d634_l3_ok : checkDesubChildren certSigmaS1Tbl h633_st A0 0 T 3 d634_l3 = true := checkDesubChildren_cons_of d638_ok d634_l4_ok
private def d639 : DesubTree := (DL 0)
private theorem d639_ok : checkDesubTree certSigmaS1Tbl h633_st (A0.setS 0 2) d639 = true := rfl
private def d634_l2 : List DesubTree := d639 :: d634_l3
private theorem d634_l2_ok : checkDesubChildren certSigmaS1Tbl h633_st A0 0 T 2 d634_l2 = true := checkDesubChildren_cons_of d639_ok d634_l3_ok
private def d640 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d640_ok : checkDesubTree certSigmaS1Tbl h633_st (A0.setS 0 1) d640 = true := rfl
private def d634_l1 : List DesubTree := d640 :: d634_l2
private theorem d634_l1_ok : checkDesubChildren certSigmaS1Tbl h633_st A0 0 T 1 d634_l1 = true := checkDesubChildren_cons_of d640_ok d634_l2_ok
private def d641_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d641_tl_ok : checkDesubChildren certSigmaS1Tbl h633_st (A0.setS 0 0) 1 F 4 d641_tl = true := rfl
private def d642 : DesubTree := (DG 0 1)
private theorem d642_ok : checkDesubTree certSigmaS1Tbl h633_st ((A0.setS 0 0).setP 1 3) d642 = true := rfl
private def d641_l3 : List DesubTree := d642 :: d641_tl
private theorem d641_l3_ok : checkDesubChildren certSigmaS1Tbl h633_st (A0.setS 0 0) 1 F 3 d641_l3 = true := checkDesubChildren_cons_of d642_ok d641_tl_ok
private def d643 : DesubTree := (DG 0 1)
private theorem d643_ok : checkDesubTree certSigmaS1Tbl h633_st ((A0.setS 0 0).setP 1 2) d643 = true := rfl
private def d641_l2 : List DesubTree := d643 :: d641_l3
private theorem d641_l2_ok : checkDesubChildren certSigmaS1Tbl h633_st (A0.setS 0 0) 1 F 2 d641_l2 = true := checkDesubChildren_cons_of d643_ok d641_l3_ok
private def d644 : DesubTree := (DG 0 1)
private theorem d644_ok : checkDesubTree certSigmaS1Tbl h633_st ((A0.setS 0 0).setP 1 1) d644 = true := rfl
private def d641_l1 : List DesubTree := d644 :: d641_l2
private theorem d641_l1_ok : checkDesubChildren certSigmaS1Tbl h633_st (A0.setS 0 0) 1 F 1 d641_l1 = true := checkDesubChildren_cons_of d644_ok d641_l2_ok
private def d645 : DesubTree := (DG 0 1)
private theorem d645_ok : checkDesubTree certSigmaS1Tbl h633_st ((A0.setS 0 0).setP 1 0) d645 = true := rfl
private def d641_l0 : List DesubTree := d645 :: d641_l1
private theorem d641_l0_ok : checkDesubChildren certSigmaS1Tbl h633_st (A0.setS 0 0) 1 F 0 d641_l0 = true := checkDesubChildren_cons_of d645_ok d641_l1_ok
private def d641 : DesubTree := BP 1 d641_l0
private theorem d641_ok : checkDesubTree certSigmaS1Tbl h633_st (A0.setS 0 0) d641 = true := checkDesubTree_branchP_of rfl d641_l0_ok
private def d634_l0 : List DesubTree := d641 :: d634_l1
private theorem d634_l0_ok : checkDesubChildren certSigmaS1Tbl h633_st A0 0 T 0 d634_l0 = true := checkDesubChildren_cons_of d641_ok d634_l1_ok
private def d634 : DesubTree := BS 0 d634_l0
private theorem d634_ok : checkDesubTree certSigmaS1Tbl h633_st A0 d634 = true := checkDesubTree_branchS_of rfl d634_l0_ok
private def h633 : HereWit := HD d634
private theorem h633_ok : checkHereWit certSigmaS1Tbl st_1966 3 [T,T,F,F,T,F] h633 = true := checkHereWit_deadDesub_of (st' := h633_st) rfl d634_ok
private def t646 : ShortTree := (SN (some (DF 2)) (PR 2 2) (PR 5 2))
private theorem t646_ok : checkShortTree certSigmaS1Tbl st_1966 3 F [F,T,T,F,F,T,F] t646 = true := rfl
private def t647 : ShortTree := PF
private theorem t647_ok : checkShortTree certSigmaS1Tbl st_1966 3 F [T,T,T,F,F,T,F] t647 = true := rfl
private def t632 : ShortTree := SN (some h633) t646 t647
private theorem t632_ok : checkShortTree certSigmaS1Tbl st_1966 3 F [T,T,F,F,T,F] t632 = true := checkShortTree_node_of h633_ok t646_ok t647_ok
private def t629 : ShortTree := SN (some h630) t631 t632
private theorem t629_ok : checkShortTree certSigmaS1Tbl st_1966 3 F [T,F,F,T,F] t629 = true := checkShortTree_node_of h630_ok t631_ok t632_ok
private def t626 : ShortTree := SN (some h627) t628 t629
private theorem t626_ok : checkShortTree certSigmaS1Tbl st_1966 3 F [F,F,T,F] t626 = true := checkShortTree_node_of h627_ok t628_ok t629_ok
private def t648 : ShortTree := PF
private theorem t648_ok : checkShortTree certSigmaS1Tbl st_1966 3 F [T,F,T,F] t648 = true := rfl
private def t612 : ShortTree := SN (some h613) t626 t648
private theorem t612_ok : checkShortTree certSigmaS1Tbl st_1966 3 F [F,T,F] t612 = true := checkShortTree_node_of h613_ok t626_ok t648_ok
private def t649 : ShortTree := (PR 2 2)
private theorem t649_ok : checkShortTree certSigmaS1Tbl st_1966 3 F [T,T,F] t649 = true := rfl
private def t598 : ShortTree := SN (some h599) t612 t649
private theorem t598_ok : checkShortTree certSigmaS1Tbl st_1966 3 F [T,F] t598 = true := checkShortTree_node_of h599_ok t612_ok t649_ok
private def t595 : ShortTree := SN (some h596) t597 t598
private theorem t595_ok : checkShortTree certSigmaS1Tbl st_1966 3 F [F] t595 = true := checkShortTree_node_of h596_ok t597_ok t598_ok
private def h651 : HereWit := (HS (SW 2666 1 0 2 0 [5,3,4,0,2,1,7,6,8]))
private theorem h651_ok : checkHereWit certSigmaS1Tbl st_1966 3 [T] h651 = true := rfl
private def h653_st : SState := (SS [(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,F,T,T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [1,1] [[F,F,T,F]] [F] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,F,T,T]] [T] [])] 7)
private def d654_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d654_tl_ok : checkDesubChildren certSigmaS1Tbl h653_st A0 0 T 7 d654_tl = true := rfl
private def d655 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d655_ok : checkDesubTree certSigmaS1Tbl h653_st (A0.setS 0 6) d655 = true := rfl
private def d654_l6 : List DesubTree := d655 :: d654_tl
private theorem d654_l6_ok : checkDesubChildren certSigmaS1Tbl h653_st A0 0 T 6 d654_l6 = true := checkDesubChildren_cons_of d655_ok d654_tl_ok
private def d656 : DesubTree := (DL 0)
private theorem d656_ok : checkDesubTree certSigmaS1Tbl h653_st (A0.setS 0 5) d656 = true := rfl
private def d654_l5 : List DesubTree := d656 :: d654_l6
private theorem d654_l5_ok : checkDesubChildren certSigmaS1Tbl h653_st A0 0 T 5 d654_l5 = true := checkDesubChildren_cons_of d656_ok d654_l6_ok
private def d657 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d657_ok : checkDesubTree certSigmaS1Tbl h653_st (A0.setS 0 4) d657 = true := rfl
private def d654_l4 : List DesubTree := d657 :: d654_l5
private theorem d654_l4_ok : checkDesubChildren certSigmaS1Tbl h653_st A0 0 T 4 d654_l4 = true := checkDesubChildren_cons_of d657_ok d654_l5_ok
private def d658 : DesubTree := (DL 0)
private theorem d658_ok : checkDesubTree certSigmaS1Tbl h653_st (A0.setS 0 3) d658 = true := rfl
private def d654_l3 : List DesubTree := d658 :: d654_l4
private theorem d654_l3_ok : checkDesubChildren certSigmaS1Tbl h653_st A0 0 T 3 d654_l3 = true := checkDesubChildren_cons_of d658_ok d654_l4_ok
private def d659 : DesubTree := (DL 0)
private theorem d659_ok : checkDesubTree certSigmaS1Tbl h653_st (A0.setS 0 2) d659 = true := rfl
private def d654_l2 : List DesubTree := d659 :: d654_l3
private theorem d654_l2_ok : checkDesubChildren certSigmaS1Tbl h653_st A0 0 T 2 d654_l2 = true := checkDesubChildren_cons_of d659_ok d654_l3_ok
private def d660 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d660_ok : checkDesubTree certSigmaS1Tbl h653_st (A0.setS 0 1) d660 = true := rfl
private def d654_l1 : List DesubTree := d660 :: d654_l2
private theorem d654_l1_ok : checkDesubChildren certSigmaS1Tbl h653_st A0 0 T 1 d654_l1 = true := checkDesubChildren_cons_of d660_ok d654_l2_ok
private def d661_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d661_tl_ok : checkDesubChildren certSigmaS1Tbl h653_st (A0.setS 0 0) 1 F 4 d661_tl = true := rfl
private def d662 : DesubTree := (DG 0 1)
private theorem d662_ok : checkDesubTree certSigmaS1Tbl h653_st ((A0.setS 0 0).setP 1 3) d662 = true := rfl
private def d661_l3 : List DesubTree := d662 :: d661_tl
private theorem d661_l3_ok : checkDesubChildren certSigmaS1Tbl h653_st (A0.setS 0 0) 1 F 3 d661_l3 = true := checkDesubChildren_cons_of d662_ok d661_tl_ok
private def d663 : DesubTree := (DG 0 1)
private theorem d663_ok : checkDesubTree certSigmaS1Tbl h653_st ((A0.setS 0 0).setP 1 2) d663 = true := rfl
private def d661_l2 : List DesubTree := d663 :: d661_l3
private theorem d661_l2_ok : checkDesubChildren certSigmaS1Tbl h653_st (A0.setS 0 0) 1 F 2 d661_l2 = true := checkDesubChildren_cons_of d663_ok d661_l3_ok
private def d664 : DesubTree := (DG 0 1)
private theorem d664_ok : checkDesubTree certSigmaS1Tbl h653_st ((A0.setS 0 0).setP 1 1) d664 = true := rfl
private def d661_l1 : List DesubTree := d664 :: d661_l2
private theorem d661_l1_ok : checkDesubChildren certSigmaS1Tbl h653_st (A0.setS 0 0) 1 F 1 d661_l1 = true := checkDesubChildren_cons_of d664_ok d661_l2_ok
private def d665 : DesubTree := (DG 0 1)
private theorem d665_ok : checkDesubTree certSigmaS1Tbl h653_st ((A0.setS 0 0).setP 1 0) d665 = true := rfl
private def d661_l0 : List DesubTree := d665 :: d661_l1
private theorem d661_l0_ok : checkDesubChildren certSigmaS1Tbl h653_st (A0.setS 0 0) 1 F 0 d661_l0 = true := checkDesubChildren_cons_of d665_ok d661_l1_ok
private def d661 : DesubTree := BP 1 d661_l0
private theorem d661_ok : checkDesubTree certSigmaS1Tbl h653_st (A0.setS 0 0) d661 = true := checkDesubTree_branchP_of rfl d661_l0_ok
private def d654_l0 : List DesubTree := d661 :: d654_l1
private theorem d654_l0_ok : checkDesubChildren certSigmaS1Tbl h653_st A0 0 T 0 d654_l0 = true := checkDesubChildren_cons_of d661_ok d654_l1_ok
private def d654 : DesubTree := BS 0 d654_l0
private theorem d654_ok : checkDesubTree certSigmaS1Tbl h653_st A0 d654 = true := checkDesubTree_branchS_of rfl d654_l0_ok
private def h653 : HereWit := HD d654
private theorem h653_ok : checkHereWit certSigmaS1Tbl st_1966 3 [F,T] h653 = true := checkHereWit_deadDesub_of (st' := h653_st) rfl d654_ok
private def h667 : HereWit := (DF 2)
private theorem h667_ok : checkHereWit certSigmaS1Tbl st_1966 3 [F,F,T] h667 = true := rfl
private def t668 : ShortTree := PF
private theorem t668_ok : checkShortTree certSigmaS1Tbl st_1966 3 F [F,F,F,T] t668 = true := rfl
private def h670_st : SState := (SS [(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,T,F,F,T,T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [1,1] [[F,T,F,F,T,F]] [F] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,F,F,T,T]] [T] [])] 7)
private def d671_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d671_tl_ok : checkDesubChildren certSigmaS1Tbl h670_st A0 0 T 7 d671_tl = true := rfl
private def d672 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d672_ok : checkDesubTree certSigmaS1Tbl h670_st (A0.setS 0 6) d672 = true := rfl
private def d671_l6 : List DesubTree := d672 :: d671_tl
private theorem d671_l6_ok : checkDesubChildren certSigmaS1Tbl h670_st A0 0 T 6 d671_l6 = true := checkDesubChildren_cons_of d672_ok d671_tl_ok
private def d673 : DesubTree := (DL 0)
private theorem d673_ok : checkDesubTree certSigmaS1Tbl h670_st (A0.setS 0 5) d673 = true := rfl
private def d671_l5 : List DesubTree := d673 :: d671_l6
private theorem d671_l5_ok : checkDesubChildren certSigmaS1Tbl h670_st A0 0 T 5 d671_l5 = true := checkDesubChildren_cons_of d673_ok d671_l6_ok
private def d674 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d674_ok : checkDesubTree certSigmaS1Tbl h670_st (A0.setS 0 4) d674 = true := rfl
private def d671_l4 : List DesubTree := d674 :: d671_l5
private theorem d671_l4_ok : checkDesubChildren certSigmaS1Tbl h670_st A0 0 T 4 d671_l4 = true := checkDesubChildren_cons_of d674_ok d671_l5_ok
private def d675 : DesubTree := (DL 0)
private theorem d675_ok : checkDesubTree certSigmaS1Tbl h670_st (A0.setS 0 3) d675 = true := rfl
private def d671_l3 : List DesubTree := d675 :: d671_l4
private theorem d671_l3_ok : checkDesubChildren certSigmaS1Tbl h670_st A0 0 T 3 d671_l3 = true := checkDesubChildren_cons_of d675_ok d671_l4_ok
private def d676 : DesubTree := (DL 0)
private theorem d676_ok : checkDesubTree certSigmaS1Tbl h670_st (A0.setS 0 2) d676 = true := rfl
private def d671_l2 : List DesubTree := d676 :: d671_l3
private theorem d671_l2_ok : checkDesubChildren certSigmaS1Tbl h670_st A0 0 T 2 d671_l2 = true := checkDesubChildren_cons_of d676_ok d671_l3_ok
private def d677 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d677_ok : checkDesubTree certSigmaS1Tbl h670_st (A0.setS 0 1) d677 = true := rfl
private def d671_l1 : List DesubTree := d677 :: d671_l2
private theorem d671_l1_ok : checkDesubChildren certSigmaS1Tbl h670_st A0 0 T 1 d671_l1 = true := checkDesubChildren_cons_of d677_ok d671_l2_ok
private def d678_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d678_tl_ok : checkDesubChildren certSigmaS1Tbl h670_st (A0.setS 0 0) 1 F 4 d678_tl = true := rfl
private def d679 : DesubTree := (DG 0 1)
private theorem d679_ok : checkDesubTree certSigmaS1Tbl h670_st ((A0.setS 0 0).setP 1 3) d679 = true := rfl
private def d678_l3 : List DesubTree := d679 :: d678_tl
private theorem d678_l3_ok : checkDesubChildren certSigmaS1Tbl h670_st (A0.setS 0 0) 1 F 3 d678_l3 = true := checkDesubChildren_cons_of d679_ok d678_tl_ok
private def d680 : DesubTree := (DG 0 1)
private theorem d680_ok : checkDesubTree certSigmaS1Tbl h670_st ((A0.setS 0 0).setP 1 2) d680 = true := rfl
private def d678_l2 : List DesubTree := d680 :: d678_l3
private theorem d678_l2_ok : checkDesubChildren certSigmaS1Tbl h670_st (A0.setS 0 0) 1 F 2 d678_l2 = true := checkDesubChildren_cons_of d680_ok d678_l3_ok
private def d681 : DesubTree := (DG 0 1)
private theorem d681_ok : checkDesubTree certSigmaS1Tbl h670_st ((A0.setS 0 0).setP 1 1) d681 = true := rfl
private def d678_l1 : List DesubTree := d681 :: d678_l2
private theorem d678_l1_ok : checkDesubChildren certSigmaS1Tbl h670_st (A0.setS 0 0) 1 F 1 d678_l1 = true := checkDesubChildren_cons_of d681_ok d678_l2_ok
private def d682 : DesubTree := (DG 0 1)
private theorem d682_ok : checkDesubTree certSigmaS1Tbl h670_st ((A0.setS 0 0).setP 1 0) d682 = true := rfl
private def d678_l0 : List DesubTree := d682 :: d678_l1
private theorem d678_l0_ok : checkDesubChildren certSigmaS1Tbl h670_st (A0.setS 0 0) 1 F 0 d678_l0 = true := checkDesubChildren_cons_of d682_ok d678_l1_ok
private def d678 : DesubTree := BP 1 d678_l0
private theorem d678_ok : checkDesubTree certSigmaS1Tbl h670_st (A0.setS 0 0) d678 = true := checkDesubTree_branchP_of rfl d678_l0_ok
private def d671_l0 : List DesubTree := d678 :: d671_l1
private theorem d671_l0_ok : checkDesubChildren certSigmaS1Tbl h670_st A0 0 T 0 d671_l0 = true := checkDesubChildren_cons_of d678_ok d671_l1_ok
private def d671 : DesubTree := BS 0 d671_l0
private theorem d671_ok : checkDesubTree certSigmaS1Tbl h670_st A0 d671 = true := checkDesubTree_branchS_of rfl d671_l0_ok
private def h670 : HereWit := HD d671
private theorem h670_ok : checkHereWit certSigmaS1Tbl st_1966 3 [T,F,F,T] h670 = true := checkHereWit_deadDesub_of (st' := h670_st) rfl d671_ok
private def h684_st : SState := (SS [(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,F,T,F,F,T,T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [1,1] [[F,F,T,F,F,T,F]] [F] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,F,T,F,F,T,T]] [T] [])] 7)
private def d685_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d685_tl_ok : checkDesubChildren certSigmaS1Tbl h684_st A0 0 T 7 d685_tl = true := rfl
private def d686 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d686_ok : checkDesubTree certSigmaS1Tbl h684_st (A0.setS 0 6) d686 = true := rfl
private def d685_l6 : List DesubTree := d686 :: d685_tl
private theorem d685_l6_ok : checkDesubChildren certSigmaS1Tbl h684_st A0 0 T 6 d685_l6 = true := checkDesubChildren_cons_of d686_ok d685_tl_ok
private def d687 : DesubTree := (DL 0)
private theorem d687_ok : checkDesubTree certSigmaS1Tbl h684_st (A0.setS 0 5) d687 = true := rfl
private def d685_l5 : List DesubTree := d687 :: d685_l6
private theorem d685_l5_ok : checkDesubChildren certSigmaS1Tbl h684_st A0 0 T 5 d685_l5 = true := checkDesubChildren_cons_of d687_ok d685_l6_ok
private def d688 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d688_ok : checkDesubTree certSigmaS1Tbl h684_st (A0.setS 0 4) d688 = true := rfl
private def d685_l4 : List DesubTree := d688 :: d685_l5
private theorem d685_l4_ok : checkDesubChildren certSigmaS1Tbl h684_st A0 0 T 4 d685_l4 = true := checkDesubChildren_cons_of d688_ok d685_l5_ok
private def d689 : DesubTree := (DL 0)
private theorem d689_ok : checkDesubTree certSigmaS1Tbl h684_st (A0.setS 0 3) d689 = true := rfl
private def d685_l3 : List DesubTree := d689 :: d685_l4
private theorem d685_l3_ok : checkDesubChildren certSigmaS1Tbl h684_st A0 0 T 3 d685_l3 = true := checkDesubChildren_cons_of d689_ok d685_l4_ok
private def d690 : DesubTree := (DL 0)
private theorem d690_ok : checkDesubTree certSigmaS1Tbl h684_st (A0.setS 0 2) d690 = true := rfl
private def d685_l2 : List DesubTree := d690 :: d685_l3
private theorem d685_l2_ok : checkDesubChildren certSigmaS1Tbl h684_st A0 0 T 2 d685_l2 = true := checkDesubChildren_cons_of d690_ok d685_l3_ok
private def d691 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d691_ok : checkDesubTree certSigmaS1Tbl h684_st (A0.setS 0 1) d691 = true := rfl
private def d685_l1 : List DesubTree := d691 :: d685_l2
private theorem d685_l1_ok : checkDesubChildren certSigmaS1Tbl h684_st A0 0 T 1 d685_l1 = true := checkDesubChildren_cons_of d691_ok d685_l2_ok
private def d692_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d692_tl_ok : checkDesubChildren certSigmaS1Tbl h684_st (A0.setS 0 0) 1 F 4 d692_tl = true := rfl
private def d693 : DesubTree := (DG 0 1)
private theorem d693_ok : checkDesubTree certSigmaS1Tbl h684_st ((A0.setS 0 0).setP 1 3) d693 = true := rfl
private def d692_l3 : List DesubTree := d693 :: d692_tl
private theorem d692_l3_ok : checkDesubChildren certSigmaS1Tbl h684_st (A0.setS 0 0) 1 F 3 d692_l3 = true := checkDesubChildren_cons_of d693_ok d692_tl_ok
private def d694 : DesubTree := (DG 0 1)
private theorem d694_ok : checkDesubTree certSigmaS1Tbl h684_st ((A0.setS 0 0).setP 1 2) d694 = true := rfl
private def d692_l2 : List DesubTree := d694 :: d692_l3
private theorem d692_l2_ok : checkDesubChildren certSigmaS1Tbl h684_st (A0.setS 0 0) 1 F 2 d692_l2 = true := checkDesubChildren_cons_of d694_ok d692_l3_ok
private def d695 : DesubTree := (DG 0 1)
private theorem d695_ok : checkDesubTree certSigmaS1Tbl h684_st ((A0.setS 0 0).setP 1 1) d695 = true := rfl
private def d692_l1 : List DesubTree := d695 :: d692_l2
private theorem d692_l1_ok : checkDesubChildren certSigmaS1Tbl h684_st (A0.setS 0 0) 1 F 1 d692_l1 = true := checkDesubChildren_cons_of d695_ok d692_l2_ok
private def d696 : DesubTree := (DG 0 1)
private theorem d696_ok : checkDesubTree certSigmaS1Tbl h684_st ((A0.setS 0 0).setP 1 0) d696 = true := rfl
private def d692_l0 : List DesubTree := d696 :: d692_l1
private theorem d692_l0_ok : checkDesubChildren certSigmaS1Tbl h684_st (A0.setS 0 0) 1 F 0 d692_l0 = true := checkDesubChildren_cons_of d696_ok d692_l1_ok
private def d692 : DesubTree := BP 1 d692_l0
private theorem d692_ok : checkDesubTree certSigmaS1Tbl h684_st (A0.setS 0 0) d692 = true := checkDesubTree_branchP_of rfl d692_l0_ok
private def d685_l0 : List DesubTree := d692 :: d685_l1
private theorem d685_l0_ok : checkDesubChildren certSigmaS1Tbl h684_st A0 0 T 0 d685_l0 = true := checkDesubChildren_cons_of d692_ok d685_l1_ok
private def d685 : DesubTree := BS 0 d685_l0
private theorem d685_ok : checkDesubTree certSigmaS1Tbl h684_st A0 d685 = true := checkDesubTree_branchS_of rfl d685_l0_ok
private def h684 : HereWit := HD d685
private theorem h684_ok : checkHereWit certSigmaS1Tbl st_1966 3 [F,T,F,F,T] h684 = true := checkHereWit_deadDesub_of (st' := h684_st) rfl d685_ok
private def h698 : HereWit := (DF 2)
private theorem h698_ok : checkHereWit certSigmaS1Tbl st_1966 3 [F,F,T,F,F,T] h698 = true := rfl
private def t699 : ShortTree := PF
private theorem t699_ok : checkShortTree certSigmaS1Tbl st_1966 3 F [F,F,F,T,F,F,T] t699 = true := rfl
private def h701 : HereWit := (DF 2)
private theorem h701_ok : checkHereWit certSigmaS1Tbl st_1966 3 [T,F,F,T,F,F,T] h701 = true := rfl
private def t702 : ShortTree := PF
private theorem t702_ok : checkShortTree certSigmaS1Tbl st_1966 3 F [F,T,F,F,T,F,F,T] t702 = true := rfl
private def h704_st : SState := (SS [(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,T,F,F,T,F,F,T,T]] [T] [])] 7)
private def d705_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d705_tl_ok : checkDesubChildren certSigmaS1Tbl h704_st A0 0 T 7 d705_tl = true := rfl
private def d706 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d706_ok : checkDesubTree certSigmaS1Tbl h704_st (A0.setS 0 6) d706 = true := rfl
private def d705_l6 : List DesubTree := d706 :: d705_tl
private theorem d705_l6_ok : checkDesubChildren certSigmaS1Tbl h704_st A0 0 T 6 d705_l6 = true := checkDesubChildren_cons_of d706_ok d705_tl_ok
private def d707 : DesubTree := (DL 0)
private theorem d707_ok : checkDesubTree certSigmaS1Tbl h704_st (A0.setS 0 5) d707 = true := rfl
private def d705_l5 : List DesubTree := d707 :: d705_l6
private theorem d705_l5_ok : checkDesubChildren certSigmaS1Tbl h704_st A0 0 T 5 d705_l5 = true := checkDesubChildren_cons_of d707_ok d705_l6_ok
private def d708 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d708_ok : checkDesubTree certSigmaS1Tbl h704_st (A0.setS 0 4) d708 = true := rfl
private def d705_l4 : List DesubTree := d708 :: d705_l5
private theorem d705_l4_ok : checkDesubChildren certSigmaS1Tbl h704_st A0 0 T 4 d705_l4 = true := checkDesubChildren_cons_of d708_ok d705_l5_ok
private def d709 : DesubTree := (DL 0)
private theorem d709_ok : checkDesubTree certSigmaS1Tbl h704_st (A0.setS 0 3) d709 = true := rfl
private def d705_l3 : List DesubTree := d709 :: d705_l4
private theorem d705_l3_ok : checkDesubChildren certSigmaS1Tbl h704_st A0 0 T 3 d705_l3 = true := checkDesubChildren_cons_of d709_ok d705_l4_ok
private def d710 : DesubTree := (DL 0)
private theorem d710_ok : checkDesubTree certSigmaS1Tbl h704_st (A0.setS 0 2) d710 = true := rfl
private def d705_l2 : List DesubTree := d710 :: d705_l3
private theorem d705_l2_ok : checkDesubChildren certSigmaS1Tbl h704_st A0 0 T 2 d705_l2 = true := checkDesubChildren_cons_of d710_ok d705_l3_ok
private def d711 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d711_ok : checkDesubTree certSigmaS1Tbl h704_st (A0.setS 0 1) d711 = true := rfl
private def d705_l1 : List DesubTree := d711 :: d705_l2
private theorem d705_l1_ok : checkDesubChildren certSigmaS1Tbl h704_st A0 0 T 1 d705_l1 = true := checkDesubChildren_cons_of d711_ok d705_l2_ok
private def d712_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d712_tl_ok : checkDesubChildren certSigmaS1Tbl h704_st (A0.setS 0 0) 1 F 4 d712_tl = true := rfl
private def d713 : DesubTree := (DG 0 1)
private theorem d713_ok : checkDesubTree certSigmaS1Tbl h704_st ((A0.setS 0 0).setP 1 3) d713 = true := rfl
private def d712_l3 : List DesubTree := d713 :: d712_tl
private theorem d712_l3_ok : checkDesubChildren certSigmaS1Tbl h704_st (A0.setS 0 0) 1 F 3 d712_l3 = true := checkDesubChildren_cons_of d713_ok d712_tl_ok
private def d714 : DesubTree := (DG 0 1)
private theorem d714_ok : checkDesubTree certSigmaS1Tbl h704_st ((A0.setS 0 0).setP 1 2) d714 = true := rfl
private def d712_l2 : List DesubTree := d714 :: d712_l3
private theorem d712_l2_ok : checkDesubChildren certSigmaS1Tbl h704_st (A0.setS 0 0) 1 F 2 d712_l2 = true := checkDesubChildren_cons_of d714_ok d712_l3_ok
private def d715 : DesubTree := (DG 0 1)
private theorem d715_ok : checkDesubTree certSigmaS1Tbl h704_st ((A0.setS 0 0).setP 1 1) d715 = true := rfl
private def d712_l1 : List DesubTree := d715 :: d712_l2
private theorem d712_l1_ok : checkDesubChildren certSigmaS1Tbl h704_st (A0.setS 0 0) 1 F 1 d712_l1 = true := checkDesubChildren_cons_of d715_ok d712_l2_ok
private def d716 : DesubTree := (DG 0 1)
private theorem d716_ok : checkDesubTree certSigmaS1Tbl h704_st ((A0.setS 0 0).setP 1 0) d716 = true := rfl
private def d712_l0 : List DesubTree := d716 :: d712_l1
private theorem d712_l0_ok : checkDesubChildren certSigmaS1Tbl h704_st (A0.setS 0 0) 1 F 0 d712_l0 = true := checkDesubChildren_cons_of d716_ok d712_l1_ok
private def d712 : DesubTree := BP 1 d712_l0
private theorem d712_ok : checkDesubTree certSigmaS1Tbl h704_st (A0.setS 0 0) d712 = true := checkDesubTree_branchP_of rfl d712_l0_ok
private def d705_l0 : List DesubTree := d712 :: d705_l1
private theorem d705_l0_ok : checkDesubChildren certSigmaS1Tbl h704_st A0 0 T 0 d705_l0 = true := checkDesubChildren_cons_of d712_ok d705_l1_ok
private def d705 : DesubTree := BS 0 d705_l0
private theorem d705_ok : checkDesubTree certSigmaS1Tbl h704_st A0 d705 = true := checkDesubTree_branchS_of rfl d705_l0_ok
private def h704 : HereWit := HD d705
private theorem h704_ok : checkHereWit certSigmaS1Tbl st_1966 3 [T,T,F,F,T,F,F,T] h704 = true := checkHereWit_deadDesub_of (st' := h704_st) rfl d705_ok
private def h718_st : SState := (SS [(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,F,T,T,F,F,T,F,F,T,T]] [T] [])] 7)
private def d719_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d719_tl_ok : checkDesubChildren certSigmaS1Tbl h718_st A0 0 T 7 d719_tl = true := rfl
private def d720 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d720_ok : checkDesubTree certSigmaS1Tbl h718_st (A0.setS 0 6) d720 = true := rfl
private def d719_l6 : List DesubTree := d720 :: d719_tl
private theorem d719_l6_ok : checkDesubChildren certSigmaS1Tbl h718_st A0 0 T 6 d719_l6 = true := checkDesubChildren_cons_of d720_ok d719_tl_ok
private def d721 : DesubTree := (DL 0)
private theorem d721_ok : checkDesubTree certSigmaS1Tbl h718_st (A0.setS 0 5) d721 = true := rfl
private def d719_l5 : List DesubTree := d721 :: d719_l6
private theorem d719_l5_ok : checkDesubChildren certSigmaS1Tbl h718_st A0 0 T 5 d719_l5 = true := checkDesubChildren_cons_of d721_ok d719_l6_ok
private def d722 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d722_ok : checkDesubTree certSigmaS1Tbl h718_st (A0.setS 0 4) d722 = true := rfl
private def d719_l4 : List DesubTree := d722 :: d719_l5
private theorem d719_l4_ok : checkDesubChildren certSigmaS1Tbl h718_st A0 0 T 4 d719_l4 = true := checkDesubChildren_cons_of d722_ok d719_l5_ok
private def d723 : DesubTree := (DL 0)
private theorem d723_ok : checkDesubTree certSigmaS1Tbl h718_st (A0.setS 0 3) d723 = true := rfl
private def d719_l3 : List DesubTree := d723 :: d719_l4
private theorem d719_l3_ok : checkDesubChildren certSigmaS1Tbl h718_st A0 0 T 3 d719_l3 = true := checkDesubChildren_cons_of d723_ok d719_l4_ok
private def d724 : DesubTree := (DL 0)
private theorem d724_ok : checkDesubTree certSigmaS1Tbl h718_st (A0.setS 0 2) d724 = true := rfl
private def d719_l2 : List DesubTree := d724 :: d719_l3
private theorem d719_l2_ok : checkDesubChildren certSigmaS1Tbl h718_st A0 0 T 2 d719_l2 = true := checkDesubChildren_cons_of d724_ok d719_l3_ok
private def d725 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d725_ok : checkDesubTree certSigmaS1Tbl h718_st (A0.setS 0 1) d725 = true := rfl
private def d719_l1 : List DesubTree := d725 :: d719_l2
private theorem d719_l1_ok : checkDesubChildren certSigmaS1Tbl h718_st A0 0 T 1 d719_l1 = true := checkDesubChildren_cons_of d725_ok d719_l2_ok
private def d726_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d726_tl_ok : checkDesubChildren certSigmaS1Tbl h718_st (A0.setS 0 0) 1 F 4 d726_tl = true := rfl
private def d727 : DesubTree := (DG 0 1)
private theorem d727_ok : checkDesubTree certSigmaS1Tbl h718_st ((A0.setS 0 0).setP 1 3) d727 = true := rfl
private def d726_l3 : List DesubTree := d727 :: d726_tl
private theorem d726_l3_ok : checkDesubChildren certSigmaS1Tbl h718_st (A0.setS 0 0) 1 F 3 d726_l3 = true := checkDesubChildren_cons_of d727_ok d726_tl_ok
private def d728 : DesubTree := (DG 0 1)
private theorem d728_ok : checkDesubTree certSigmaS1Tbl h718_st ((A0.setS 0 0).setP 1 2) d728 = true := rfl
private def d726_l2 : List DesubTree := d728 :: d726_l3
private theorem d726_l2_ok : checkDesubChildren certSigmaS1Tbl h718_st (A0.setS 0 0) 1 F 2 d726_l2 = true := checkDesubChildren_cons_of d728_ok d726_l3_ok
private def d729 : DesubTree := (DG 0 1)
private theorem d729_ok : checkDesubTree certSigmaS1Tbl h718_st ((A0.setS 0 0).setP 1 1) d729 = true := rfl
private def d726_l1 : List DesubTree := d729 :: d726_l2
private theorem d726_l1_ok : checkDesubChildren certSigmaS1Tbl h718_st (A0.setS 0 0) 1 F 1 d726_l1 = true := checkDesubChildren_cons_of d729_ok d726_l2_ok
private def d730 : DesubTree := (DG 0 1)
private theorem d730_ok : checkDesubTree certSigmaS1Tbl h718_st ((A0.setS 0 0).setP 1 0) d730 = true := rfl
private def d726_l0 : List DesubTree := d730 :: d726_l1
private theorem d726_l0_ok : checkDesubChildren certSigmaS1Tbl h718_st (A0.setS 0 0) 1 F 0 d726_l0 = true := checkDesubChildren_cons_of d730_ok d726_l1_ok
private def d726 : DesubTree := BP 1 d726_l0
private theorem d726_ok : checkDesubTree certSigmaS1Tbl h718_st (A0.setS 0 0) d726 = true := checkDesubTree_branchP_of rfl d726_l0_ok
private def d719_l0 : List DesubTree := d726 :: d719_l1
private theorem d719_l0_ok : checkDesubChildren certSigmaS1Tbl h718_st A0 0 T 0 d719_l0 = true := checkDesubChildren_cons_of d726_ok d719_l1_ok
private def d719 : DesubTree := BS 0 d719_l0
private theorem d719_ok : checkDesubTree certSigmaS1Tbl h718_st A0 d719 = true := checkDesubTree_branchS_of rfl d719_l0_ok
private def h718 : HereWit := HD d719
private theorem h718_ok : checkHereWit certSigmaS1Tbl st_1966 3 [F,T,T,F,F,T,F,F,T] h718 = true := checkHereWit_deadDesub_of (st' := h718_st) rfl d719_ok
private def t731 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SL (HS (SW 2252 1 0 2 0 [5,3,4,0,2,1,7,6,8])))))
private theorem t731_ok : checkShortTree certSigmaS1Tbl st_1966 3 F [F,F,T,T,F,F,T,F,F,T] t731 = true := rfl
private def t732 : ShortTree := PF
private theorem t732_ok : checkShortTree certSigmaS1Tbl st_1966 3 F [T,F,T,T,F,F,T,F,F,T] t732 = true := rfl
private def t717 : ShortTree := SN (some h718) t731 t732
private theorem t717_ok : checkShortTree certSigmaS1Tbl st_1966 3 F [F,T,T,F,F,T,F,F,T] t717 = true := checkShortTree_node_of h718_ok t731_ok t732_ok
private def t733 : ShortTree := PF
private theorem t733_ok : checkShortTree certSigmaS1Tbl st_1966 3 F [T,T,T,F,F,T,F,F,T] t733 = true := rfl
private def t703 : ShortTree := SN (some h704) t717 t733
private theorem t703_ok : checkShortTree certSigmaS1Tbl st_1966 3 F [T,T,F,F,T,F,F,T] t703 = true := checkShortTree_node_of h704_ok t717_ok t733_ok
private def t700 : ShortTree := SN (some h701) t702 t703
private theorem t700_ok : checkShortTree certSigmaS1Tbl st_1966 3 F [T,F,F,T,F,F,T] t700 = true := checkShortTree_node_of h701_ok t702_ok t703_ok
private def t697 : ShortTree := SN (some h698) t699 t700
private theorem t697_ok : checkShortTree certSigmaS1Tbl st_1966 3 F [F,F,T,F,F,T] t697 = true := checkShortTree_node_of h698_ok t699_ok t700_ok
private def t734 : ShortTree := PF
private theorem t734_ok : checkShortTree certSigmaS1Tbl st_1966 3 F [T,F,T,F,F,T] t734 = true := rfl
private def t683 : ShortTree := SN (some h684) t697 t734
private theorem t683_ok : checkShortTree certSigmaS1Tbl st_1966 3 F [F,T,F,F,T] t683 = true := checkShortTree_node_of h684_ok t697_ok t734_ok
private def h736 : HereWit := (HS (SW 2253 1 0 2 0 [5,3,4,0,2,1,7,6,8]))
private theorem h736_ok : checkHereWit certSigmaS1Tbl st_1966 3 [T,T,F,F,T] h736 = true := rfl
private def h738 : HereWit := (DF 2)
private theorem h738_ok : checkHereWit certSigmaS1Tbl st_1966 3 [F,T,T,F,F,T] h738 = true := rfl
private def t739 : ShortTree := (PR 2 2)
private theorem t739_ok : checkShortTree certSigmaS1Tbl st_1966 3 F [F,F,T,T,F,F,T] t739 = true := rfl
private def h741_st : SState := (SS [(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,F]] [F] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,F,T,T,F,F,T,T]] [T] [])] 7)
private def d742_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d742_tl_ok : checkDesubChildren certSigmaS1Tbl h741_st A0 0 T 7 d742_tl = true := rfl
private def d743 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d743_ok : checkDesubTree certSigmaS1Tbl h741_st (A0.setS 0 6) d743 = true := rfl
private def d742_l6 : List DesubTree := d743 :: d742_tl
private theorem d742_l6_ok : checkDesubChildren certSigmaS1Tbl h741_st A0 0 T 6 d742_l6 = true := checkDesubChildren_cons_of d743_ok d742_tl_ok
private def d744 : DesubTree := (DL 0)
private theorem d744_ok : checkDesubTree certSigmaS1Tbl h741_st (A0.setS 0 5) d744 = true := rfl
private def d742_l5 : List DesubTree := d744 :: d742_l6
private theorem d742_l5_ok : checkDesubChildren certSigmaS1Tbl h741_st A0 0 T 5 d742_l5 = true := checkDesubChildren_cons_of d744_ok d742_l6_ok
private def d745 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d745_ok : checkDesubTree certSigmaS1Tbl h741_st (A0.setS 0 4) d745 = true := rfl
private def d742_l4 : List DesubTree := d745 :: d742_l5
private theorem d742_l4_ok : checkDesubChildren certSigmaS1Tbl h741_st A0 0 T 4 d742_l4 = true := checkDesubChildren_cons_of d745_ok d742_l5_ok
private def d746 : DesubTree := (DL 0)
private theorem d746_ok : checkDesubTree certSigmaS1Tbl h741_st (A0.setS 0 3) d746 = true := rfl
private def d742_l3 : List DesubTree := d746 :: d742_l4
private theorem d742_l3_ok : checkDesubChildren certSigmaS1Tbl h741_st A0 0 T 3 d742_l3 = true := checkDesubChildren_cons_of d746_ok d742_l4_ok
private def d747 : DesubTree := (DL 0)
private theorem d747_ok : checkDesubTree certSigmaS1Tbl h741_st (A0.setS 0 2) d747 = true := rfl
private def d742_l2 : List DesubTree := d747 :: d742_l3
private theorem d742_l2_ok : checkDesubChildren certSigmaS1Tbl h741_st A0 0 T 2 d742_l2 = true := checkDesubChildren_cons_of d747_ok d742_l3_ok
private def d748 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d748_ok : checkDesubTree certSigmaS1Tbl h741_st (A0.setS 0 1) d748 = true := rfl
private def d742_l1 : List DesubTree := d748 :: d742_l2
private theorem d742_l1_ok : checkDesubChildren certSigmaS1Tbl h741_st A0 0 T 1 d742_l1 = true := checkDesubChildren_cons_of d748_ok d742_l2_ok
private def d749_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d749_tl_ok : checkDesubChildren certSigmaS1Tbl h741_st (A0.setS 0 0) 1 F 4 d749_tl = true := rfl
private def d750 : DesubTree := (DG 0 1)
private theorem d750_ok : checkDesubTree certSigmaS1Tbl h741_st ((A0.setS 0 0).setP 1 3) d750 = true := rfl
private def d749_l3 : List DesubTree := d750 :: d749_tl
private theorem d749_l3_ok : checkDesubChildren certSigmaS1Tbl h741_st (A0.setS 0 0) 1 F 3 d749_l3 = true := checkDesubChildren_cons_of d750_ok d749_tl_ok
private def d751 : DesubTree := (DG 0 1)
private theorem d751_ok : checkDesubTree certSigmaS1Tbl h741_st ((A0.setS 0 0).setP 1 2) d751 = true := rfl
private def d749_l2 : List DesubTree := d751 :: d749_l3
private theorem d749_l2_ok : checkDesubChildren certSigmaS1Tbl h741_st (A0.setS 0 0) 1 F 2 d749_l2 = true := checkDesubChildren_cons_of d751_ok d749_l3_ok
private def d752 : DesubTree := (DG 0 1)
private theorem d752_ok : checkDesubTree certSigmaS1Tbl h741_st ((A0.setS 0 0).setP 1 1) d752 = true := rfl
private def d749_l1 : List DesubTree := d752 :: d749_l2
private theorem d749_l1_ok : checkDesubChildren certSigmaS1Tbl h741_st (A0.setS 0 0) 1 F 1 d749_l1 = true := checkDesubChildren_cons_of d752_ok d749_l2_ok
private def d753 : DesubTree := (DG 0 1)
private theorem d753_ok : checkDesubTree certSigmaS1Tbl h741_st ((A0.setS 0 0).setP 1 0) d753 = true := rfl
private def d749_l0 : List DesubTree := d753 :: d749_l1
private theorem d749_l0_ok : checkDesubChildren certSigmaS1Tbl h741_st (A0.setS 0 0) 1 F 0 d749_l0 = true := checkDesubChildren_cons_of d753_ok d749_l1_ok
private def d749 : DesubTree := BP 1 d749_l0
private theorem d749_ok : checkDesubTree certSigmaS1Tbl h741_st (A0.setS 0 0) d749 = true := checkDesubTree_branchP_of rfl d749_l0_ok
private def d742_l0 : List DesubTree := d749 :: d742_l1
private theorem d742_l0_ok : checkDesubChildren certSigmaS1Tbl h741_st A0 0 T 0 d742_l0 = true := checkDesubChildren_cons_of d749_ok d742_l1_ok
private def d742 : DesubTree := BS 0 d742_l0
private theorem d742_ok : checkDesubTree certSigmaS1Tbl h741_st A0 d742 = true := checkDesubTree_branchS_of rfl d742_l0_ok
private def h741 : HereWit := HD d742
private theorem h741_ok : checkHereWit certSigmaS1Tbl st_1966 3 [T,F,T,T,F,F,T] h741 = true := checkHereWit_deadDesub_of (st' := h741_st) rfl d742_ok
private def h755_st : SState := (SS [(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,F,T,F,T,T,F,F,T,T]] [T] [])] 7)
private def d756_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d756_tl_ok : checkDesubChildren certSigmaS1Tbl h755_st A0 0 T 7 d756_tl = true := rfl
private def d757 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d757_ok : checkDesubTree certSigmaS1Tbl h755_st (A0.setS 0 6) d757 = true := rfl
private def d756_l6 : List DesubTree := d757 :: d756_tl
private theorem d756_l6_ok : checkDesubChildren certSigmaS1Tbl h755_st A0 0 T 6 d756_l6 = true := checkDesubChildren_cons_of d757_ok d756_tl_ok
private def d758 : DesubTree := (DL 0)
private theorem d758_ok : checkDesubTree certSigmaS1Tbl h755_st (A0.setS 0 5) d758 = true := rfl
private def d756_l5 : List DesubTree := d758 :: d756_l6
private theorem d756_l5_ok : checkDesubChildren certSigmaS1Tbl h755_st A0 0 T 5 d756_l5 = true := checkDesubChildren_cons_of d758_ok d756_l6_ok
private def d759 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d759_ok : checkDesubTree certSigmaS1Tbl h755_st (A0.setS 0 4) d759 = true := rfl
private def d756_l4 : List DesubTree := d759 :: d756_l5
private theorem d756_l4_ok : checkDesubChildren certSigmaS1Tbl h755_st A0 0 T 4 d756_l4 = true := checkDesubChildren_cons_of d759_ok d756_l5_ok
private def d760 : DesubTree := (DL 0)
private theorem d760_ok : checkDesubTree certSigmaS1Tbl h755_st (A0.setS 0 3) d760 = true := rfl
private def d756_l3 : List DesubTree := d760 :: d756_l4
private theorem d756_l3_ok : checkDesubChildren certSigmaS1Tbl h755_st A0 0 T 3 d756_l3 = true := checkDesubChildren_cons_of d760_ok d756_l4_ok
private def d761 : DesubTree := (DL 0)
private theorem d761_ok : checkDesubTree certSigmaS1Tbl h755_st (A0.setS 0 2) d761 = true := rfl
private def d756_l2 : List DesubTree := d761 :: d756_l3
private theorem d756_l2_ok : checkDesubChildren certSigmaS1Tbl h755_st A0 0 T 2 d756_l2 = true := checkDesubChildren_cons_of d761_ok d756_l3_ok
private def d762 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d762_ok : checkDesubTree certSigmaS1Tbl h755_st (A0.setS 0 1) d762 = true := rfl
private def d756_l1 : List DesubTree := d762 :: d756_l2
private theorem d756_l1_ok : checkDesubChildren certSigmaS1Tbl h755_st A0 0 T 1 d756_l1 = true := checkDesubChildren_cons_of d762_ok d756_l2_ok
private def d763_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d763_tl_ok : checkDesubChildren certSigmaS1Tbl h755_st (A0.setS 0 0) 1 F 4 d763_tl = true := rfl
private def d764 : DesubTree := (DG 0 1)
private theorem d764_ok : checkDesubTree certSigmaS1Tbl h755_st ((A0.setS 0 0).setP 1 3) d764 = true := rfl
private def d763_l3 : List DesubTree := d764 :: d763_tl
private theorem d763_l3_ok : checkDesubChildren certSigmaS1Tbl h755_st (A0.setS 0 0) 1 F 3 d763_l3 = true := checkDesubChildren_cons_of d764_ok d763_tl_ok
private def d765 : DesubTree := (DG 0 1)
private theorem d765_ok : checkDesubTree certSigmaS1Tbl h755_st ((A0.setS 0 0).setP 1 2) d765 = true := rfl
private def d763_l2 : List DesubTree := d765 :: d763_l3
private theorem d763_l2_ok : checkDesubChildren certSigmaS1Tbl h755_st (A0.setS 0 0) 1 F 2 d763_l2 = true := checkDesubChildren_cons_of d765_ok d763_l3_ok
private def d766 : DesubTree := (DG 0 1)
private theorem d766_ok : checkDesubTree certSigmaS1Tbl h755_st ((A0.setS 0 0).setP 1 1) d766 = true := rfl
private def d763_l1 : List DesubTree := d766 :: d763_l2
private theorem d763_l1_ok : checkDesubChildren certSigmaS1Tbl h755_st (A0.setS 0 0) 1 F 1 d763_l1 = true := checkDesubChildren_cons_of d766_ok d763_l2_ok
private def d767 : DesubTree := (DG 0 1)
private theorem d767_ok : checkDesubTree certSigmaS1Tbl h755_st ((A0.setS 0 0).setP 1 0) d767 = true := rfl
private def d763_l0 : List DesubTree := d767 :: d763_l1
private theorem d763_l0_ok : checkDesubChildren certSigmaS1Tbl h755_st (A0.setS 0 0) 1 F 0 d763_l0 = true := checkDesubChildren_cons_of d767_ok d763_l1_ok
private def d763 : DesubTree := BP 1 d763_l0
private theorem d763_ok : checkDesubTree certSigmaS1Tbl h755_st (A0.setS 0 0) d763 = true := checkDesubTree_branchP_of rfl d763_l0_ok
private def d756_l0 : List DesubTree := d763 :: d756_l1
private theorem d756_l0_ok : checkDesubChildren certSigmaS1Tbl h755_st A0 0 T 0 d756_l0 = true := checkDesubChildren_cons_of d763_ok d756_l1_ok
private def d756 : DesubTree := BS 0 d756_l0
private theorem d756_ok : checkDesubTree certSigmaS1Tbl h755_st A0 d756 = true := checkDesubTree_branchS_of rfl d756_l0_ok
private def h755 : HereWit := HD d756
private theorem h755_ok : checkHereWit certSigmaS1Tbl st_1966 3 [F,T,F,T,T,F,F,T] h755 = true := checkHereWit_deadDesub_of (st' := h755_st) rfl d756_ok
private def h769 : HereWit := (DF 2)
private theorem h769_ok : checkHereWit certSigmaS1Tbl st_1966 3 [F,F,T,F,T,T,F,F,T] h769 = true := rfl
private def t770 : ShortTree := PF
private theorem t770_ok : checkShortTree certSigmaS1Tbl st_1966 3 F [F,F,F,T,F,T,T,F,F,T] t770 = true := rfl
private def h772_st : SState := (SS [(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 7)
private def d773_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d773_tl_ok : checkDesubChildren certSigmaS1Tbl h772_st A0 0 T 7 d773_tl = true := rfl
private def d774 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d774_ok : checkDesubTree certSigmaS1Tbl h772_st (A0.setS 0 6) d774 = true := rfl
private def d773_l6 : List DesubTree := d774 :: d773_tl
private theorem d773_l6_ok : checkDesubChildren certSigmaS1Tbl h772_st A0 0 T 6 d773_l6 = true := checkDesubChildren_cons_of d774_ok d773_tl_ok
private def d775 : DesubTree := (DL 0)
private theorem d775_ok : checkDesubTree certSigmaS1Tbl h772_st (A0.setS 0 5) d775 = true := rfl
private def d773_l5 : List DesubTree := d775 :: d773_l6
private theorem d773_l5_ok : checkDesubChildren certSigmaS1Tbl h772_st A0 0 T 5 d773_l5 = true := checkDesubChildren_cons_of d775_ok d773_l6_ok
private def d776 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d776_ok : checkDesubTree certSigmaS1Tbl h772_st (A0.setS 0 4) d776 = true := rfl
private def d773_l4 : List DesubTree := d776 :: d773_l5
private theorem d773_l4_ok : checkDesubChildren certSigmaS1Tbl h772_st A0 0 T 4 d773_l4 = true := checkDesubChildren_cons_of d776_ok d773_l5_ok
private def d777 : DesubTree := (DL 0)
private theorem d777_ok : checkDesubTree certSigmaS1Tbl h772_st (A0.setS 0 3) d777 = true := rfl
private def d773_l3 : List DesubTree := d777 :: d773_l4
private theorem d773_l3_ok : checkDesubChildren certSigmaS1Tbl h772_st A0 0 T 3 d773_l3 = true := checkDesubChildren_cons_of d777_ok d773_l4_ok
private def d778 : DesubTree := (DL 0)
private theorem d778_ok : checkDesubTree certSigmaS1Tbl h772_st (A0.setS 0 2) d778 = true := rfl
private def d773_l2 : List DesubTree := d778 :: d773_l3
private theorem d773_l2_ok : checkDesubChildren certSigmaS1Tbl h772_st A0 0 T 2 d773_l2 = true := checkDesubChildren_cons_of d778_ok d773_l3_ok
private def d779 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d779_ok : checkDesubTree certSigmaS1Tbl h772_st (A0.setS 0 1) d779 = true := rfl
private def d773_l1 : List DesubTree := d779 :: d773_l2
private theorem d773_l1_ok : checkDesubChildren certSigmaS1Tbl h772_st A0 0 T 1 d773_l1 = true := checkDesubChildren_cons_of d779_ok d773_l2_ok
private def d780_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d780_tl_ok : checkDesubChildren certSigmaS1Tbl h772_st (A0.setS 0 0) 1 F 4 d780_tl = true := rfl
private def d781 : DesubTree := (DG 0 1)
private theorem d781_ok : checkDesubTree certSigmaS1Tbl h772_st ((A0.setS 0 0).setP 1 3) d781 = true := rfl
private def d780_l3 : List DesubTree := d781 :: d780_tl
private theorem d780_l3_ok : checkDesubChildren certSigmaS1Tbl h772_st (A0.setS 0 0) 1 F 3 d780_l3 = true := checkDesubChildren_cons_of d781_ok d780_tl_ok
private def d782 : DesubTree := (DG 0 1)
private theorem d782_ok : checkDesubTree certSigmaS1Tbl h772_st ((A0.setS 0 0).setP 1 2) d782 = true := rfl
private def d780_l2 : List DesubTree := d782 :: d780_l3
private theorem d780_l2_ok : checkDesubChildren certSigmaS1Tbl h772_st (A0.setS 0 0) 1 F 2 d780_l2 = true := checkDesubChildren_cons_of d782_ok d780_l3_ok
private def d783 : DesubTree := (DG 0 1)
private theorem d783_ok : checkDesubTree certSigmaS1Tbl h772_st ((A0.setS 0 0).setP 1 1) d783 = true := rfl
private def d780_l1 : List DesubTree := d783 :: d780_l2
private theorem d780_l1_ok : checkDesubChildren certSigmaS1Tbl h772_st (A0.setS 0 0) 1 F 1 d780_l1 = true := checkDesubChildren_cons_of d783_ok d780_l2_ok
private def d784 : DesubTree := (DG 0 1)
private theorem d784_ok : checkDesubTree certSigmaS1Tbl h772_st ((A0.setS 0 0).setP 1 0) d784 = true := rfl
private def d780_l0 : List DesubTree := d784 :: d780_l1
private theorem d780_l0_ok : checkDesubChildren certSigmaS1Tbl h772_st (A0.setS 0 0) 1 F 0 d780_l0 = true := checkDesubChildren_cons_of d784_ok d780_l1_ok
private def d780 : DesubTree := BP 1 d780_l0
private theorem d780_ok : checkDesubTree certSigmaS1Tbl h772_st (A0.setS 0 0) d780 = true := checkDesubTree_branchP_of rfl d780_l0_ok
private def d773_l0 : List DesubTree := d780 :: d773_l1
private theorem d773_l0_ok : checkDesubChildren certSigmaS1Tbl h772_st A0 0 T 0 d773_l0 = true := checkDesubChildren_cons_of d780_ok d773_l1_ok
private def d773 : DesubTree := BS 0 d773_l0
private theorem d773_ok : checkDesubTree certSigmaS1Tbl h772_st A0 d773 = true := checkDesubTree_branchS_of rfl d773_l0_ok
private def h772 : HereWit := HD d773
private theorem h772_ok : checkHereWit certSigmaS1Tbl st_1966 3 [T,F,F,T,F,T,T,F,F,T] h772 = true := checkHereWit_deadDesub_of (st' := h772_st) rfl d773_ok
private def h786_st : SState := (SS [(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,0,1] [[T],[F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [1,1] [[F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,2] [[F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] [])] 7)
private def d787_tl : List DesubTree := [(BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d787_tl_ok : checkDesubChildren certSigmaS1Tbl h786_st A0 0 T 7 d787_tl = true := rfl
private def d788 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d788_ok : checkDesubTree certSigmaS1Tbl h786_st (A0.setS 0 6) d788 = true := rfl
private def d787_l6 : List DesubTree := d788 :: d787_tl
private theorem d787_l6_ok : checkDesubChildren certSigmaS1Tbl h786_st A0 0 T 6 d787_l6 = true := checkDesubChildren_cons_of d788_ok d787_tl_ok
private def d789 : DesubTree := (DL 0)
private theorem d789_ok : checkDesubTree certSigmaS1Tbl h786_st (A0.setS 0 5) d789 = true := rfl
private def d787_l5 : List DesubTree := d789 :: d787_l6
private theorem d787_l5_ok : checkDesubChildren certSigmaS1Tbl h786_st A0 0 T 5 d787_l5 = true := checkDesubChildren_cons_of d789_ok d787_l6_ok
private def d790 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d790_ok : checkDesubTree certSigmaS1Tbl h786_st (A0.setS 0 4) d790 = true := rfl
private def d787_l4 : List DesubTree := d790 :: d787_l5
private theorem d787_l4_ok : checkDesubChildren certSigmaS1Tbl h786_st A0 0 T 4 d787_l4 = true := checkDesubChildren_cons_of d790_ok d787_l5_ok
private def d791 : DesubTree := (DL 0)
private theorem d791_ok : checkDesubTree certSigmaS1Tbl h786_st (A0.setS 0 3) d791 = true := rfl
private def d787_l3 : List DesubTree := d791 :: d787_l4
private theorem d787_l3_ok : checkDesubChildren certSigmaS1Tbl h786_st A0 0 T 3 d787_l3 = true := checkDesubChildren_cons_of d791_ok d787_l4_ok
private def d792 : DesubTree := (DL 0)
private theorem d792_ok : checkDesubTree certSigmaS1Tbl h786_st (A0.setS 0 2) d792 = true := rfl
private def d787_l2 : List DesubTree := d792 :: d787_l3
private theorem d787_l2_ok : checkDesubChildren certSigmaS1Tbl h786_st A0 0 T 2 d787_l2 = true := checkDesubChildren_cons_of d792_ok d787_l3_ok
private def d793 : DesubTree := (BP 1 [(DG 0 1),(DG 0 1),(DG 0 1),(BS 2 [(DG 4 0),(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1),(DG 0 1)])
private theorem d793_ok : checkDesubTree certSigmaS1Tbl h786_st (A0.setS 0 1) d793 = true := rfl
private def d787_l1 : List DesubTree := d793 :: d787_l2
private theorem d787_l1_ok : checkDesubChildren certSigmaS1Tbl h786_st A0 0 T 1 d787_l1 = true := checkDesubChildren_cons_of d793_ok d787_l2_ok
private def d794_tl : List DesubTree := [(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)]),(DG 0 1),(DG 0 1),(BS 2 [(BP 0 [(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 2 0),(DG 1 0),(DG 1 0),(DG 2 0)]),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0),(DG 4 0)])]
private theorem d794_tl_ok : checkDesubChildren certSigmaS1Tbl h786_st (A0.setS 0 0) 1 F 4 d794_tl = true := rfl
private def d795 : DesubTree := (DG 0 1)
private theorem d795_ok : checkDesubTree certSigmaS1Tbl h786_st ((A0.setS 0 0).setP 1 3) d795 = true := rfl
private def d794_l3 : List DesubTree := d795 :: d794_tl
private theorem d794_l3_ok : checkDesubChildren certSigmaS1Tbl h786_st (A0.setS 0 0) 1 F 3 d794_l3 = true := checkDesubChildren_cons_of d795_ok d794_tl_ok
private def d796 : DesubTree := (DG 0 1)
private theorem d796_ok : checkDesubTree certSigmaS1Tbl h786_st ((A0.setS 0 0).setP 1 2) d796 = true := rfl
private def d794_l2 : List DesubTree := d796 :: d794_l3
private theorem d794_l2_ok : checkDesubChildren certSigmaS1Tbl h786_st (A0.setS 0 0) 1 F 2 d794_l2 = true := checkDesubChildren_cons_of d796_ok d794_l3_ok
private def d797 : DesubTree := (DG 0 1)
private theorem d797_ok : checkDesubTree certSigmaS1Tbl h786_st ((A0.setS 0 0).setP 1 1) d797 = true := rfl
private def d794_l1 : List DesubTree := d797 :: d794_l2
private theorem d794_l1_ok : checkDesubChildren certSigmaS1Tbl h786_st (A0.setS 0 0) 1 F 1 d794_l1 = true := checkDesubChildren_cons_of d797_ok d794_l2_ok
private def d798 : DesubTree := (DG 0 1)
private theorem d798_ok : checkDesubTree certSigmaS1Tbl h786_st ((A0.setS 0 0).setP 1 0) d798 = true := rfl
private def d794_l0 : List DesubTree := d798 :: d794_l1
private theorem d794_l0_ok : checkDesubChildren certSigmaS1Tbl h786_st (A0.setS 0 0) 1 F 0 d794_l0 = true := checkDesubChildren_cons_of d798_ok d794_l1_ok
private def d794 : DesubTree := BP 1 d794_l0
private theorem d794_ok : checkDesubTree certSigmaS1Tbl h786_st (A0.setS 0 0) d794 = true := checkDesubTree_branchP_of rfl d794_l0_ok
private def d787_l0 : List DesubTree := d794 :: d787_l1
private theorem d787_l0_ok : checkDesubChildren certSigmaS1Tbl h786_st A0 0 T 0 d787_l0 = true := checkDesubChildren_cons_of d794_ok d787_l1_ok
private def d787 : DesubTree := BS 0 d787_l0
private theorem d787_ok : checkDesubTree certSigmaS1Tbl h786_st A0 d787 = true := checkDesubTree_branchS_of rfl d787_l0_ok
private def h786 : HereWit := HD d787
private theorem h786_ok : checkHereWit certSigmaS1Tbl st_1966 3 [F,T,F,F,T,F,T,T,F,F,T] h786 = true := checkHereWit_deadDesub_of (st' := h786_st) rfl d787_ok
private def t799 : ShortTree := (SL (DF 2))
private theorem t799_ok : checkShortTree certSigmaS1Tbl st_1966 3 F [F,F,T,F,F,T,F,T,T,F,F,T] t799 = true := rfl
private def t800 : ShortTree := PF
private theorem t800_ok : checkShortTree certSigmaS1Tbl st_1966 3 F [T,F,T,F,F,T,F,T,T,F,F,T] t800 = true := rfl
private def t785 : ShortTree := SN (some h786) t799 t800
private theorem t785_ok : checkShortTree certSigmaS1Tbl st_1966 3 F [F,T,F,F,T,F,T,T,F,F,T] t785 = true := checkShortTree_node_of h786_ok t799_ok t800_ok
private def t801 : ShortTree := (PR 5 2)
private theorem t801_ok : checkShortTree certSigmaS1Tbl st_1966 3 F [T,T,F,F,T,F,T,T,F,F,T] t801 = true := rfl
private def t771 : ShortTree := SN (some h772) t785 t801
private theorem t771_ok : checkShortTree certSigmaS1Tbl st_1966 3 F [T,F,F,T,F,T,T,F,F,T] t771 = true := checkShortTree_node_of h772_ok t785_ok t801_ok
private def t768 : ShortTree := SN (some h769) t770 t771
private theorem t768_ok : checkShortTree certSigmaS1Tbl st_1966 3 F [F,F,T,F,T,T,F,F,T] t768 = true := checkShortTree_node_of h769_ok t770_ok t771_ok
private def t802 : ShortTree := PF
private theorem t802_ok : checkShortTree certSigmaS1Tbl st_1966 3 F [T,F,T,F,T,T,F,F,T] t802 = true := rfl
private def t754 : ShortTree := SN (some h755) t768 t802
private theorem t754_ok : checkShortTree certSigmaS1Tbl st_1966 3 F [F,T,F,T,T,F,F,T] t754 = true := checkShortTree_node_of h755_ok t768_ok t802_ok
private def t803 : ShortTree := PF
private theorem t803_ok : checkShortTree certSigmaS1Tbl st_1966 3 F [T,T,F,T,T,F,F,T] t803 = true := rfl
private def t740 : ShortTree := SN (some h741) t754 t803
private theorem t740_ok : checkShortTree certSigmaS1Tbl st_1966 3 F [T,F,T,T,F,F,T] t740 = true := checkShortTree_node_of h741_ok t754_ok t803_ok
private def t737 : ShortTree := SN (some h738) t739 t740
private theorem t737_ok : checkShortTree certSigmaS1Tbl st_1966 3 F [F,T,T,F,F,T] t737 = true := checkShortTree_node_of h738_ok t739_ok t740_ok
private def t804 : ShortTree := PF
private theorem t804_ok : checkShortTree certSigmaS1Tbl st_1966 3 F [T,T,T,F,F,T] t804 = true := rfl
private def t735 : ShortTree := SN (some h736) t737 t804
private theorem t735_ok : checkShortTree certSigmaS1Tbl st_1966 3 F [T,T,F,F,T] t735 = true := checkShortTree_node_of h736_ok t737_ok t804_ok
private def t669 : ShortTree := SN (some h670) t683 t735
private theorem t669_ok : checkShortTree certSigmaS1Tbl st_1966 3 F [T,F,F,T] t669 = true := checkShortTree_node_of h670_ok t683_ok t735_ok
private def t666 : ShortTree := SN (some h667) t668 t669
private theorem t666_ok : checkShortTree certSigmaS1Tbl st_1966 3 F [F,F,T] t666 = true := checkShortTree_node_of h667_ok t668_ok t669_ok
private def t805 : ShortTree := (PR 5 2)
private theorem t805_ok : checkShortTree certSigmaS1Tbl st_1966 3 F [T,F,T] t805 = true := rfl
private def t652 : ShortTree := SN (some h653) t666 t805
private theorem t652_ok : checkShortTree certSigmaS1Tbl st_1966 3 F [F,T] t652 = true := checkShortTree_node_of h653_ok t666_ok t805_ok
private def t806 : ShortTree := (PR 2 2)
private theorem t806_ok : checkShortTree certSigmaS1Tbl st_1966 3 F [T,T] t806 = true := rfl
private def t650 : ShortTree := SN (some h651) t652 t806
private theorem t650_ok : checkShortTree certSigmaS1Tbl st_1966 3 F [T] t650 = true := checkShortTree_node_of h651_ok t652_ok t806_ok
private def t594 : ShortTree := SN none t595 t650
private theorem t594_ok : checkShortTree certSigmaS1Tbl st_1966 3 F [] t594 = true := checkShortTree_node_of rfl t595_ok t650_ok
private theorem st_1966_ok : ∃ st mv, certSigmaS1Tbl.get 1966 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1966) (mv := MF 3 F (LS (SW 2251 1 3 0 2 [5,3,4,0,2,1,7,8,6])) t594) rfl (checkSigmaMove_freeze_of rfl rfl t594_ok)

private def st_1967 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T])] 3)
private def t808 : ShortTree := (PL 8 0)
private theorem t808_ok : checkShortTree certSigmaS1Tbl st_1967 2 T [F] t808 = true := rfl
private def h810 : HereWit := (DF 8)
private theorem h810_ok : checkHereWit certSigmaS1Tbl st_1967 2 [T] h810 = true := rfl
private def t811 : ShortTree := (PL 8 0)
private theorem t811_ok : checkShortTree certSigmaS1Tbl st_1967 2 T [T,F] t811 = true := rfl
private def h813 : HereWit := (DF 3)
private theorem h813_ok : checkHereWit certSigmaS1Tbl st_1967 2 [T,T] h813 = true := rfl
private def h815 : HereWit := (DF 3)
private theorem h815_ok : checkHereWit certSigmaS1Tbl st_1967 2 [T,T,F] h815 = true := rfl
private def h817 : HereWit := (DF 8)
private theorem h817_ok : checkHereWit certSigmaS1Tbl st_1967 2 [T,T,F,F] h817 = true := rfl
private def t818 : ShortTree := PF
private theorem t818_ok : checkShortTree certSigmaS1Tbl st_1967 2 T [T,T,F,F,F] t818 = true := rfl
private def t819 : ShortTree := (SN (some (HS (SW 2255 0 1 0 0 [0,3,1,2,4,5,7,6]))) (SN (some (DF 8)) (PL 8 0) (SN (some (DF 8)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 8)) PF (SL (DF 3)))) PF) PF))) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SL (DF 8))) PF) PF)) PF) PF))
private theorem t819_ok : checkShortTree certSigmaS1Tbl st_1967 2 T [T,T,F,F,T] t819 = true := rfl
private def t816 : ShortTree := SN (some h817) t818 t819
private theorem t816_ok : checkShortTree certSigmaS1Tbl st_1967 2 T [T,T,F,F] t816 = true := checkShortTree_node_of h817_ok t818_ok t819_ok
private def t820 : ShortTree := PF
private theorem t820_ok : checkShortTree certSigmaS1Tbl st_1967 2 T [T,T,F,T] t820 = true := rfl
private def t814 : ShortTree := SN (some h815) t816 t820
private theorem t814_ok : checkShortTree certSigmaS1Tbl st_1967 2 T [T,T,F] t814 = true := checkShortTree_node_of h815_ok t816_ok t820_ok
private def t821 : ShortTree := PF
private theorem t821_ok : checkShortTree certSigmaS1Tbl st_1967 2 T [T,T,T] t821 = true := rfl
private def t812 : ShortTree := SN (some h813) t814 t821
private theorem t812_ok : checkShortTree certSigmaS1Tbl st_1967 2 T [T,T] t812 = true := checkShortTree_node_of h813_ok t814_ok t821_ok
private def t809 : ShortTree := SN (some h810) t811 t812
private theorem t809_ok : checkShortTree certSigmaS1Tbl st_1967 2 T [T] t809 = true := checkShortTree_node_of h810_ok t811_ok t812_ok
private def t807 : ShortTree := SN none t808 t809
private theorem t807_ok : checkShortTree certSigmaS1Tbl st_1967 2 T [] t807 = true := checkShortTree_node_of rfl t808_ok t809_ok
private theorem st_1967_ok : ∃ st mv, certSigmaS1Tbl.get 1967 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1967) (mv := MF 2 T (LS (SW 2254 2 0 1 0 [8,0,3,1,2,4,7,5,6])) t807) rfl (checkSigmaMove_freeze_of rfl rfl t807_ok)

private def st_1968 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[F],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T])] 3)
private def t823 : ShortTree := (SN (some (DF 8)) (PR 8 0) (SN (some (DF 8)) (SN (some (DF 8)) (SN (some (DF 3)) PF (SN (some (DF 8)) (PR 8 0) (SN (some (DF 8)) (SN (some (DF 3)) (PR 3 2) (PR 8 0)) PF))) PF) (PR 3 2)))
private theorem t823_ok : checkShortTree certSigmaS1Tbl st_1968 2 F [F] t823 = true := rfl
private def h825 : HereWit := (DF 8)
private theorem h825_ok : checkHereWit certSigmaS1Tbl st_1968 2 [T] h825 = true := rfl
private def h827 : HereWit := (HD (BS 0 [(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))
private theorem h827_ok : checkHereWit certSigmaS1Tbl st_1968 2 [F,T] h827 = true := rfl
private def h829 : HereWit := (DF 3)
private theorem h829_ok : checkHereWit certSigmaS1Tbl st_1968 2 [F,F,T] h829 = true := rfl
private def t830 : ShortTree := PF
private theorem t830_ok : checkShortTree certSigmaS1Tbl st_1968 2 F [F,F,F,T] t830 = true := rfl
private def h832 : HereWit := (DF 8)
private theorem h832_ok : checkHereWit certSigmaS1Tbl st_1968 2 [T,F,F,T] h832 = true := rfl
private def h834 : HereWit := (DF 8)
private theorem h834_ok : checkHereWit certSigmaS1Tbl st_1968 2 [F,T,F,F,T] h834 = true := rfl
private def h836 : HereWit := (DF 3)
private theorem h836_ok : checkHereWit certSigmaS1Tbl st_1968 2 [F,F,T,F,F,T] h836 = true := rfl
private def t837 : ShortTree := PF
private theorem t837_ok : checkShortTree certSigmaS1Tbl st_1968 2 F [F,F,F,T,F,F,T] t837 = true := rfl
private def t838 : ShortTree := (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (HD (BS 0 [(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 3)) PF (SN (some (DF 3)) (PR 3 2) (SL (HS (SW 2257 0 1 0 0 [0,1,3,2,4,5,6,7]))))) PF) PF))
private theorem t838_ok : checkShortTree certSigmaS1Tbl st_1968 2 F [T,F,F,T,F,F,T] t838 = true := rfl
private def t835 : ShortTree := SN (some h836) t837 t838
private theorem t835_ok : checkShortTree certSigmaS1Tbl st_1968 2 F [F,F,T,F,F,T] t835 = true := checkShortTree_node_of h836_ok t837_ok t838_ok
private def t839 : ShortTree := PF
private theorem t839_ok : checkShortTree certSigmaS1Tbl st_1968 2 F [T,F,T,F,F,T] t839 = true := rfl
private def t833 : ShortTree := SN (some h834) t835 t839
private theorem t833_ok : checkShortTree certSigmaS1Tbl st_1968 2 F [F,T,F,F,T] t833 = true := checkShortTree_node_of h834_ok t835_ok t839_ok
private def h841 : HereWit := (DF 8)
private theorem h841_ok : checkHereWit certSigmaS1Tbl st_1968 2 [T,T,F,F,T] h841 = true := rfl
private def t842 : ShortTree := (SN (some (DF 3)) (PR 3 2) (SN (some (DF 8)) (SN (some (HD (BS 0 [(DL 0),(BP 0 [(DR 0),(DG 1 0),(DR 0),(DG 3 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 3)) PF (SN (some (DF 8)) (SN (some (DF 8)) (SL (DF 3)) PF) (PR 8 0))) PF) PF))
private theorem t842_ok : checkShortTree certSigmaS1Tbl st_1968 2 F [F,T,T,F,F,T] t842 = true := rfl
private def t843 : ShortTree := PF
private theorem t843_ok : checkShortTree certSigmaS1Tbl st_1968 2 F [T,T,T,F,F,T] t843 = true := rfl
private def t840 : ShortTree := SN (some h841) t842 t843
private theorem t840_ok : checkShortTree certSigmaS1Tbl st_1968 2 F [T,T,F,F,T] t840 = true := checkShortTree_node_of h841_ok t842_ok t843_ok
private def t831 : ShortTree := SN (some h832) t833 t840
private theorem t831_ok : checkShortTree certSigmaS1Tbl st_1968 2 F [T,F,F,T] t831 = true := checkShortTree_node_of h832_ok t833_ok t840_ok
private def t828 : ShortTree := SN (some h829) t830 t831
private theorem t828_ok : checkShortTree certSigmaS1Tbl st_1968 2 F [F,F,T] t828 = true := checkShortTree_node_of h829_ok t830_ok t831_ok
private def t844 : ShortTree := (PR 8 0)
private theorem t844_ok : checkShortTree certSigmaS1Tbl st_1968 2 F [T,F,T] t844 = true := rfl
private def t826 : ShortTree := SN (some h827) t828 t844
private theorem t826_ok : checkShortTree certSigmaS1Tbl st_1968 2 F [F,T] t826 = true := checkShortTree_node_of h827_ok t828_ok t844_ok
private def t845 : ShortTree := (PR 3 2)
private theorem t845_ok : checkShortTree certSigmaS1Tbl st_1968 2 F [T,T] t845 = true := rfl
private def t824 : ShortTree := SN (some h825) t826 t845
private theorem t824_ok : checkShortTree certSigmaS1Tbl st_1968 2 F [T] t824 = true := checkShortTree_node_of h825_ok t826_ok t845_ok
private def t822 : ShortTree := SN none t823 t824
private theorem t822_ok : checkShortTree certSigmaS1Tbl st_1968 2 F [] t822 = true := checkShortTree_node_of rfl t823_ok t824_ok
private theorem st_1968_ok : ∃ st mv, certSigmaS1Tbl.get 1968 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1968) (mv := MF 2 F (LS (SW 2256 2 0 1 0 [8,0,3,1,2,4,7,5,6])) t822) rfl (checkSigmaMove_freeze_of rfl rfl t822_ok)

private def st_1969 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T])] 3)
private def t847 : ShortTree := (PL 8 0)
private theorem t847_ok : checkShortTree certSigmaS1Tbl st_1969 2 T [F] t847 = true := rfl
private def h849 : HereWit := (DF 8)
private theorem h849_ok : checkHereWit certSigmaS1Tbl st_1969 2 [T] h849 = true := rfl
private def t850 : ShortTree := (PL 8 0)
private theorem t850_ok : checkShortTree certSigmaS1Tbl st_1969 2 T [T,F] t850 = true := rfl
private def h852 : HereWit := (DF 7)
private theorem h852_ok : checkHereWit certSigmaS1Tbl st_1969 2 [T,T] h852 = true := rfl
private def h854 : HereWit := (DF 7)
private theorem h854_ok : checkHereWit certSigmaS1Tbl st_1969 2 [T,T,F] h854 = true := rfl
private def h856 : HereWit := (DF 3)
private theorem h856_ok : checkHereWit certSigmaS1Tbl st_1969 2 [T,T,F,F] h856 = true := rfl
private def t857 : ShortTree := PF
private theorem t857_ok : checkShortTree certSigmaS1Tbl st_1969 2 T [T,T,F,F,F] t857 = true := rfl
private def h859 : HereWit := (HS (SW 2259 0 1 0 0 [0,3,1,2,4,5,7,6]))
private theorem h859_ok : checkHereWit certSigmaS1Tbl st_1969 2 [T,T,F,F,T] h859 = true := rfl
private def t860 : ShortTree := (SN (some (DF 8)) (PL 8 0) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 3)) PF (SL (DF 7)))) PF) PF)))
private theorem t860_ok : checkShortTree certSigmaS1Tbl st_1969 2 T [T,T,F,F,T,F] t860 = true := rfl
private def t861 : ShortTree := (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (HS (SW 2260 0 1 0 0 [0,3,1,2,4,5,7,6])))) PF) PF)) PF) PF)
private theorem t861_ok : checkShortTree certSigmaS1Tbl st_1969 2 T [T,T,F,F,T,T] t861 = true := rfl
private def t858 : ShortTree := SN (some h859) t860 t861
private theorem t858_ok : checkShortTree certSigmaS1Tbl st_1969 2 T [T,T,F,F,T] t858 = true := checkShortTree_node_of h859_ok t860_ok t861_ok
private def t855 : ShortTree := SN (some h856) t857 t858
private theorem t855_ok : checkShortTree certSigmaS1Tbl st_1969 2 T [T,T,F,F] t855 = true := checkShortTree_node_of h856_ok t857_ok t858_ok
private def t862 : ShortTree := PF
private theorem t862_ok : checkShortTree certSigmaS1Tbl st_1969 2 T [T,T,F,T] t862 = true := rfl
private def t853 : ShortTree := SN (some h854) t855 t862
private theorem t853_ok : checkShortTree certSigmaS1Tbl st_1969 2 T [T,T,F] t853 = true := checkShortTree_node_of h854_ok t855_ok t862_ok
private def t863 : ShortTree := PF
private theorem t863_ok : checkShortTree certSigmaS1Tbl st_1969 2 T [T,T,T] t863 = true := rfl
private def t851 : ShortTree := SN (some h852) t853 t863
private theorem t851_ok : checkShortTree certSigmaS1Tbl st_1969 2 T [T,T] t851 = true := checkShortTree_node_of h852_ok t853_ok t863_ok
private def t848 : ShortTree := SN (some h849) t850 t851
private theorem t848_ok : checkShortTree certSigmaS1Tbl st_1969 2 T [T] t848 = true := checkShortTree_node_of h849_ok t850_ok t851_ok
private def t846 : ShortTree := SN none t847 t848
private theorem t846_ok : checkShortTree certSigmaS1Tbl st_1969 2 T [] t846 = true := checkShortTree_node_of rfl t847_ok t848_ok
private theorem st_1969_ok : ∃ st mv, certSigmaS1Tbl.get 1969 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1969) (mv := MF 2 T (LS (SW 2258 0 2 1 0 [0,1,3,2,8,4,5,7,6])) t846) rfl (checkSigmaMove_freeze_of rfl rfl t846_ok)

private def st_1970 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,T] [T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F] [T,F,F,T,F,F,T])] 1)
private def t864 : ShortTree := (SN none (PL 6 0) (SN (some (DF 5)) (PL 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PL 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SL (HS (SW 2262 0 0 0 0 [0,1,2,4,3])))) PF) PF)) PF) PF))) PF) PF)))
private theorem t864_ok : checkShortTree certSigmaS1Tbl st_1970 1 T [] t864 = true := rfl
private theorem st_1970_ok : ∃ st mv, certSigmaS1Tbl.get 1970 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1970) (mv := MF 1 T (LS (SW 2261 1 0 0 0 [5,6,0,1,4,2,3])) t864) rfl (checkSigmaMove_freeze_of rfl rfl t864_ok)

private def st_1971 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [1,2,1] [[F],[T]] [T] []),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T])] 3)
private def t865 : ShortTree := (SN none (PL 8 0) (SN (some (DF 8)) (PL 8 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (HS (SW 2264 0 1 0 0 [0,3,1,2,4,5,7,6]))) (PL 8 0) (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SN (some (DF 7)) (SN (some (DF 7)) (SN (some (DF 3)) PF (SL (HS (SW 2265 0 1 0 0 [0,3,1,2,4,5,7,6])))) PF) PF)) PF) PF))) PF) PF)))
private theorem t865_ok : checkShortTree certSigmaS1Tbl st_1971 2 T [] t865 = true := rfl
private theorem st_1971_ok : ∃ st mv, certSigmaS1Tbl.get 1971 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1971) (mv := MF 2 T (LS (SW 2263 0 2 1 0 [0,1,3,2,8,4,5,7,6])) t865) rfl (checkSigmaMove_freeze_of rfl rfl t865_ok)

private def st_1972 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T])] 1)
private def t866 : ShortTree := (SN none (PL 6 0) (SN (some (DF 5)) (PL 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PL 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SL (HS (SW 2267 0 0 0 0 [0,1,2,4,3])))) PF) PF)) PF) PF))) PF) PF)))
private theorem t866_ok : checkShortTree certSigmaS1Tbl st_1972 1 T [] t866 = true := rfl
private theorem st_1972_ok : ∃ st mv, certSigmaS1Tbl.get 1972 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1972) (mv := MF 1 T (LS (SW 2266 1 0 0 0 [5,6,0,1,4,2,3])) t866) rfl (checkSigmaMove_freeze_of rfl rfl t866_ok)

private def st_1973 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,T] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,T]] [T] []),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T,T]] [T] []),(SF [0,1,0] [[F],[T]] [T] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T,F] [T,F,F,T,F,F,T,F,T,T,F,F,T])] 1)
private def t867 : ShortTree := (SN none (PL 5 0) (SN (some (DF 5)) (PL 5 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (HS (SW 2269 0 0 0 0 [0,1,4,2,3]))) (PL 6 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 5)) PF (SL (DF 5))) PF) PF)) PF) PF))) PF) PF)))
private theorem t867_ok : checkShortTree certSigmaS1Tbl st_1973 1 T [] t867 = true := rfl
private theorem st_1973_ok : ∃ st mv, certSigmaS1Tbl.get 1973 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1973) (mv := MF 1 T (LS (SW 2268 1 0 0 0 [5,6,0,1,4,2,3])) t867) rfl (checkSigmaMove_freeze_of rfl rfl t867_ok)

theorem sigmaS1P20_ok :
    ∀ i, 1927 ≤ i → i < 1974 →
      ∃ st mv, certSigmaS1Tbl.get i = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 1950
  · 
    by_cases h1 : i < 1938
    · 
      by_cases h2 : i < 1932
      · 
        by_cases h3 : i < 1929
        · 
          by_cases h4 : i < 1928
          · exact (by omega : 1927 = i) ▸ st_1927_ok
          · exact (by omega : 1928 = i) ▸ st_1928_ok
        · 
          by_cases h5 : i < 1930
          · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 1930; omega)
          · 
            by_cases h6 : i < 1931
            · exact (by omega : 1930 = i) ▸ st_1930_ok
            · exact (by omega : 1931 = i) ▸ st_1931_ok
      · 
        by_cases h7 : i < 1935
        · 
          by_cases h8 : i < 1933
          · exact (by omega : 1932 = i) ▸ st_1932_ok
          · 
            by_cases h9 : i < 1934
            · exact (by omega : 1933 = i) ▸ st_1933_ok
            · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 1935; omega)
        · 
          by_cases h10 : i < 1936
          · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 1936; omega)
          · 
            by_cases h11 : i < 1937
            · exact (by omega : 1936 = i) ▸ st_1936_ok
            · exact (by omega : 1937 = i) ▸ st_1937_ok
    · 
      by_cases h12 : i < 1944
      · 
        by_cases h13 : i < 1941
        · 
          by_cases h14 : i < 1939
          · exact (by omega : 1938 = i) ▸ st_1938_ok
          · 
            by_cases h15 : i < 1940
            · exact (by omega : 1939 = i) ▸ st_1939_ok
            · exact (by omega : 1940 = i) ▸ st_1940_ok
        · 
          by_cases h16 : i < 1942
          · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 1942; omega)
          · 
            by_cases h17 : i < 1943
            · exact (by omega : 1942 = i) ▸ st_1942_ok
            · exact (by omega : 1943 = i) ▸ st_1943_ok
      · 
        by_cases h18 : i < 1947
        · 
          by_cases h19 : i < 1945
          · exact (by omega : 1944 = i) ▸ st_1944_ok
          · 
            by_cases h20 : i < 1946
            · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 1946; omega)
            · exact (by omega : 1946 = i) ▸ st_1946_ok
        · 
          by_cases h21 : i < 1948
          · exact (by omega : 1947 = i) ▸ st_1947_ok
          · 
            by_cases h22 : i < 1949
            · exact (by omega : 1948 = i) ▸ st_1948_ok
            · exact (by omega : 1949 = i) ▸ st_1949_ok
  · 
    by_cases h23 : i < 1962
    · 
      by_cases h24 : i < 1956
      · 
        by_cases h25 : i < 1953
        · 
          by_cases h26 : i < 1951
          · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 1951; omega)
          · 
            by_cases h27 : i < 1952
            · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 1952; omega)
            · exact (by omega : 1952 = i) ▸ st_1952_ok
        · 
          by_cases h28 : i < 1954
          · exact (by omega : 1953 = i) ▸ st_1953_ok
          · 
            by_cases h29 : i < 1955
            · exact (by omega : 1954 = i) ▸ st_1954_ok
            · exact (by omega : 1955 = i) ▸ st_1955_ok
      · 
        by_cases h30 : i < 1959
        · 
          by_cases h31 : i < 1957
          · exact (by omega : 1956 = i) ▸ st_1956_ok
          · 
            by_cases h32 : i < 1958
            · exact (by omega : 1957 = i) ▸ st_1957_ok
            · exact (by omega : 1958 = i) ▸ st_1958_ok
        · 
          by_cases h33 : i < 1960
          · exact (by omega : 1959 = i) ▸ st_1959_ok
          · 
            by_cases h34 : i < 1961
            · exact (by omega : 1960 = i) ▸ st_1960_ok
            · exact (by omega : 1961 = i) ▸ st_1961_ok
    · 
      by_cases h35 : i < 1968
      · 
        by_cases h36 : i < 1965
        · 
          by_cases h37 : i < 1963
          · exact (by omega : 1962 = i) ▸ st_1962_ok
          · 
            by_cases h38 : i < 1964
            · exact (by omega : 1963 = i) ▸ st_1963_ok
            · exact (by omega : 1964 = i) ▸ st_1964_ok
        · 
          by_cases h39 : i < 1966
          · exact (by omega : 1965 = i) ▸ st_1965_ok
          · 
            by_cases h40 : i < 1967
            · exact (by omega : 1966 = i) ▸ st_1966_ok
            · exact (by omega : 1967 = i) ▸ st_1967_ok
      · 
        by_cases h41 : i < 1971
        · 
          by_cases h42 : i < 1969
          · exact (by omega : 1968 = i) ▸ st_1968_ok
          · 
            by_cases h43 : i < 1970
            · exact (by omega : 1969 = i) ▸ st_1969_ok
            · exact (by omega : 1970 = i) ▸ st_1970_ok
        · 
          by_cases h44 : i < 1972
          · exact (by omega : 1971 = i) ▸ st_1971_ok
          · 
            by_cases h45 : i < 1973
            · exact (by omega : 1972 = i) ▸ st_1972_ok
            · exact (by omega : 1973 = i) ▸ st_1973_ok

end SigmaS1P20

end XYXAvoid
