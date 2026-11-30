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
# Pure-Kernel `W_sigma` Verification Part 18 for `S1` (states 1810..1925)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS1P18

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

private def st_1810 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T])] 1)
private def t0 : ShortTree := (SN none (SN (some (DF 8)) (PR 8 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 8)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SN (some (DF 7)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 7)) PF (SL (HS (SW 2110 0 1 0 0 [0,1,3,2,4,5,6,7])))) PF) PF))) PF) (PR 8 0))) PF) (PR 3 2))) (PR 8 0))
private theorem t0_ok : checkShortTree certSigmaS1Tbl st_1810 2 F [] t0 = true := rfl
private theorem st_1810_ok : ∃ st mv, certSigmaS1Tbl.get 1810 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1810) (mv := MF 2 F (LS (SW 2109 0 2 1 0 [0,1,3,2,8,4,5,7,6])) t0) rfl (checkSigmaMove_freeze_of rfl rfl t0_ok)

private def sl0 : List SigmaMove := [
  (MF 1 F (LS (SW 2111 1 0 0 0 [5,6,0,1,4,2,3])) (SN none (SN (some (DF 5)) (PR 5 0) (SN (some (DF 5)) (SN (some (DF 5)) (SN (some (DF 4)) PF (SN (some (DF 5)) (PR 6 0) (PR 5 0))) PF) (PR 4 2))) (PR 5 0))),
  (MF 2 T (LD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 8),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 8)) (PL 7 1) (PL 8 0)) (PL 8 0)))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS1Tbl 1811 sl0 = true := rfl

private def st_1813 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T] [F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,T,T,F,F,T])] 1)
private def t1 : ShortTree := (SN none (SN (some (DF 8)) (PL 7 1) (SN (some (DF 8)) (PL 3 1) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 7)) (PL 8 0) (PL 7 1))) PF) PF))) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 8)) (SN (some (DF 8)) (PL 7 1) (PL 8 0)) (PL 8 0))) (PL 3 1)) (PL 3 1)))
private theorem t1_ok : checkShortTree certSigmaS1Tbl st_1813 2 T [] t1 = true := rfl
private theorem st_1813_ok : ∃ st mv, certSigmaS1Tbl.get 1813 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1813) (mv := MF 2 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DR 8),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) t1) rfl (checkSigmaMove_freeze_of rfl rfl t1_ok)

private def sl1 : List SigmaMove := [
  (MF 2 T (LD (BS 0 [(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 8),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 8)) (PL 7 1) (PL 8 0)) (PL 8 0)))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS1Tbl 1814 sl1 = true := rfl

private def sl2 : List SigmaMove := [
  (MF 2 T (LD (BS 0 [(BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 8),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 8)) (PL 7 1) (PL 8 0)) (PL 8 0)))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS1Tbl 1815 sl2 = true := rfl

private def st_1816 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T] [F,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F,T])] 1)
private def t2 : ShortTree := (SN none (SN (some (HS (SW 1805 0 2 0 0 [4,0,2,1,3,5,6]))) (PL 2 1) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (PL 4 0) (PL 2 1)) (PL 2 1))) PF) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 2 1) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0)))
private theorem t2_ok : checkShortTree certSigmaS1Tbl st_1816 1 T [] t2 = true := rfl
private theorem st_1816_ok : ∃ st mv, certSigmaS1Tbl.get 1816 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1816) (mv := MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])) t2) rfl (checkSigmaMove_freeze_of rfl rfl t2_ok)

private def st_1817 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T])] 1)
private def t3 : ShortTree := (SN none (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (HS (SW 1811 0 2 0 0 [4,0,2,1,3,5,6]))) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 4)) PF)) PF) PF)) PF))) PF) (PR 2 2))) (PR 4 0))
private theorem t3_ok : checkShortTree certSigmaS1Tbl st_1817 1 F [] t3 = true := rfl
private theorem st_1817_ok : ∃ st mv, certSigmaS1Tbl.get 1817 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1817) (mv := MF 1 F (LS (SW 2112 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t3) rfl (checkSigmaMove_freeze_of rfl rfl t3_ok)

private def sl3 : List SigmaMove := [
  (MF 0 F (LS (SW 2113 0 1 0 0 [0,1,2,3,4,5,6])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 2114 1 0 0 0 [0,1,2]))) (PR 1 0) (PR 0 0))) PF) (PR 0 0))) (PR 0 0)))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS1Tbl 1818 sl3 = true := rfl

private def st_1819 : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [0,3,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[F]] [] [T]),(SF [1,3,1] [[T],[T]] [] [T]),(SF [3,0,3] [[T],[T]] [] [T]),(SF [3,1,3] [[T],[T]] [] [T]),(SF [3,2,3] [[T],[F]] [] [T])] 3)
private def t5 : ShortTree := (SN (some (HS (SW 1038 2 0 1 0 [8,6,1,2,0,7,4,3,5]))) (PL 8 2) (SN (some (HS (SW 1039 2 0 1 0 [8,6,1,2,0,7,4,3,5]))) (PL 2 1) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1040 2 0 1 0 [8,6,1,2,0,7,4,3,5]))) PF (SN (some (DF 8)) (SN (some (DF 8)) (PL 2 1) (PL 8 2)) (PL 8 2))) PF) PF)))
private theorem t5_ok : checkShortTree certSigmaS1Tbl st_1819 3 T [F] t5 = true := rfl
private def h7 : HereWit := (DF 2)
private theorem h7_ok : checkHereWit certSigmaS1Tbl st_1819 3 [T] h7 = true := rfl
private def h9 : HereWit := (DF 2)
private theorem h9_ok : checkHereWit certSigmaS1Tbl st_1819 3 [T,F] h9 = true := rfl
private def h11 : HereWit := (HS (SW 1041 2 0 1 0 [8,6,1,2,0,7,4,3,5]))
private theorem h11_ok : checkHereWit certSigmaS1Tbl st_1819 3 [T,F,F] h11 = true := rfl
private def t12 : ShortTree := PF
private theorem t12_ok : checkShortTree certSigmaS1Tbl st_1819 3 T [T,F,F,F] t12 = true := rfl
private def h14 : HereWit := (HS (SW 1042 2 0 1 0 [8,6,1,2,0,7,4,3,5]))
private theorem h14_ok : checkHereWit certSigmaS1Tbl st_1819 3 [T,F,F,T] h14 = true := rfl
private def t15 : ShortTree := (SN (some (HS (SW 1043 2 0 1 0 [8,6,1,2,0,7,4,3,5]))) (PL 8 2) (SN (some (HS (SW 1044 2 0 1 0 [8,6,1,2,0,7,4,3,5]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1045 2 0 1 0 [8,6,1,2,0,7,4,3,5]))) PF (SN (some (HS (SW 1046 2 0 1 0 [8,6,1,2,0,7,4,3,5]))) (PL 2 1) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)))
private theorem t15_ok : checkShortTree certSigmaS1Tbl st_1819 3 T [T,F,F,T,F] t15 = true := rfl
private def t16 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1047 2 0 1 0 [8,6,1,2,0,7,4,3,5]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1048 2 0 1 0 [8,6,1,2,0,7,4,3,5]))) PF (SN (some (DF 8)) (SL (HS (SW 1049 2 0 1 0 [8,6,1,2,0,7,4,3,5]))) (PL 8 2))) PF) PF)) PF) PF)
private theorem t16_ok : checkShortTree certSigmaS1Tbl st_1819 3 T [T,F,F,T,T] t16 = true := rfl
private def t13 : ShortTree := SN (some h14) t15 t16
private theorem t13_ok : checkShortTree certSigmaS1Tbl st_1819 3 T [T,F,F,T] t13 = true := checkShortTree_node_of h14_ok t15_ok t16_ok
private def t10 : ShortTree := SN (some h11) t12 t13
private theorem t10_ok : checkShortTree certSigmaS1Tbl st_1819 3 T [T,F,F] t10 = true := checkShortTree_node_of h11_ok t12_ok t13_ok
private def t17 : ShortTree := (PL 2 1)
private theorem t17_ok : checkShortTree certSigmaS1Tbl st_1819 3 T [T,F,T] t17 = true := rfl
private def t8 : ShortTree := SN (some h9) t10 t17
private theorem t8_ok : checkShortTree certSigmaS1Tbl st_1819 3 T [T,F] t8 = true := checkShortTree_node_of h9_ok t10_ok t17_ok
private def t18 : ShortTree := (PL 2 1)
private theorem t18_ok : checkShortTree certSigmaS1Tbl st_1819 3 T [T,T] t18 = true := rfl
private def t6 : ShortTree := SN (some h7) t8 t18
private theorem t6_ok : checkShortTree certSigmaS1Tbl st_1819 3 T [T] t6 = true := checkShortTree_node_of h7_ok t8_ok t18_ok
private def t4 : ShortTree := SN none t5 t6
private theorem t4_ok : checkShortTree certSigmaS1Tbl st_1819 3 T [] t4 = true := checkShortTree_node_of rfl t5_ok t6_ok
private theorem st_1819_ok : ∃ st mv, certSigmaS1Tbl.get 1819 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1819) (mv := MF 3 T (LS (SW 2115 0 1 3 2 [0,2,1,3,5,4,6,7,8])) t4) rfl (checkSigmaMove_freeze_of rfl rfl t4_ok)

private def st_1820 : SState := (SS [(SF [0] [] [F,T] [T,F,T]),(SF [0,0] [[T,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T] [F,F,T]),(SF [2] [] [F,T] [T,F,T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F,T]] [] [T])] 1)
private def t20 : ShortTree := (PL 8 1)
private theorem t20_ok : checkShortTree certSigmaS1Tbl st_1820 2 T [F] t20 = true := rfl
private def h22 : HereWit := (DF 3)
private theorem h22_ok : checkHereWit certSigmaS1Tbl st_1820 2 [T] h22 = true := rfl
private def h24 : HereWit := (DF 3)
private theorem h24_ok : checkHereWit certSigmaS1Tbl st_1820 2 [T,F] h24 = true := rfl
private def h26 : HereWit := (HS (SW 1821 1 0 0 0 [4,6,0,5,2,1,3]))
private theorem h26_ok : checkHereWit certSigmaS1Tbl st_1820 2 [T,F,F] h26 = true := rfl
private def t27 : ShortTree := PF
private theorem t27_ok : checkShortTree certSigmaS1Tbl st_1820 2 T [T,F,F,F] t27 = true := rfl
private def h29 : HereWit := (DF 5)
private theorem h29_ok : checkHereWit certSigmaS1Tbl st_1820 2 [T,F,F,T] h29 = true := rfl
private def t30 : ShortTree := (SN (some (DF 5)) (PL 7 2) (SN (some (DF 5)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PL 3 1) (SN (some (DF 3)) (SL (DF 3)) PF))) PF) PF)))
private theorem t30_ok : checkShortTree certSigmaS1Tbl st_1820 2 T [T,F,F,T,F] t30 = true := rfl
private def t31 : ShortTree := (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HS (SW 1822 1 0 0 0 [4,6,0,5,2,1,3]))) PF (SN (some (DF 5)) (SL (DF 5)) (PL 7 2))) PF) PF)) PF) PF)
private theorem t31_ok : checkShortTree certSigmaS1Tbl st_1820 2 T [T,F,F,T,T] t31 = true := rfl
private def t28 : ShortTree := SN (some h29) t30 t31
private theorem t28_ok : checkShortTree certSigmaS1Tbl st_1820 2 T [T,F,F,T] t28 = true := checkShortTree_node_of h29_ok t30_ok t31_ok
private def t25 : ShortTree := SN (some h26) t27 t28
private theorem t25_ok : checkShortTree certSigmaS1Tbl st_1820 2 T [T,F,F] t25 = true := checkShortTree_node_of h26_ok t27_ok t28_ok
private def t32 : ShortTree := (PL 3 1)
private theorem t32_ok : checkShortTree certSigmaS1Tbl st_1820 2 T [T,F,T] t32 = true := rfl
private def t23 : ShortTree := SN (some h24) t25 t32
private theorem t23_ok : checkShortTree certSigmaS1Tbl st_1820 2 T [T,F] t23 = true := checkShortTree_node_of h24_ok t25_ok t32_ok
private def t33 : ShortTree := (PL 3 1)
private theorem t33_ok : checkShortTree certSigmaS1Tbl st_1820 2 T [T,T] t33 = true := rfl
private def t21 : ShortTree := SN (some h22) t23 t33
private theorem t21_ok : checkShortTree certSigmaS1Tbl st_1820 2 T [T] t21 = true := checkShortTree_node_of h22_ok t23_ok t33_ok
private def t19 : ShortTree := SN none t20 t21
private theorem t19_ok : checkShortTree certSigmaS1Tbl st_1820 2 T [] t19 = true := checkShortTree_node_of rfl t20_ok t21_ok
private theorem st_1820_ok : ∃ st mv, certSigmaS1Tbl.get 1820 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1820) (mv := MF 2 T (LD (BP 0 [(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 2 [(DR 5),(DR 5),(DG 8 0),(DR 5),(DR 5),(DR 5),(DR 5),(DR 5),(DR 5)]),(DG 3 0),(DG 3 0),(BP 2 [(DR 5),(DR 5),(DG 8 0),(DR 5),(DR 5),(DR 5),(DR 5),(DR 5),(DR 5)]),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t19) rfl (checkSigmaMove_freeze_of rfl rfl t19_ok)

private def sl4 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 2 T (LD (BP 0 [(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 5),(DG 3 0),(DG 3 0),(DL 5),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (SN (some (DF 5)) (PL 7 2) (PL 5 0)) (PL 5 0)))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS1Tbl 1821 sl4 = true := rfl

private def sl5 : List SigmaMove := [
  (MF 2 T (LS (SW 2116 0 2 1 0 [0,1,3,2,5,6,8,7,4])) (SN none (SN (some (DF 5)) (PL 7 2) (SN (some (DF 5)) (PL 3 1) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PL 5 0) (PL 7 2))) PF) PF))) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 5)) (PL 7 2) (PL 5 0)) (PL 5 0))) (PL 3 1)) (PL 3 1))))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS1Tbl 1824 sl5 = true := rfl

private def st_1825 : SState := (SS [(SF [0] [] [T,F,F,T] [T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T] [F,T,F,F,T]),(SF [2] [] [T,F,F,T] [T,T,F,F,T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T]] [] [T])] 1)
private def lst_1825 : SState := ⟨st_1825.frags, setBit4 st_1825.lmask 2⟩
private def d34_tl : List DesubTree := [(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 5),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d34_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1825 A0 0 F 3 d34_tl = true := rfl
private def d35_tl : List DesubTree := [(DG 3 0),(DG 3 0),(BP 2 [(DR 5),(DR 5),(DG 8 0),(DR 5),(BS 0 [(DG 3 1),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 5),(DR 5),(DR 5),(DR 5)]),(DG 3 0),(DG 3 0),(DG 3 0)]
private theorem d35_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1825 (A0.setP 0 2) 2 T 5 d35_tl = true := rfl
private def d36 : DesubTree := (BP 2 [(DR 5),(DR 5),(DG 8 0),(DR 5),(BS 0 [(DG 3 1),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 5),(DR 5),(DR 5),(DR 5)])
private theorem d36_ok : checkDesubTree certSigmaS1Tbl lst_1825 ((A0.setP 0 2).setS 2 4) d36 = true := rfl
private def d35_l4 : List DesubTree := d36 :: d35_tl
private theorem d35_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1825 (A0.setP 0 2) 2 T 4 d35_l4 = true := checkDesubChildren_cons_of d36_ok d35_tl_ok
private def d37 : DesubTree := (DG 3 0)
private theorem d37_ok : checkDesubTree certSigmaS1Tbl lst_1825 ((A0.setP 0 2).setS 2 3) d37 = true := rfl
private def d35_l3 : List DesubTree := d37 :: d35_l4
private theorem d35_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1825 (A0.setP 0 2) 2 T 3 d35_l3 = true := checkDesubChildren_cons_of d37_ok d35_l4_ok
private def d38 : DesubTree := (DG 3 0)
private theorem d38_ok : checkDesubTree certSigmaS1Tbl lst_1825 ((A0.setP 0 2).setS 2 2) d38 = true := rfl
private def d35_l2 : List DesubTree := d38 :: d35_l3
private theorem d35_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1825 (A0.setP 0 2) 2 T 2 d35_l2 = true := checkDesubChildren_cons_of d38_ok d35_l3_ok
private def d39 : DesubTree := (DG 3 0)
private theorem d39_ok : checkDesubTree certSigmaS1Tbl lst_1825 ((A0.setP 0 2).setS 2 1) d39 = true := rfl
private def d35_l1 : List DesubTree := d39 :: d35_l2
private theorem d35_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1825 (A0.setP 0 2) 2 T 1 d35_l1 = true := checkDesubChildren_cons_of d39_ok d35_l2_ok
private def d40 : DesubTree := (DG 3 0)
private theorem d40_ok : checkDesubTree certSigmaS1Tbl lst_1825 ((A0.setP 0 2).setS 2 0) d40 = true := rfl
private def d35_l0 : List DesubTree := d40 :: d35_l1
private theorem d35_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1825 (A0.setP 0 2) 2 T 0 d35_l0 = true := checkDesubChildren_cons_of d40_ok d35_l1_ok
private def d35 : DesubTree := BS 2 d35_l0
private theorem d35_ok : checkDesubTree certSigmaS1Tbl lst_1825 (A0.setP 0 2) d35 = true := checkDesubTree_branchS_of rfl d35_l0_ok
private def d34_l2 : List DesubTree := d35 :: d34_tl
private theorem d34_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1825 A0 0 F 2 d34_l2 = true := checkDesubChildren_cons_of d35_ok d34_tl_ok
private def d41 : DesubTree := (DR 0)
private theorem d41_ok : checkDesubTree certSigmaS1Tbl lst_1825 (A0.setP 0 1) d41 = true := rfl
private def d34_l1 : List DesubTree := d41 :: d34_l2
private theorem d34_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1825 A0 0 F 1 d34_l1 = true := checkDesubChildren_cons_of d41_ok d34_l2_ok
private def d42 : DesubTree := (DR 0)
private theorem d42_ok : checkDesubTree certSigmaS1Tbl lst_1825 (A0.setP 0 0) d42 = true := rfl
private def d34_l0 : List DesubTree := d42 :: d34_l1
private theorem d34_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1825 A0 0 F 0 d34_l0 = true := checkDesubChildren_cons_of d42_ok d34_l1_ok
private def d34 : DesubTree := BP 0 d34_l0
private theorem d34_ok : checkDesubTree certSigmaS1Tbl lst_1825 A0 d34 = true := checkDesubTree_branchP_of rfl d34_l0_ok
private def t43 : ShortTree := (SN none (SN (some (HS (SW 1821 1 0 0 0 [6,4,5,0,2,3,1]))) (PL 7 2) (SN (some (DF 5)) (PL 3 1) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 8)) PF (SN (some (DF 5)) (PL 8 1) (PL 7 2))) PF) PF))) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 5)) (PL 7 2) (PL 5 0)) (PL 5 0))) (PL 3 1)) (PL 3 1)))
private theorem t43_ok : checkShortTree certSigmaS1Tbl st_1825 2 T [] t43 = true := rfl
private theorem st_1825_ok : ∃ st mv, certSigmaS1Tbl.get 1825 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1825) (mv := MF 2 T (LD d34) t43) rfl (checkSigmaMove_freeze_of rfl d34_ok t43_ok)

private def sl6 : List SigmaMove := [
  (MF 2 T (LD (BS 0 [(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DR 5),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 5)) (PL 7 2) (PL 5 0)) (PL 5 0)))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS1Tbl 1826 sl6 = true := rfl

private def st_1827 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [F,T,F,F,T,F,T]),(SF [2] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,F,T]] [] [T])] 1)
private def t44 : ShortTree := (SN none (PL 5 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 5)) (PL 8 1) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SL (HS (SW 1828 1 0 0 0 [4,6,0,5,2,1,3]))) (PL 7 2))) PF) PF)) PF) PF))) (PL 3 1)) (PL 3 1)))
private theorem t44_ok : checkShortTree certSigmaS1Tbl st_1827 2 T [] t44 = true := rfl
private theorem st_1827_ok : ∃ st mv, certSigmaS1Tbl.get 1827 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1827) (mv := MF 2 T (LS (SW 2117 0 2 1 0 [0,1,3,2,5,6,8,7,4])) t44) rfl (checkSigmaMove_freeze_of rfl rfl t44_ok)

private def sl7 : List SigmaMove := [
  (MF 1 F (LS (SW 2118 1 0 0 0 [2,3,5,6,4,0,1])) (SN none (SN (some (DF 2)) (PR 2 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 3 0) (PR 2 0))) PF) (PR 2 0))) (PR 2 0))),
  (MF 2 T (LD (BS 0 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 5),(DG 3 1),(DG 3 1),(DR 5)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 5)) (PL 7 2) (PL 5 0)) (PL 5 0)))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS1Tbl 1828 sl7 = true := rfl

private def sl8 : List SigmaMove := [
  (MF 2 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 5),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PL 8 1) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 5)) (SN (some (DF 5)) (PL 7 2) (PL 5 0)) (PL 5 0))) (PL 3 1)) (PL 3 1))))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS1Tbl 1830 sl8 = true := rfl

private def sl9 : List SigmaMove := [
  (MF 2 T (LD (BS 0 [(DL 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DR 5),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 5)) (PL 7 2) (PL 5 0)) (PL 5 0))),
  (MF 2 T (LD (BS 0 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 5),(DG 3 1),(DG 3 1),(DR 5)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 5)) (PL 7 2) (PL 5 0)) (PL 5 0)))
]
private theorem sl9_ok : checkSigmaMoveSlice certSigmaS1Tbl 1831 sl9 = true := rfl

private def st_1833 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T] [F,T,F,F,T,T,F,F,T,F,F,T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] [T])] 1)
private def t45 : ShortTree := (SN none (SN (some (HS (SW 1822 0 2 0 0 [1,0,2,3,4,5,6]))) (PL 1 0) (SN (some (DF 1)) (PL 1 0) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 1)) PF (SN (some (DF 1)) (SN (some (DF 2)) (PL 1 0) (PL 2 2)) (PL 2 2))) PF) PF))) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 1)) PF (SN (some (DF 1)) (SN (some (DF 1)) (PL 2 2) (PL 1 0)) (PL 1 0))) (PL 1 0)) (PL 1 0)))
private theorem t45_ok : checkShortTree certSigmaS1Tbl st_1833 1 T [] t45 = true := rfl
private theorem st_1833_ok : ∃ st mv, certSigmaS1Tbl.get 1833 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1833) (mv := MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DL 1),(DL 1),(DL 1),(DL 1),(DG 2 1),(DL 1),(DL 1),(DG 2 1),(DL 1),(DL 1),(DL 1)]),(DR 0)])) t45) rfl (checkSigmaMove_freeze_of rfl rfl t45_ok)

private def sl10 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (SN (some (DF 1)) (PR 0 0) (PR 1 1)) (PR 0 0)))
]
private theorem sl10_ok : checkSigmaMoveSlice certSigmaS1Tbl 1834 sl10 = true := rfl

private def st_1835 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [F,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T])] 1)
private def t46 : ShortTree := (SN none (SN (some (DF 5)) (PR 5 0) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (HS (SW 1828 1 0 0 0 [6,4,5,0,2,3,1]))) (PR 5 0) (SN (some (DF 3)) (SN (some (DF 5)) (PR 3 2) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (DF 5)) PF (SN (some (DF 3)) (SL (DF 3)) PF)) PF) PF)) PF))) PF) (PR 3 2))) (PR 5 0))
private theorem t46_ok : checkShortTree certSigmaS1Tbl st_1835 2 F [] t46 = true := rfl
private theorem st_1835_ok : ∃ st mv, certSigmaS1Tbl.get 1835 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1835) (mv := MF 2 F (LS (SW 2119 0 2 1 0 [0,1,3,2,5,6,8,7,4])) t46) rfl (checkSigmaMove_freeze_of rfl rfl t46_ok)

private def st_1836 : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,3,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,3,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,3,2] [[T],[T]] [] [T])] 3)
private def h49 : HereWit := (HS (SW 1051 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h49_ok : checkHereWit certSigmaS1Tbl st_1836 2 [F] h49 = true := rfl
private def h51 : HereWit := (HS (SW 1052 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h51_ok : checkHereWit certSigmaS1Tbl st_1836 2 [F,F] h51 = true := rfl
private def t52 : ShortTree := PF
private theorem t52_ok : checkShortTree certSigmaS1Tbl st_1836 2 T [F,F,F] t52 = true := rfl
private def h54 : HereWit := (HS (SW 1053 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h54_ok : checkHereWit certSigmaS1Tbl st_1836 2 [F,F,T] h54 = true := rfl
private def h56 : HereWit := (HS (SW 1054 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h56_ok : checkHereWit certSigmaS1Tbl st_1836 2 [F,F,T,F] h56 = true := rfl
private def h58 : HereWit := (HS (SW 1055 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h58_ok : checkHereWit certSigmaS1Tbl st_1836 2 [F,F,T,F,F] h58 = true := rfl
private def t59 : ShortTree := PF
private theorem t59_ok : checkShortTree certSigmaS1Tbl st_1836 2 T [F,F,T,F,F,F] t59 = true := rfl
private def h61 : HereWit := (HS (SW 1056 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h61_ok : checkHereWit certSigmaS1Tbl st_1836 2 [F,F,T,F,F,T] h61 = true := rfl
private def t62 : ShortTree := (SN (some (HS (SW 1057 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (HS (SW 1058 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1059 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SL (HS (SW 1060 0 1 3 0 [6,1,0,2,7,3,4,5,8])))) PF) PF)))
private theorem t62_ok : checkShortTree certSigmaS1Tbl st_1836 2 T [F,F,T,F,F,T,F] t62 = true := rfl
private def t63 : ShortTree := (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1061 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SL (HS (SW 1062 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF) PF)) PF) PF)
private theorem t63_ok : checkShortTree certSigmaS1Tbl st_1836 2 T [F,F,T,F,F,T,T] t63 = true := rfl
private def t60 : ShortTree := SN (some h61) t62 t63
private theorem t60_ok : checkShortTree certSigmaS1Tbl st_1836 2 T [F,F,T,F,F,T] t60 = true := checkShortTree_node_of h61_ok t62_ok t63_ok
private def t57 : ShortTree := SN (some h58) t59 t60
private theorem t57_ok : checkShortTree certSigmaS1Tbl st_1836 2 T [F,F,T,F,F] t57 = true := checkShortTree_node_of h58_ok t59_ok t60_ok
private def h65 : HereWit := (HS (SW 1063 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h65_ok : checkHereWit certSigmaS1Tbl st_1836 2 [F,F,T,F,T] h65 = true := rfl
private def t66 : ShortTree := PF
private theorem t66_ok : checkShortTree certSigmaS1Tbl st_1836 2 T [F,F,T,F,T,F] t66 = true := rfl
private def t67 : ShortTree := (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1064 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (HS (SW 1065 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 1066 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (HS (SW 1067 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SL (DF 1)))) (SN (some (DF 1)) (SN (some (DF 1)) (SL (HS (SW 1068 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF) PF))) PF) PF)
private theorem t67_ok : checkShortTree certSigmaS1Tbl st_1836 2 T [F,F,T,F,T,T] t67 = true := rfl
private def t64 : ShortTree := SN (some h65) t66 t67
private theorem t64_ok : checkShortTree certSigmaS1Tbl st_1836 2 T [F,F,T,F,T] t64 = true := checkShortTree_node_of h65_ok t66_ok t67_ok
private def t55 : ShortTree := SN (some h56) t57 t64
private theorem t55_ok : checkShortTree certSigmaS1Tbl st_1836 2 T [F,F,T,F] t55 = true := checkShortTree_node_of h56_ok t57_ok t64_ok
private def t68 : ShortTree := (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1069 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1070 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (HS (SW 1071 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 1072 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SL (HS (SW 1073 0 1 3 0 [6,1,0,2,7,3,4,5,8])))) (SN (some (DF 1)) (SL (DF 1)) PF))) PF) PF)) PF) PF)
private theorem t68_ok : checkShortTree certSigmaS1Tbl st_1836 2 T [F,F,T,T] t68 = true := rfl
private def t53 : ShortTree := SN (some h54) t55 t68
private theorem t53_ok : checkShortTree certSigmaS1Tbl st_1836 2 T [F,F,T] t53 = true := checkShortTree_node_of h54_ok t55_ok t68_ok
private def t50 : ShortTree := SN (some h51) t52 t53
private theorem t50_ok : checkShortTree certSigmaS1Tbl st_1836 2 T [F,F] t50 = true := checkShortTree_node_of h51_ok t52_ok t53_ok
private def h70 : HereWit := (HS (SW 1074 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h70_ok : checkHereWit certSigmaS1Tbl st_1836 2 [F,T] h70 = true := rfl
private def t71 : ShortTree := (PL 1 1)
private theorem t71_ok : checkShortTree certSigmaS1Tbl st_1836 2 T [F,T,F] t71 = true := rfl
private def h73 : HereWit := (DF 1)
private theorem h73_ok : checkHereWit certSigmaS1Tbl st_1836 2 [F,T,T] h73 = true := rfl
private def h75 : HereWit := (DF 1)
private theorem h75_ok : checkHereWit certSigmaS1Tbl st_1836 2 [F,T,T,F] h75 = true := rfl
private def h77 : HereWit := (HS (SW 1075 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h77_ok : checkHereWit certSigmaS1Tbl st_1836 2 [F,T,T,F,F] h77 = true := rfl
private def t78 : ShortTree := PF
private theorem t78_ok : checkShortTree certSigmaS1Tbl st_1836 2 T [F,T,T,F,F,F] t78 = true := rfl
private def h80 : HereWit := (HS (SW 1076 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h80_ok : checkHereWit certSigmaS1Tbl st_1836 2 [F,T,T,F,F,T] h80 = true := rfl
private def t81 : ShortTree := (SN (some (HS (SW 1077 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (PL 1 1) (SN (some (HS (SW 1078 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1079 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SL (HS (SW 1080 0 1 3 0 [6,1,0,2,7,3,4,5,8])))) PF) PF)))
private theorem t81_ok : checkShortTree certSigmaS1Tbl st_1836 2 T [F,T,T,F,F,T,F] t81 = true := rfl
private def t82 : ShortTree := (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1081 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SL (HS (SW 1082 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF) PF)) PF) PF)
private theorem t82_ok : checkShortTree certSigmaS1Tbl st_1836 2 T [F,T,T,F,F,T,T] t82 = true := rfl
private def t79 : ShortTree := SN (some h80) t81 t82
private theorem t79_ok : checkShortTree certSigmaS1Tbl st_1836 2 T [F,T,T,F,F,T] t79 = true := checkShortTree_node_of h80_ok t81_ok t82_ok
private def t76 : ShortTree := SN (some h77) t78 t79
private theorem t76_ok : checkShortTree certSigmaS1Tbl st_1836 2 T [F,T,T,F,F] t76 = true := checkShortTree_node_of h77_ok t78_ok t79_ok
private def t83 : ShortTree := PF
private theorem t83_ok : checkShortTree certSigmaS1Tbl st_1836 2 T [F,T,T,F,T] t83 = true := rfl
private def t74 : ShortTree := SN (some h75) t76 t83
private theorem t74_ok : checkShortTree certSigmaS1Tbl st_1836 2 T [F,T,T,F] t74 = true := checkShortTree_node_of h75_ok t76_ok t83_ok
private def t84 : ShortTree := PF
private theorem t84_ok : checkShortTree certSigmaS1Tbl st_1836 2 T [F,T,T,T] t84 = true := rfl
private def t72 : ShortTree := SN (some h73) t74 t84
private theorem t72_ok : checkShortTree certSigmaS1Tbl st_1836 2 T [F,T,T] t72 = true := checkShortTree_node_of h73_ok t74_ok t84_ok
private def t69 : ShortTree := SN (some h70) t71 t72
private theorem t69_ok : checkShortTree certSigmaS1Tbl st_1836 2 T [F,T] t69 = true := checkShortTree_node_of h70_ok t71_ok t72_ok
private def t48 : ShortTree := SN (some h49) t50 t69
private theorem t48_ok : checkShortTree certSigmaS1Tbl st_1836 2 T [F] t48 = true := checkShortTree_node_of h49_ok t50_ok t69_ok
private def h86 : HereWit := (DF 1)
private theorem h86_ok : checkHereWit certSigmaS1Tbl st_1836 2 [T] h86 = true := rfl
private def h88 : HereWit := (DF 1)
private theorem h88_ok : checkHereWit certSigmaS1Tbl st_1836 2 [T,F] h88 = true := rfl
private def h90 : HereWit := (HS (SW 1083 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h90_ok : checkHereWit certSigmaS1Tbl st_1836 2 [T,F,F] h90 = true := rfl
private def t91 : ShortTree := PF
private theorem t91_ok : checkShortTree certSigmaS1Tbl st_1836 2 T [T,F,F,F] t91 = true := rfl
private def h93 : HereWit := (HS (SW 1084 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h93_ok : checkHereWit certSigmaS1Tbl st_1836 2 [T,F,F,T] h93 = true := rfl
private def h95 : HereWit := (HS (SW 1085 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h95_ok : checkHereWit certSigmaS1Tbl st_1836 2 [T,F,F,T,F] h95 = true := rfl
private def h97 : HereWit := (HS (SW 1086 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h97_ok : checkHereWit certSigmaS1Tbl st_1836 2 [T,F,F,T,F,F] h97 = true := rfl
private def t98 : ShortTree := PF
private theorem t98_ok : checkShortTree certSigmaS1Tbl st_1836 2 T [T,F,F,T,F,F,F] t98 = true := rfl
private def t99 : ShortTree := (SN (some (HS (SW 1087 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 1088 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (HS (SW 1089 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SL (HS (SW 1090 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF) PF))) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1091 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (DF 1)) (SL (DF 1)) PF)) PF) PF))
private theorem t99_ok : checkShortTree certSigmaS1Tbl st_1836 2 T [T,F,F,T,F,F,T] t99 = true := rfl
private def t96 : ShortTree := SN (some h97) t98 t99
private theorem t96_ok : checkShortTree certSigmaS1Tbl st_1836 2 T [T,F,F,T,F,F] t96 = true := checkShortTree_node_of h97_ok t98_ok t99_ok
private def t100 : ShortTree := (SN (some (HS (SW 1092 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1093 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (HS (SW 1094 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (PL 1 1) (SN (some (DF 1)) (SL (DF 1)) PF))) PF) PF))
private theorem t100_ok : checkShortTree certSigmaS1Tbl st_1836 2 T [T,F,F,T,F,T] t100 = true := rfl
private def t94 : ShortTree := SN (some h95) t96 t100
private theorem t94_ok : checkShortTree certSigmaS1Tbl st_1836 2 T [T,F,F,T,F] t94 = true := checkShortTree_node_of h95_ok t96_ok t100_ok
private def t101 : ShortTree := (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1095 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1096 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (HS (SW 1097 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SL (HS (SW 1098 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SL (DF 1)))) PF) PF)) PF) PF)
private theorem t101_ok : checkShortTree certSigmaS1Tbl st_1836 2 T [T,F,F,T,T] t101 = true := rfl
private def t92 : ShortTree := SN (some h93) t94 t101
private theorem t92_ok : checkShortTree certSigmaS1Tbl st_1836 2 T [T,F,F,T] t92 = true := checkShortTree_node_of h93_ok t94_ok t101_ok
private def t89 : ShortTree := SN (some h90) t91 t92
private theorem t89_ok : checkShortTree certSigmaS1Tbl st_1836 2 T [T,F,F] t89 = true := checkShortTree_node_of h90_ok t91_ok t92_ok
private def t102 : ShortTree := (PL 1 1)
private theorem t102_ok : checkShortTree certSigmaS1Tbl st_1836 2 T [T,F,T] t102 = true := rfl
private def t87 : ShortTree := SN (some h88) t89 t102
private theorem t87_ok : checkShortTree certSigmaS1Tbl st_1836 2 T [T,F] t87 = true := checkShortTree_node_of h88_ok t89_ok t102_ok
private def t103 : ShortTree := (PL 1 1)
private theorem t103_ok : checkShortTree certSigmaS1Tbl st_1836 2 T [T,T] t103 = true := rfl
private def t85 : ShortTree := SN (some h86) t87 t103
private theorem t85_ok : checkShortTree certSigmaS1Tbl st_1836 2 T [T] t85 = true := checkShortTree_node_of h86_ok t87_ok t103_ok
private def t47 : ShortTree := SN none t48 t85
private theorem t47_ok : checkShortTree certSigmaS1Tbl st_1836 2 T [] t47 = true := checkShortTree_node_of rfl t48_ok t85_ok
private theorem st_1836_ok : ∃ st mv, certSigmaS1Tbl.get 1836 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1836) (mv := MF 2 T (LS (SW 2120 0 1 2 3 [0,1,2,3,4,5,6,7,8])) t47) rfl (checkSigmaMove_freeze_of rfl rfl t47_ok)

private def st_1837 : SState := (SS [(SF [0] [] [F,T] [T,F,T]),(SF [0,0] [[T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T] [T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T] [T,F,T])] 1)
private def t105 : ShortTree := (PL 6 1)
private theorem t105_ok : checkShortTree certSigmaS1Tbl st_1837 1 T [F] t105 = true := rfl
private def h107 : HereWit := (DF 2)
private theorem h107_ok : checkHereWit certSigmaS1Tbl st_1837 1 [T] h107 = true := rfl
private def h109 : HereWit := (DF 2)
private theorem h109_ok : checkHereWit certSigmaS1Tbl st_1837 1 [T,F] h109 = true := rfl
private def h111 : HereWit := (HS (SW 1838 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h111_ok : checkHereWit certSigmaS1Tbl st_1837 1 [T,F,F] h111 = true := rfl
private def t112 : ShortTree := PF
private theorem t112_ok : checkShortTree certSigmaS1Tbl st_1837 1 T [T,F,F,F] t112 = true := rfl
private def h114 : HereWit := (DF 4)
private theorem h114_ok : checkHereWit certSigmaS1Tbl st_1837 1 [T,F,F,T] h114 = true := rfl
private def t115 : ShortTree := (SN (some (DF 4)) (PL 6 1) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 2 1) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)))
private theorem t115_ok : checkShortTree certSigmaS1Tbl st_1837 1 T [T,F,F,T,F] t115 = true := rfl
private def t116 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1839 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 2)))) PF) PF)) PF) PF)
private theorem t116_ok : checkShortTree certSigmaS1Tbl st_1837 1 T [T,F,F,T,T] t116 = true := rfl
private def t113 : ShortTree := SN (some h114) t115 t116
private theorem t113_ok : checkShortTree certSigmaS1Tbl st_1837 1 T [T,F,F,T] t113 = true := checkShortTree_node_of h114_ok t115_ok t116_ok
private def t110 : ShortTree := SN (some h111) t112 t113
private theorem t110_ok : checkShortTree certSigmaS1Tbl st_1837 1 T [T,F,F] t110 = true := checkShortTree_node_of h111_ok t112_ok t113_ok
private def t117 : ShortTree := (PL 2 1)
private theorem t117_ok : checkShortTree certSigmaS1Tbl st_1837 1 T [T,F,T] t117 = true := rfl
private def t108 : ShortTree := SN (some h109) t110 t117
private theorem t108_ok : checkShortTree certSigmaS1Tbl st_1837 1 T [T,F] t108 = true := checkShortTree_node_of h109_ok t110_ok t117_ok
private def t118 : ShortTree := (PL 2 1)
private theorem t118_ok : checkShortTree certSigmaS1Tbl st_1837 1 T [T,T] t118 = true := rfl
private def t106 : ShortTree := SN (some h107) t108 t118
private theorem t106_ok : checkShortTree certSigmaS1Tbl st_1837 1 T [T] t106 = true := checkShortTree_node_of h107_ok t108_ok t118_ok
private def t104 : ShortTree := SN none t105 t106
private theorem t104_ok : checkShortTree certSigmaS1Tbl st_1837 1 T [] t104 = true := checkShortTree_node_of rfl t105_ok t106_ok
private theorem st_1837_ok : ∃ st mv, certSigmaS1Tbl.get 1837 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1837) (mv := MF 1 T (LD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 1 [(DR 4),(DR 4),(DG 6 0),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 2 0),(DG 2 0),(BP 1 [(DR 4),(DR 4),(DG 6 0),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t104) rfl (checkSigmaMove_freeze_of rfl rfl t104_ok)

private def sl11 : List SigmaMove := [
  (MF 0 T (LD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DL 1),(DG 2 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PL 2 1) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 2 1) (PL 1 0)) (PL 1 0))) (PL 0 0)) (PL 0 0)))),
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (SN (some (DF 0)) (PR 1 0) (PR 0 0)) (PR 0 0)))
]
private theorem sl11_ok : checkSigmaMoveSlice certSigmaS1Tbl 1838 sl11 = true := rfl

private def st_1840 : SState := (SS [(SF [0] [] [F,F,T] [T,F,F,T]),(SF [0,0] [[T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T] [T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T] [T,F,F,T])] 1)
private def lst_1840 : SState := ⟨st_1840.frags, setBit4 st_1840.lmask 1⟩
private def d119_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0)]
private theorem d119_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1840 A0 0 T 1 d119_tl = true := rfl
private def d120_tl : List DesubTree := [(DG 2 1),(DG 2 1),(BS 1 [(DG 6 0),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 4),(DL 4),(DL 4)])]
private theorem d120_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1840 (A0.setS 0 0) 1 F 6 d120_tl = true := rfl
private def d121 : DesubTree := (BS 1 [(DG 6 0),(DL 4),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 4),(DL 4),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 4),(DL 4),(DL 4)])
private theorem d121_ok : checkDesubTree certSigmaS1Tbl lst_1840 ((A0.setS 0 0).setP 1 5) d121 = true := rfl
private def d120_l5 : List DesubTree := d121 :: d120_tl
private theorem d120_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1840 (A0.setS 0 0) 1 F 5 d120_l5 = true := checkDesubChildren_cons_of d121_ok d120_tl_ok
private def d122 : DesubTree := (DG 2 1)
private theorem d122_ok : checkDesubTree certSigmaS1Tbl lst_1840 ((A0.setS 0 0).setP 1 4) d122 = true := rfl
private def d120_l4 : List DesubTree := d122 :: d120_l5
private theorem d120_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1840 (A0.setS 0 0) 1 F 4 d120_l4 = true := checkDesubChildren_cons_of d122_ok d120_l5_ok
private def d123 : DesubTree := (DG 2 1)
private theorem d123_ok : checkDesubTree certSigmaS1Tbl lst_1840 ((A0.setS 0 0).setP 1 3) d123 = true := rfl
private def d120_l3 : List DesubTree := d123 :: d120_l4
private theorem d120_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1840 (A0.setS 0 0) 1 F 3 d120_l3 = true := checkDesubChildren_cons_of d123_ok d120_l4_ok
private def d124 : DesubTree := (DG 2 1)
private theorem d124_ok : checkDesubTree certSigmaS1Tbl lst_1840 ((A0.setS 0 0).setP 1 2) d124 = true := rfl
private def d120_l2 : List DesubTree := d124 :: d120_l3
private theorem d120_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1840 (A0.setS 0 0) 1 F 2 d120_l2 = true := checkDesubChildren_cons_of d124_ok d120_l3_ok
private def d125 : DesubTree := (DG 2 1)
private theorem d125_ok : checkDesubTree certSigmaS1Tbl lst_1840 ((A0.setS 0 0).setP 1 1) d125 = true := rfl
private def d120_l1 : List DesubTree := d125 :: d120_l2
private theorem d120_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1840 (A0.setS 0 0) 1 F 1 d120_l1 = true := checkDesubChildren_cons_of d125_ok d120_l2_ok
private def d126 : DesubTree := (DG 2 1)
private theorem d126_ok : checkDesubTree certSigmaS1Tbl lst_1840 ((A0.setS 0 0).setP 1 0) d126 = true := rfl
private def d120_l0 : List DesubTree := d126 :: d120_l1
private theorem d120_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1840 (A0.setS 0 0) 1 F 0 d120_l0 = true := checkDesubChildren_cons_of d126_ok d120_l1_ok
private def d120 : DesubTree := BP 1 d120_l0
private theorem d120_ok : checkDesubTree certSigmaS1Tbl lst_1840 (A0.setS 0 0) d120 = true := checkDesubTree_branchP_of rfl d120_l0_ok
private def d119_l0 : List DesubTree := d120 :: d119_tl
private theorem d119_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1840 A0 0 T 0 d119_l0 = true := checkDesubChildren_cons_of d120_ok d119_tl_ok
private def d119 : DesubTree := BS 0 d119_l0
private theorem d119_ok : checkDesubTree certSigmaS1Tbl lst_1840 A0 d119 = true := checkDesubTree_branchS_of rfl d119_l0_ok
private def h129 : HereWit := (DF 4)
private theorem h129_ok : checkHereWit certSigmaS1Tbl st_1840 1 [F] h129 = true := rfl
private def h131 : HereWit := (DF 4)
private theorem h131_ok : checkHereWit certSigmaS1Tbl st_1840 1 [F,F] h131 = true := rfl
private def t132 : ShortTree := PF
private theorem t132_ok : checkShortTree certSigmaS1Tbl st_1840 1 F [F,F,F] t132 = true := rfl
private def h134 : HereWit := (HS (SW 1841 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h134_ok : checkHereWit certSigmaS1Tbl st_1840 1 [T,F,F] h134 = true := rfl
private def t135 : ShortTree := (PR 4 0)
private theorem t135_ok : checkShortTree certSigmaS1Tbl st_1840 1 F [F,T,F,F] t135 = true := rfl
private def t136 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 6)) PF (SN (some (DF 2)) (SL (DF 2)) PF))) PF) (SN (some (DF 2)) (SN (some (HS (SW 1842 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 6)) PF) PF)) PF))) (PR 4 0)) PF)
private theorem t136_ok : checkShortTree certSigmaS1Tbl st_1840 1 F [T,T,F,F] t136 = true := rfl
private def t133 : ShortTree := SN (some h134) t135 t136
private theorem t133_ok : checkShortTree certSigmaS1Tbl st_1840 1 F [T,F,F] t133 = true := checkShortTree_node_of h134_ok t135_ok t136_ok
private def t130 : ShortTree := SN (some h131) t132 t133
private theorem t130_ok : checkShortTree certSigmaS1Tbl st_1840 1 F [F,F] t130 = true := checkShortTree_node_of h131_ok t132_ok t133_ok
private def t137 : ShortTree := (PR 4 0)
private theorem t137_ok : checkShortTree certSigmaS1Tbl st_1840 1 F [T,F] t137 = true := rfl
private def t128 : ShortTree := SN (some h129) t130 t137
private theorem t128_ok : checkShortTree certSigmaS1Tbl st_1840 1 F [F] t128 = true := checkShortTree_node_of h129_ok t130_ok t137_ok
private def h139 : HereWit := (DF 2)
private theorem h139_ok : checkHereWit certSigmaS1Tbl st_1840 1 [T] h139 = true := rfl
private def h141 : HereWit := (HS (SW 1843 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h141_ok : checkHereWit certSigmaS1Tbl st_1840 1 [F,T] h141 = true := rfl
private def h143 : HereWit := (HS (SW 1844 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h143_ok : checkHereWit certSigmaS1Tbl st_1840 1 [F,F,T] h143 = true := rfl
private def t144 : ShortTree := PF
private theorem t144_ok : checkShortTree certSigmaS1Tbl st_1840 1 F [F,F,F,T] t144 = true := rfl
private def h146 : HereWit := (DF 4)
private theorem h146_ok : checkHereWit certSigmaS1Tbl st_1840 1 [T,F,F,T] h146 = true := rfl
private def t147 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 6)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 2 2) (SL (DF 2)))) PF) PF))) PF)
private theorem t147_ok : checkShortTree certSigmaS1Tbl st_1840 1 F [F,T,F,F,T] t147 = true := rfl
private def t148 : ShortTree := (SN (some (DF 2)) (SN (some (DF 6)) (PR 2 2) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1845 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 4)) (SN (some (DF 2)) (SL (DF 4)) PF) (SN (some (DF 2)) (SL (DF 6)) PF))) PF) PF)) PF)
private theorem t148_ok : checkShortTree certSigmaS1Tbl st_1840 1 F [T,T,F,F,T] t148 = true := rfl
private def t145 : ShortTree := SN (some h146) t147 t148
private theorem t145_ok : checkShortTree certSigmaS1Tbl st_1840 1 F [T,F,F,T] t145 = true := checkShortTree_node_of h146_ok t147_ok t148_ok
private def t142 : ShortTree := SN (some h143) t144 t145
private theorem t142_ok : checkShortTree certSigmaS1Tbl st_1840 1 F [F,F,T] t142 = true := checkShortTree_node_of h143_ok t144_ok t145_ok
private def t149 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 6)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 6)) PF) PF))) PF) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SL (DF 2))) PF) PF)) PF))) PF) PF)
private theorem t149_ok : checkShortTree certSigmaS1Tbl st_1840 1 F [T,F,T] t149 = true := rfl
private def t140 : ShortTree := SN (some h141) t142 t149
private theorem t140_ok : checkShortTree certSigmaS1Tbl st_1840 1 F [F,T] t140 = true := checkShortTree_node_of h141_ok t142_ok t149_ok
private def t150 : ShortTree := (PR 2 2)
private theorem t150_ok : checkShortTree certSigmaS1Tbl st_1840 1 F [T,T] t150 = true := rfl
private def t138 : ShortTree := SN (some h139) t140 t150
private theorem t138_ok : checkShortTree certSigmaS1Tbl st_1840 1 F [T] t138 = true := checkShortTree_node_of h139_ok t140_ok t150_ok
private def t127 : ShortTree := SN none t128 t138
private theorem t127_ok : checkShortTree certSigmaS1Tbl st_1840 1 F [] t127 = true := checkShortTree_node_of rfl t128_ok t138_ok
private theorem st_1840_ok : ∃ st mv, certSigmaS1Tbl.get 1840 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1840) (mv := MF 1 F (LD d119) t127) rfl (checkSigmaMove_freeze_of rfl d119_ok t127_ok)

private def sl12 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0))),
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0)))
]
private theorem sl12_ok : checkSigmaMoveSlice certSigmaS1Tbl 1841 sl12 = true := rfl

private def sl13 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0))),
  (MF 0 T (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 1 0)) (PL 1 0)))
]
private theorem sl13_ok : checkSigmaMoveSlice certSigmaS1Tbl 1843 sl13 = true := rfl

private def sl14 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 1 0)) (PL 1 0)))
]
private theorem sl14_ok : checkSigmaMoveSlice certSigmaS1Tbl 1845 sl14 = true := rfl

private def st_1846 : SState := (SS [(SF [0] [] [F,F,T,T] [T,F,F,T,T]),(SF [0,0] [[T,F,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,T] [T,F,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,T] [T,F,F,T,T])] 1)
private def h153 : HereWit := (DF 4)
private theorem h153_ok : checkHereWit certSigmaS1Tbl st_1846 1 [F] h153 = true := rfl
private def h155 : HereWit := (HS (SW 1844 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h155_ok : checkHereWit certSigmaS1Tbl st_1846 1 [F,F] h155 = true := rfl
private def t156 : ShortTree := PF
private theorem t156_ok : checkShortTree certSigmaS1Tbl st_1846 1 T [F,F,F] t156 = true := rfl
private def t157 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 6)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 4)) PF) PF)) PF) PF))) (PL 4 0)) (PL 4 0))
private theorem t157_ok : checkShortTree certSigmaS1Tbl st_1846 1 T [F,F,T] t157 = true := rfl
private def t154 : ShortTree := SN (some h155) t156 t157
private theorem t154_ok : checkShortTree certSigmaS1Tbl st_1846 1 T [F,F] t154 = true := checkShortTree_node_of h155_ok t156_ok t157_ok
private def t158 : ShortTree := (PL 4 0)
private theorem t158_ok : checkShortTree certSigmaS1Tbl st_1846 1 T [F,T] t158 = true := rfl
private def t152 : ShortTree := SN (some h153) t154 t158
private theorem t152_ok : checkShortTree certSigmaS1Tbl st_1846 1 T [F] t152 = true := checkShortTree_node_of h153_ok t154_ok t158_ok
private def t159 : ShortTree := (PL 4 0)
private theorem t159_ok : checkShortTree certSigmaS1Tbl st_1846 1 T [T] t159 = true := rfl
private def t151 : ShortTree := SN none t152 t159
private theorem t151_ok : checkShortTree certSigmaS1Tbl st_1846 1 T [] t151 = true := checkShortTree_node_of rfl t152_ok t159_ok
private theorem st_1846_ok : ∃ st mv, certSigmaS1Tbl.get 1846 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1846) (mv := MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t151) rfl (checkSigmaMove_freeze_of rfl rfl t151_ok)

private def st_1847 : SState := (SS [(SF [0] [] [F,F,T,F,T] [T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T] [T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,T] [T,F,F,T,F,T])] 1)
private def t161 : ShortTree := (PL 4 0)
private theorem t161_ok : checkShortTree certSigmaS1Tbl st_1847 1 T [F] t161 = true := rfl
private def h163 : HereWit := (DF 2)
private theorem h163_ok : checkHereWit certSigmaS1Tbl st_1847 1 [T] h163 = true := rfl
private def h165 : HereWit := (DF 2)
private theorem h165_ok : checkHereWit certSigmaS1Tbl st_1847 1 [T,F] h165 = true := rfl
private def h167 : HereWit := (DF 4)
private theorem h167_ok : checkHereWit certSigmaS1Tbl st_1847 1 [T,F,F] h167 = true := rfl
private def t168 : ShortTree := PF
private theorem t168_ok : checkShortTree certSigmaS1Tbl st_1847 1 T [T,F,F,F] t168 = true := rfl
private def h170 : HereWit := (DF 4)
private theorem h170_ok : checkHereWit certSigmaS1Tbl st_1847 1 [T,F,F,T] h170 = true := rfl
private def t171 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 2 1) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)))
private theorem t171_ok : checkShortTree certSigmaS1Tbl st_1847 1 T [T,F,F,T,F] t171 = true := rfl
private def t172 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1848 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 2)))) PF) PF)) PF) PF)
private theorem t172_ok : checkShortTree certSigmaS1Tbl st_1847 1 T [T,F,F,T,T] t172 = true := rfl
private def t169 : ShortTree := SN (some h170) t171 t172
private theorem t169_ok : checkShortTree certSigmaS1Tbl st_1847 1 T [T,F,F,T] t169 = true := checkShortTree_node_of h170_ok t171_ok t172_ok
private def t166 : ShortTree := SN (some h167) t168 t169
private theorem t166_ok : checkShortTree certSigmaS1Tbl st_1847 1 T [T,F,F] t166 = true := checkShortTree_node_of h167_ok t168_ok t169_ok
private def t173 : ShortTree := (PL 2 1)
private theorem t173_ok : checkShortTree certSigmaS1Tbl st_1847 1 T [T,F,T] t173 = true := rfl
private def t164 : ShortTree := SN (some h165) t166 t173
private theorem t164_ok : checkShortTree certSigmaS1Tbl st_1847 1 T [T,F] t164 = true := checkShortTree_node_of h165_ok t166_ok t173_ok
private def t174 : ShortTree := (PL 2 1)
private theorem t174_ok : checkShortTree certSigmaS1Tbl st_1847 1 T [T,T] t174 = true := rfl
private def t162 : ShortTree := SN (some h163) t164 t174
private theorem t162_ok : checkShortTree certSigmaS1Tbl st_1847 1 T [T] t162 = true := checkShortTree_node_of h163_ok t164_ok t174_ok
private def t160 : ShortTree := SN none t161 t162
private theorem t160_ok : checkShortTree certSigmaS1Tbl st_1847 1 T [] t160 = true := checkShortTree_node_of rfl t161_ok t162_ok
private theorem st_1847_ok : ∃ st mv, certSigmaS1Tbl.get 1847 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1847) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t160) rfl (checkSigmaMove_freeze_of rfl rfl t160_ok)

private def sl15 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl15_ok : checkSigmaMoveSlice certSigmaS1Tbl 1848 sl15 = true := rfl

private def st_1849 : SState := (SS [(SF [0] [] [F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,F,T] [T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,F,T] [T,F,F,T,F,F,T])] 1)
private def t176 : ShortTree := (PR 4 0)
private theorem t176_ok : checkShortTree certSigmaS1Tbl st_1849 1 F [F] t176 = true := rfl
private def h178 : HereWit := (DF 2)
private theorem h178_ok : checkHereWit certSigmaS1Tbl st_1849 1 [T] h178 = true := rfl
private def h180 : HereWit := (DF 4)
private theorem h180_ok : checkHereWit certSigmaS1Tbl st_1849 1 [F,T] h180 = true := rfl
private def h182 : HereWit := (DF 4)
private theorem h182_ok : checkHereWit certSigmaS1Tbl st_1849 1 [F,F,T] h182 = true := rfl
private def t183 : ShortTree := PF
private theorem t183_ok : checkShortTree certSigmaS1Tbl st_1849 1 F [F,F,F,T] t183 = true := rfl
private def h185 : HereWit := (DF 4)
private theorem h185_ok : checkHereWit certSigmaS1Tbl st_1849 1 [T,F,F,T] h185 = true := rfl
private def t186 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 2 2) (SL (DF 2)))) PF) PF))) PF)
private theorem t186_ok : checkShortTree certSigmaS1Tbl st_1849 1 F [F,T,F,F,T] t186 = true := rfl
private def t187 : ShortTree := (SN (some (DF 2)) (SN (some (HS (SW 1850 0 2 0 0 [0,4,1,2,3,6,5]))) (PR 2 2) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SL (DF 4)) PF) (SN (some (DF 2)) (SL (HS (SW 1851 0 2 0 0 [0,4,1,2,3,6,5]))) PF))) PF) PF)) PF)
private theorem t187_ok : checkShortTree certSigmaS1Tbl st_1849 1 F [T,T,F,F,T] t187 = true := rfl
private def t184 : ShortTree := SN (some h185) t186 t187
private theorem t184_ok : checkShortTree certSigmaS1Tbl st_1849 1 F [T,F,F,T] t184 = true := checkShortTree_node_of h185_ok t186_ok t187_ok
private def t181 : ShortTree := SN (some h182) t183 t184
private theorem t181_ok : checkShortTree certSigmaS1Tbl st_1849 1 F [F,F,T] t181 = true := checkShortTree_node_of h182_ok t183_ok t184_ok
private def t188 : ShortTree := (PR 4 0)
private theorem t188_ok : checkShortTree certSigmaS1Tbl st_1849 1 F [T,F,T] t188 = true := rfl
private def t179 : ShortTree := SN (some h180) t181 t188
private theorem t179_ok : checkShortTree certSigmaS1Tbl st_1849 1 F [F,T] t179 = true := checkShortTree_node_of h180_ok t181_ok t188_ok
private def t189 : ShortTree := (PR 2 2)
private theorem t189_ok : checkShortTree certSigmaS1Tbl st_1849 1 F [T,T] t189 = true := rfl
private def t177 : ShortTree := SN (some h178) t179 t189
private theorem t177_ok : checkShortTree certSigmaS1Tbl st_1849 1 F [T] t177 = true := checkShortTree_node_of h178_ok t179_ok t189_ok
private def t175 : ShortTree := SN none t176 t177
private theorem t175_ok : checkShortTree certSigmaS1Tbl st_1849 1 F [] t175 = true := checkShortTree_node_of rfl t176_ok t177_ok
private theorem st_1849_ok : ∃ st mv, certSigmaS1Tbl.get 1849 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1849) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t175) rfl (checkSigmaMove_freeze_of rfl rfl t175_ok)

private def sl16 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl16_ok : checkSigmaMoveSlice certSigmaS1Tbl 1850 sl16 = true := rfl

private def sl17 : List SigmaMove := [
  (MF 1 T (LS (SW 2121 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0)))
]
private theorem sl17_ok : checkSigmaMoveSlice certSigmaS1Tbl 1852 sl17 = true := rfl

private def st_1853 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F,T] [T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,F,T,F,T] [T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,F,T,F,T] [T,F,F,T,F,F,T,F,T])] 1)
private def t191 : ShortTree := (PL 4 0)
private theorem t191_ok : checkShortTree certSigmaS1Tbl st_1853 1 T [F] t191 = true := rfl
private def h193 : HereWit := (DF 2)
private theorem h193_ok : checkHereWit certSigmaS1Tbl st_1853 1 [T] h193 = true := rfl
private def h195 : HereWit := (DF 2)
private theorem h195_ok : checkHereWit certSigmaS1Tbl st_1853 1 [T,F] h195 = true := rfl
private def h197 : HereWit := (DF 4)
private theorem h197_ok : checkHereWit certSigmaS1Tbl st_1853 1 [T,F,F] h197 = true := rfl
private def t198 : ShortTree := PF
private theorem t198_ok : checkShortTree certSigmaS1Tbl st_1853 1 T [T,F,F,F] t198 = true := rfl
private def h200 : HereWit := (DF 4)
private theorem h200_ok : checkHereWit certSigmaS1Tbl st_1853 1 [T,F,F,T] h200 = true := rfl
private def t201 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (HS (SW 1854 0 2 0 0 [0,4,1,2,3,6,5]))) (PL 2 1) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)))
private theorem t201_ok : checkShortTree certSigmaS1Tbl st_1853 1 T [T,F,F,T,F] t201 = true := rfl
private def t202 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 6)) (PL 4 0) (SL (DF 2)))) PF) PF)) PF) PF)
private theorem t202_ok : checkShortTree certSigmaS1Tbl st_1853 1 T [T,F,F,T,T] t202 = true := rfl
private def t199 : ShortTree := SN (some h200) t201 t202
private theorem t199_ok : checkShortTree certSigmaS1Tbl st_1853 1 T [T,F,F,T] t199 = true := checkShortTree_node_of h200_ok t201_ok t202_ok
private def t196 : ShortTree := SN (some h197) t198 t199
private theorem t196_ok : checkShortTree certSigmaS1Tbl st_1853 1 T [T,F,F] t196 = true := checkShortTree_node_of h197_ok t198_ok t199_ok
private def t203 : ShortTree := (PL 2 1)
private theorem t203_ok : checkShortTree certSigmaS1Tbl st_1853 1 T [T,F,T] t203 = true := rfl
private def t194 : ShortTree := SN (some h195) t196 t203
private theorem t194_ok : checkShortTree certSigmaS1Tbl st_1853 1 T [T,F] t194 = true := checkShortTree_node_of h195_ok t196_ok t203_ok
private def t204 : ShortTree := (PL 2 1)
private theorem t204_ok : checkShortTree certSigmaS1Tbl st_1853 1 T [T,T] t204 = true := rfl
private def t192 : ShortTree := SN (some h193) t194 t204
private theorem t192_ok : checkShortTree certSigmaS1Tbl st_1853 1 T [T] t192 = true := checkShortTree_node_of h193_ok t194_ok t204_ok
private def t190 : ShortTree := SN none t191 t192
private theorem t190_ok : checkShortTree certSigmaS1Tbl st_1853 1 T [] t190 = true := checkShortTree_node_of rfl t191_ok t192_ok
private theorem st_1853_ok : ∃ st mv, certSigmaS1Tbl.get 1853 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1853) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t190) rfl (checkSigmaMove_freeze_of rfl rfl t190_ok)

private def sl18 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl18_ok : checkSigmaMoveSlice certSigmaS1Tbl 1854 sl18 = true := rfl

private def st_1855 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F,T,T] [T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,F,T,F,T,T] [T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,F,T,F,T,T] [T,F,F,T,F,F,T,F,T,T])] 1)
private def t206 : ShortTree := (PR 4 0)
private theorem t206_ok : checkShortTree certSigmaS1Tbl st_1855 1 F [F] t206 = true := rfl
private def h208 : HereWit := (DF 2)
private theorem h208_ok : checkHereWit certSigmaS1Tbl st_1855 1 [T] h208 = true := rfl
private def h210 : HereWit := (DF 4)
private theorem h210_ok : checkHereWit certSigmaS1Tbl st_1855 1 [F,T] h210 = true := rfl
private def h212 : HereWit := (DF 4)
private theorem h212_ok : checkHereWit certSigmaS1Tbl st_1855 1 [F,F,T] h212 = true := rfl
private def t213 : ShortTree := PF
private theorem t213_ok : checkShortTree certSigmaS1Tbl st_1855 1 F [F,F,F,T] t213 = true := rfl
private def h215 : HereWit := (DF 4)
private theorem h215_ok : checkHereWit certSigmaS1Tbl st_1855 1 [T,F,F,T] h215 = true := rfl
private def t216 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 4)) (PR 2 2) (SL (DF 2)))) PF) PF))) PF)
private theorem t216_ok : checkShortTree certSigmaS1Tbl st_1855 1 F [F,T,F,F,T] t216 = true := rfl
private def t217 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) (PR 2 2) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1856 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 2)) (SL (DF 4)) PF))) PF) PF)) PF)
private theorem t217_ok : checkShortTree certSigmaS1Tbl st_1855 1 F [T,T,F,F,T] t217 = true := rfl
private def t214 : ShortTree := SN (some h215) t216 t217
private theorem t214_ok : checkShortTree certSigmaS1Tbl st_1855 1 F [T,F,F,T] t214 = true := checkShortTree_node_of h215_ok t216_ok t217_ok
private def t211 : ShortTree := SN (some h212) t213 t214
private theorem t211_ok : checkShortTree certSigmaS1Tbl st_1855 1 F [F,F,T] t211 = true := checkShortTree_node_of h212_ok t213_ok t214_ok
private def t218 : ShortTree := (PR 4 0)
private theorem t218_ok : checkShortTree certSigmaS1Tbl st_1855 1 F [T,F,T] t218 = true := rfl
private def t209 : ShortTree := SN (some h210) t211 t218
private theorem t209_ok : checkShortTree certSigmaS1Tbl st_1855 1 F [F,T] t209 = true := checkShortTree_node_of h210_ok t211_ok t218_ok
private def t219 : ShortTree := (PR 2 2)
private theorem t219_ok : checkShortTree certSigmaS1Tbl st_1855 1 F [T,T] t219 = true := rfl
private def t207 : ShortTree := SN (some h208) t209 t219
private theorem t207_ok : checkShortTree certSigmaS1Tbl st_1855 1 F [T] t207 = true := checkShortTree_node_of h208_ok t209_ok t219_ok
private def t205 : ShortTree := SN none t206 t207
private theorem t205_ok : checkShortTree certSigmaS1Tbl st_1855 1 F [] t205 = true := checkShortTree_node_of rfl t206_ok t207_ok
private theorem st_1855_ok : ∃ st mv, certSigmaS1Tbl.get 1855 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1855) (mv := MF 1 F (LD (BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t205) rfl (checkSigmaMove_freeze_of rfl rfl t205_ok)

private def sl19 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) (PR 0 0))))
]
private theorem sl19_ok : checkSigmaMoveSlice certSigmaS1Tbl 1856 sl19 = true := rfl

private def st_1857 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,F,T,F,T,T,F,F,T] [T,F,F,T,F,F,T,F,T,T,F,F,T])] 1)
private def t221 : ShortTree := (PR 4 0)
private theorem t221_ok : checkShortTree certSigmaS1Tbl st_1857 1 F [F] t221 = true := rfl
private def h223 : HereWit := (DF 2)
private theorem h223_ok : checkHereWit certSigmaS1Tbl st_1857 1 [T] h223 = true := rfl
private def h225 : HereWit := (DF 4)
private theorem h225_ok : checkHereWit certSigmaS1Tbl st_1857 1 [F,T] h225 = true := rfl
private def h227 : HereWit := (DF 4)
private theorem h227_ok : checkHereWit certSigmaS1Tbl st_1857 1 [F,F,T] h227 = true := rfl
private def t228 : ShortTree := PF
private theorem t228_ok : checkShortTree certSigmaS1Tbl st_1857 1 F [F,F,F,T] t228 = true := rfl
private def h230 : HereWit := (DF 4)
private theorem h230_ok : checkHereWit certSigmaS1Tbl st_1857 1 [T,F,F,T] h230 = true := rfl
private def t231 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 6)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 2 2) (SL (DF 2)))) PF) PF))) PF)
private theorem t231_ok : checkShortTree certSigmaS1Tbl st_1857 1 F [F,T,F,F,T] t231 = true := rfl
private def t232 : ShortTree := (SN (some (DF 2)) (SN (some (HS (SW 1858 0 2 0 0 [0,4,1,2,3,6,5]))) (PR 2 2) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 2)) (SL (DF 4)) PF))) PF) PF)) PF)
private theorem t232_ok : checkShortTree certSigmaS1Tbl st_1857 1 F [T,T,F,F,T] t232 = true := rfl
private def t229 : ShortTree := SN (some h230) t231 t232
private theorem t229_ok : checkShortTree certSigmaS1Tbl st_1857 1 F [T,F,F,T] t229 = true := checkShortTree_node_of h230_ok t231_ok t232_ok
private def t226 : ShortTree := SN (some h227) t228 t229
private theorem t226_ok : checkShortTree certSigmaS1Tbl st_1857 1 F [F,F,T] t226 = true := checkShortTree_node_of h227_ok t228_ok t229_ok
private def t233 : ShortTree := (PR 4 0)
private theorem t233_ok : checkShortTree certSigmaS1Tbl st_1857 1 F [T,F,T] t233 = true := rfl
private def t224 : ShortTree := SN (some h225) t226 t233
private theorem t224_ok : checkShortTree certSigmaS1Tbl st_1857 1 F [F,T] t224 = true := checkShortTree_node_of h225_ok t226_ok t233_ok
private def t234 : ShortTree := (PR 2 2)
private theorem t234_ok : checkShortTree certSigmaS1Tbl st_1857 1 F [T,T] t234 = true := rfl
private def t222 : ShortTree := SN (some h223) t224 t234
private theorem t222_ok : checkShortTree certSigmaS1Tbl st_1857 1 F [T] t222 = true := checkShortTree_node_of h223_ok t224_ok t234_ok
private def t220 : ShortTree := SN none t221 t222
private theorem t220_ok : checkShortTree certSigmaS1Tbl st_1857 1 F [] t220 = true := checkShortTree_node_of rfl t221_ok t222_ok
private theorem st_1857_ok : ∃ st mv, certSigmaS1Tbl.get 1857 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1857) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t220) rfl (checkSigmaMove_freeze_of rfl rfl t220_ok)

private def sl20 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 1 T (LS (SW 2122 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 4)) PF) PF)) PF) PF))) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0)))
]
private theorem sl20_ok : checkSigmaMoveSlice certSigmaS1Tbl 1858 sl20 = true := rfl

private def st_1860 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,T,F,F,T] [T,F,F,T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,F,T,T,F,F,T] [T,F,F,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,F,T,T,F,F,T] [T,F,F,T,F,F,T,T,F,F,T])] 1)
private def t235 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 2)))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t235_ok : checkShortTree certSigmaS1Tbl st_1860 1 T [] t235 = true := rfl
private theorem st_1860_ok : ∃ st mv, certSigmaS1Tbl.get 1860 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1860) (mv := MF 1 T (LD (BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t235) rfl (checkSigmaMove_freeze_of rfl rfl t235_ok)

private def st_1861 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,F,T,T,F,F,T,F,F,T] [T,F,F,T,F,F,T,T,F,F,T,F,F,T])] 1)
private def t236 : ShortTree := (SN none (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (PL 2 1) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 2 1) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (HS (SW 1862 0 2 0 0 [0,4,1,2,3,6,5])))) PF) PF))) (PL 4 0))) PF) PF))) (PL 4 0))
private theorem t236_ok : checkShortTree certSigmaS1Tbl st_1861 1 T [] t236 = true := rfl
private theorem st_1861_ok : ∃ st mv, certSigmaS1Tbl.get 1861 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1861) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t236) rfl (checkSigmaMove_freeze_of rfl rfl t236_ok)

private def sl21 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl21_ok : checkSigmaMoveSlice certSigmaS1Tbl 1862 sl21 = true := rfl

private def st_1863 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T])] 1)
private def h239 : HereWit := (DF 4)
private theorem h239_ok : checkHereWit certSigmaS1Tbl st_1863 1 [F] h239 = true := rfl
private def h241 : HereWit := (DF 4)
private theorem h241_ok : checkHereWit certSigmaS1Tbl st_1863 1 [F,F] h241 = true := rfl
private def t242 : ShortTree := PF
private theorem t242_ok : checkShortTree certSigmaS1Tbl st_1863 1 T [F,F,F] t242 = true := rfl
private def h244 : HereWit := (DF 4)
private theorem h244_ok : checkHereWit certSigmaS1Tbl st_1863 1 [F,F,T] h244 = true := rfl
private def t245 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SL (HS (SW 1864 0 2 0 0 [0,4,1,2,3,6,5]))) PF) PF))) PF) PF)))
private theorem t245_ok : checkShortTree certSigmaS1Tbl st_1863 1 T [F,F,T,F] t245 = true := rfl
private def t246 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1865 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (HS (SW 1866 0 2 0 0 [0,4,1,2,3,6,5])))) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)) PF) PF)
private theorem t246_ok : checkShortTree certSigmaS1Tbl st_1863 1 T [F,F,T,T] t246 = true := rfl
private def t243 : ShortTree := SN (some h244) t245 t246
private theorem t243_ok : checkShortTree certSigmaS1Tbl st_1863 1 T [F,F,T] t243 = true := checkShortTree_node_of h244_ok t245_ok t246_ok
private def t240 : ShortTree := SN (some h241) t242 t243
private theorem t240_ok : checkShortTree certSigmaS1Tbl st_1863 1 T [F,F] t240 = true := checkShortTree_node_of h241_ok t242_ok t243_ok
private def t247 : ShortTree := (PL 4 0)
private theorem t247_ok : checkShortTree certSigmaS1Tbl st_1863 1 T [F,T] t247 = true := rfl
private def t238 : ShortTree := SN (some h239) t240 t247
private theorem t238_ok : checkShortTree certSigmaS1Tbl st_1863 1 T [F] t238 = true := checkShortTree_node_of h239_ok t240_ok t247_ok
private def t248 : ShortTree := (PL 4 0)
private theorem t248_ok : checkShortTree certSigmaS1Tbl st_1863 1 T [T] t248 = true := rfl
private def t237 : ShortTree := SN none t238 t248
private theorem t237_ok : checkShortTree certSigmaS1Tbl st_1863 1 T [] t237 = true := checkShortTree_node_of rfl t238_ok t248_ok
private theorem st_1863_ok : ∃ st mv, certSigmaS1Tbl.get 1863 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1863) (mv := MF 1 T (LS (SW 2123 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t237) rfl (checkSigmaMove_freeze_of rfl rfl t237_ok)

private def st_1864 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [] [T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T])] 0)
private def h251 : HereWit := (DF 0)
private theorem h251_ok : checkHereWit certSigmaS1Tbl st_1864 0 [F] h251 = true := rfl
private def h253 : HereWit := (DF 0)
private theorem h253_ok : checkHereWit certSigmaS1Tbl st_1864 0 [F,F] h253 = true := rfl
private def t254 : ShortTree := PF
private theorem t254_ok : checkShortTree certSigmaS1Tbl st_1864 0 T [F,F,F] t254 = true := rfl
private def h256 : HereWit := (DF 0)
private theorem h256_ok : checkHereWit certSigmaS1Tbl st_1864 0 [F,F,T] h256 = true := rfl
private def t257 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 1)) PF) PF))) PF) PF)))
private theorem t257_ok : checkShortTree certSigmaS1Tbl st_1864 0 T [F,F,T,F] t257 = true := rfl
private def t258 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 2125 1 0 0 0 [1,2,0])))) (PL 1 0))) PF) PF)) PF) PF)
private theorem t258_ok : checkShortTree certSigmaS1Tbl st_1864 0 T [F,F,T,T] t258 = true := rfl
private def t255 : ShortTree := SN (some h256) t257 t258
private theorem t255_ok : checkShortTree certSigmaS1Tbl st_1864 0 T [F,F,T] t255 = true := checkShortTree_node_of h256_ok t257_ok t258_ok
private def t252 : ShortTree := SN (some h253) t254 t255
private theorem t252_ok : checkShortTree certSigmaS1Tbl st_1864 0 T [F,F] t252 = true := checkShortTree_node_of h253_ok t254_ok t255_ok
private def t259 : ShortTree := (PL 0 0)
private theorem t259_ok : checkShortTree certSigmaS1Tbl st_1864 0 T [F,T] t259 = true := rfl
private def t250 : ShortTree := SN (some h251) t252 t259
private theorem t250_ok : checkShortTree certSigmaS1Tbl st_1864 0 T [F] t250 = true := checkShortTree_node_of h251_ok t252_ok t259_ok
private def t260 : ShortTree := (PL 0 0)
private theorem t260_ok : checkShortTree certSigmaS1Tbl st_1864 0 T [T] t260 = true := rfl
private def t249 : ShortTree := SN none t250 t260
private theorem t249_ok : checkShortTree certSigmaS1Tbl st_1864 0 T [] t249 = true := checkShortTree_node_of rfl t250_ok t260_ok
private theorem st_1864_ok : ∃ st mv, certSigmaS1Tbl.get 1864 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1864) (mv := MF 0 T (LS (SW 2124 0 1 0 0 [0,1,2,3,4,5,6])) t249) rfl (checkSigmaMove_freeze_of rfl rfl t249_ok)

private def st_1865 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [] [T]),(SF [0,0] [[T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T])] 0)
private def h263 : HereWit := (DF 0)
private theorem h263_ok : checkHereWit certSigmaS1Tbl st_1865 0 [F] h263 = true := rfl
private def h265 : HereWit := (DF 0)
private theorem h265_ok : checkHereWit certSigmaS1Tbl st_1865 0 [F,F] h265 = true := rfl
private def t266 : ShortTree := PF
private theorem t266_ok : checkShortTree certSigmaS1Tbl st_1865 0 T [F,F,F] t266 = true := rfl
private def h268 : HereWit := (DF 0)
private theorem h268_ok : checkHereWit certSigmaS1Tbl st_1865 0 [F,F,T] h268 = true := rfl
private def t269 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 3)) PF) PF))) PF) PF)))
private theorem t269_ok : checkShortTree certSigmaS1Tbl st_1865 0 T [F,F,T,F] t269 = true := rfl
private def t270 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) (PL 1 0))) PF) PF)) PF) PF)
private theorem t270_ok : checkShortTree certSigmaS1Tbl st_1865 0 T [F,F,T,T] t270 = true := rfl
private def t267 : ShortTree := SN (some h268) t269 t270
private theorem t267_ok : checkShortTree certSigmaS1Tbl st_1865 0 T [F,F,T] t267 = true := checkShortTree_node_of h268_ok t269_ok t270_ok
private def t264 : ShortTree := SN (some h265) t266 t267
private theorem t264_ok : checkShortTree certSigmaS1Tbl st_1865 0 T [F,F] t264 = true := checkShortTree_node_of h265_ok t266_ok t267_ok
private def t271 : ShortTree := (PL 0 0)
private theorem t271_ok : checkShortTree certSigmaS1Tbl st_1865 0 T [F,T] t271 = true := rfl
private def t262 : ShortTree := SN (some h263) t264 t271
private theorem t262_ok : checkShortTree certSigmaS1Tbl st_1865 0 T [F] t262 = true := checkShortTree_node_of h263_ok t264_ok t271_ok
private def t272 : ShortTree := (PL 0 0)
private theorem t272_ok : checkShortTree certSigmaS1Tbl st_1865 0 T [T] t272 = true := rfl
private def t261 : ShortTree := SN none t262 t272
private theorem t261_ok : checkShortTree certSigmaS1Tbl st_1865 0 T [] t261 = true := checkShortTree_node_of rfl t262_ok t272_ok
private theorem st_1865_ok : ∃ st mv, certSigmaS1Tbl.get 1865 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1865) (mv := MF 0 T (LS (SW 2126 0 1 0 0 [0,1,2,3,4,5,6])) t261) rfl (checkSigmaMove_freeze_of rfl rfl t261_ok)

private def st_1866 : SState := (SS [(SF [0] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T]] [] [T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T] [T,F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T])] 0)
private def t274 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 3)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 2125 1 0 0 0 [1,0,2]))) PF) PF)) PF))) (PR 0 0)) PF))) (PR 0 0))
private theorem t274_ok : checkShortTree certSigmaS1Tbl st_1866 0 F [F] t274 = true := rfl
private def t275 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (PR 0 0))) PF) PF)) (PR 0 0))
private theorem t275_ok : checkShortTree certSigmaS1Tbl st_1866 0 F [T] t275 = true := rfl
private def t273 : ShortTree := SN none t274 t275
private theorem t273_ok : checkShortTree certSigmaS1Tbl st_1866 0 F [] t273 = true := checkShortTree_node_of rfl t274_ok t275_ok
private theorem st_1866_ok : ∃ st mv, certSigmaS1Tbl.get 1866 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1866) (mv := MF 0 F (LS (SW 2127 0 1 0 0 [0,1,2,3,4,5,6])) t273) rfl (checkSigmaMove_freeze_of rfl rfl t273_ok)

private def st_1867 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T])] 1)
private def t277 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (PL 2 1) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1868 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 4)) PF) PF)) PF) PF))) PF) PF)))
private theorem t277_ok : checkShortTree certSigmaS1Tbl st_1867 1 T [F] t277 = true := rfl
private def h279 : HereWit := (DF 2)
private theorem h279_ok : checkHereWit certSigmaS1Tbl st_1867 1 [T] h279 = true := rfl
private def h281 : HereWit := (DF 2)
private theorem h281_ok : checkHereWit certSigmaS1Tbl st_1867 1 [T,F] h281 = true := rfl
private def h283 : HereWit := (HS (SW 1869 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h283_ok : checkHereWit certSigmaS1Tbl st_1867 1 [T,F,F] h283 = true := rfl
private def t284 : ShortTree := PF
private theorem t284_ok : checkShortTree certSigmaS1Tbl st_1867 1 T [T,F,F,F] t284 = true := rfl
private def t285 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 1870 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 4)) PF) PF))) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 2)) (SL (DF 2)) PF)) PF) PF))) (PL 4 0)) (PL 4 0))
private theorem t285_ok : checkShortTree certSigmaS1Tbl st_1867 1 T [T,F,F,T] t285 = true := rfl
private def t282 : ShortTree := SN (some h283) t284 t285
private theorem t282_ok : checkShortTree certSigmaS1Tbl st_1867 1 T [T,F,F] t282 = true := checkShortTree_node_of h283_ok t284_ok t285_ok
private def t286 : ShortTree := (PL 2 1)
private theorem t286_ok : checkShortTree certSigmaS1Tbl st_1867 1 T [T,F,T] t286 = true := rfl
private def t280 : ShortTree := SN (some h281) t282 t286
private theorem t280_ok : checkShortTree certSigmaS1Tbl st_1867 1 T [T,F] t280 = true := checkShortTree_node_of h281_ok t282_ok t286_ok
private def t287 : ShortTree := (PL 2 1)
private theorem t287_ok : checkShortTree certSigmaS1Tbl st_1867 1 T [T,T] t287 = true := rfl
private def t278 : ShortTree := SN (some h279) t280 t287
private theorem t278_ok : checkShortTree certSigmaS1Tbl st_1867 1 T [T] t278 = true := checkShortTree_node_of h279_ok t280_ok t287_ok
private def t276 : ShortTree := SN none t277 t278
private theorem t276_ok : checkShortTree certSigmaS1Tbl st_1867 1 T [] t276 = true := checkShortTree_node_of rfl t277_ok t278_ok
private theorem st_1867_ok : ∃ st mv, certSigmaS1Tbl.get 1867 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1867) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0)])) t276) rfl (checkSigmaMove_freeze_of rfl rfl t276_ok)

private def sl22 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))),
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0)))
]
private theorem sl22_ok : checkSigmaMoveSlice certSigmaS1Tbl 1868 sl22 = true := rfl

private def sl23 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0)))
]
private theorem sl23_ok : checkSigmaMoveSlice certSigmaS1Tbl 1870 sl23 = true := rfl

private def st_1871 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,T,T,F,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,T,T,F,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,T,T,F,F,T,T] [T,F,F,T,F,T,T,F,F,T,T])] 1)
private def h290 : HereWit := (DF 4)
private theorem h290_ok : checkHereWit certSigmaS1Tbl st_1871 1 [F] h290 = true := rfl
private def h292 : HereWit := (HS (SW 1845 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h292_ok : checkHereWit certSigmaS1Tbl st_1871 1 [F,F] h292 = true := rfl
private def t293 : ShortTree := PF
private theorem t293_ok : checkShortTree certSigmaS1Tbl st_1871 1 T [F,F,F] t293 = true := rfl
private def h295 : HereWit := (DF 4)
private theorem h295_ok : checkHereWit certSigmaS1Tbl st_1871 1 [F,F,T] h295 = true := rfl
private def t296 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 1856 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 4)) PF) PF)) PF) PF))) (PL 4 0))
private theorem t296_ok : checkShortTree certSigmaS1Tbl st_1871 1 T [F,F,T,F] t296 = true := rfl
private def t297 : ShortTree := (PL 4 0)
private theorem t297_ok : checkShortTree certSigmaS1Tbl st_1871 1 T [F,F,T,T] t297 = true := rfl
private def t294 : ShortTree := SN (some h295) t296 t297
private theorem t294_ok : checkShortTree certSigmaS1Tbl st_1871 1 T [F,F,T] t294 = true := checkShortTree_node_of h295_ok t296_ok t297_ok
private def t291 : ShortTree := SN (some h292) t293 t294
private theorem t291_ok : checkShortTree certSigmaS1Tbl st_1871 1 T [F,F] t291 = true := checkShortTree_node_of h292_ok t293_ok t294_ok
private def t298 : ShortTree := (PL 4 0)
private theorem t298_ok : checkShortTree certSigmaS1Tbl st_1871 1 T [F,T] t298 = true := rfl
private def t289 : ShortTree := SN (some h290) t291 t298
private theorem t289_ok : checkShortTree certSigmaS1Tbl st_1871 1 T [F] t289 = true := checkShortTree_node_of h290_ok t291_ok t298_ok
private def t299 : ShortTree := (PL 4 0)
private theorem t299_ok : checkShortTree certSigmaS1Tbl st_1871 1 T [T] t299 = true := rfl
private def t288 : ShortTree := SN none t289 t299
private theorem t288_ok : checkShortTree certSigmaS1Tbl st_1871 1 T [] t288 = true := checkShortTree_node_of rfl t289_ok t299_ok
private theorem st_1871_ok : ∃ st mv, certSigmaS1Tbl.get 1871 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1871) (mv := MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t288) rfl (checkSigmaMove_freeze_of rfl rfl t288_ok)

private def st_1872 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,T,T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F,T])] 1)
private def t300 : ShortTree := (SN none (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1873 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 2)))) PF) PF)) PF) PF))) (PL 2 1)) (PL 2 1)))
private theorem t300_ok : checkShortTree certSigmaS1Tbl st_1872 1 T [] t300 = true := rfl
private theorem st_1872_ok : ∃ st mv, certSigmaS1Tbl.get 1872 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1872) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t300) rfl (checkSigmaMove_freeze_of rfl rfl t300_ok)

private def sl24 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl24_ok : checkSigmaMoveSlice certSigmaS1Tbl 1873 sl24 = true := rfl

private def st_1874 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,T,T,F,F,T,F,T,T] [T,F,F,T,F,T,T,F,F,T,F,T,T])] 1)
private def t301 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1875 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)) PF) PF))) (PL 4 0)) (PL 4 0))
private theorem t301_ok : checkShortTree certSigmaS1Tbl st_1874 1 T [] t301 = true := rfl
private theorem st_1874_ok : ∃ st mv, certSigmaS1Tbl.get 1874 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1874) (mv := MF 1 T (LS (SW 2128 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t301) rfl (checkSigmaMove_freeze_of rfl rfl t301_ok)

private def sl25 : List SigmaMove := [
  (MF 0 T (LS (SW 2129 0 1 0 0 [0,1,2,3,4,5,6])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (PL 1 0))) PF) PF)) PF) PF))) (PL 0 0)) (PL 0 0)))
]
private theorem sl25_ok : checkSigmaMoveSlice certSigmaS1Tbl 1875 sl25 = true := rfl

private def st_1876 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T])] 1)
private def h304 : HereWit := (DF 4)
private theorem h304_ok : checkHereWit certSigmaS1Tbl st_1876 1 [F] h304 = true := rfl
private def h306 : HereWit := (DF 4)
private theorem h306_ok : checkHereWit certSigmaS1Tbl st_1876 1 [F,F] h306 = true := rfl
private def t307 : ShortTree := PF
private theorem t307_ok : checkShortTree certSigmaS1Tbl st_1876 1 T [F,F,F] t307 = true := rfl
private def h309 : HereWit := (DF 4)
private theorem h309_ok : checkHereWit certSigmaS1Tbl st_1876 1 [F,F,T] h309 = true := rfl
private def t310 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (HS (SW 1864 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 2)))) (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 4)) PF) PF))) PF) PF)))
private theorem t310_ok : checkShortTree certSigmaS1Tbl st_1876 1 T [F,F,T,F] t310 = true := rfl
private def t311 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (HS (SW 1877 0 2 0 0 [0,4,1,2,3,6,5])))) (PL 4 0))) PF) PF)) PF) PF)
private theorem t311_ok : checkShortTree certSigmaS1Tbl st_1876 1 T [F,F,T,T] t311 = true := rfl
private def t308 : ShortTree := SN (some h309) t310 t311
private theorem t308_ok : checkShortTree certSigmaS1Tbl st_1876 1 T [F,F,T] t308 = true := checkShortTree_node_of h309_ok t310_ok t311_ok
private def t305 : ShortTree := SN (some h306) t307 t308
private theorem t305_ok : checkShortTree certSigmaS1Tbl st_1876 1 T [F,F] t305 = true := checkShortTree_node_of h306_ok t307_ok t308_ok
private def t312 : ShortTree := (PL 4 0)
private theorem t312_ok : checkShortTree certSigmaS1Tbl st_1876 1 T [F,T] t312 = true := rfl
private def t303 : ShortTree := SN (some h304) t305 t312
private theorem t303_ok : checkShortTree certSigmaS1Tbl st_1876 1 T [F] t303 = true := checkShortTree_node_of h304_ok t305_ok t312_ok
private def t313 : ShortTree := (PL 4 0)
private theorem t313_ok : checkShortTree certSigmaS1Tbl st_1876 1 T [T] t313 = true := rfl
private def t302 : ShortTree := SN none t303 t313
private theorem t302_ok : checkShortTree certSigmaS1Tbl st_1876 1 T [] t302 = true := checkShortTree_node_of rfl t303_ok t313_ok
private theorem st_1876_ok : ∃ st mv, certSigmaS1Tbl.get 1876 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1876) (mv := MF 1 T (LS (SW 2130 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t302) rfl (checkSigmaMove_freeze_of rfl rfl t302_ok)

private def st_1877 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T])] 0)
private def t315 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF))) (PR 0 0)) PF))) (PR 0 0))
private theorem t315_ok : checkShortTree certSigmaS1Tbl st_1877 0 F [F] t315 = true := rfl
private def t316 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 2125 1 0 0 0 [0,1,2]))) PF (SN (some (DF 0)) (PR 1 0) (PR 0 0))) PF) PF)) (PR 0 0))
private theorem t316_ok : checkShortTree certSigmaS1Tbl st_1877 0 F [T] t316 = true := rfl
private def t314 : ShortTree := SN none t315 t316
private theorem t314_ok : checkShortTree certSigmaS1Tbl st_1877 0 F [] t314 = true := checkShortTree_node_of rfl t315_ok t316_ok
private theorem st_1877_ok : ∃ st mv, certSigmaS1Tbl.get 1877 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1877) (mv := MF 0 F (LS (SW 2131 0 1 0 0 [0,1,2,3,4,5,6])) t314) rfl (checkSigmaMove_freeze_of rfl rfl t314_ok)

private def st_1878 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,T,F,F,T] [T,F,F,T,T,F,F,T])] 1)
private def h319 : HereWit := (DF 4)
private theorem h319_ok : checkHereWit certSigmaS1Tbl st_1878 1 [F] h319 = true := rfl
private def h321 : HereWit := (DF 4)
private theorem h321_ok : checkHereWit certSigmaS1Tbl st_1878 1 [F,F] h321 = true := rfl
private def t322 : ShortTree := PF
private theorem t322_ok : checkShortTree certSigmaS1Tbl st_1878 1 T [F,F,F] t322 = true := rfl
private def h324 : HereWit := (DF 4)
private theorem h324_ok : checkHereWit certSigmaS1Tbl st_1878 1 [F,F,T] h324 = true := rfl
private def t325 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (HS (SW 1865 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (HS (SW 1875 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SL (DF 2)))) (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 6)) PF) PF))) PF) PF)))
private theorem t325_ok : checkShortTree certSigmaS1Tbl st_1878 1 T [F,F,T,F] t325 = true := rfl
private def t326 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (PL 4 0))) PF) PF)) PF) PF)
private theorem t326_ok : checkShortTree certSigmaS1Tbl st_1878 1 T [F,F,T,T] t326 = true := rfl
private def t323 : ShortTree := SN (some h324) t325 t326
private theorem t323_ok : checkShortTree certSigmaS1Tbl st_1878 1 T [F,F,T] t323 = true := checkShortTree_node_of h324_ok t325_ok t326_ok
private def t320 : ShortTree := SN (some h321) t322 t323
private theorem t320_ok : checkShortTree certSigmaS1Tbl st_1878 1 T [F,F] t320 = true := checkShortTree_node_of h321_ok t322_ok t323_ok
private def t327 : ShortTree := (PL 4 0)
private theorem t327_ok : checkShortTree certSigmaS1Tbl st_1878 1 T [F,T] t327 = true := rfl
private def t318 : ShortTree := SN (some h319) t320 t327
private theorem t318_ok : checkShortTree certSigmaS1Tbl st_1878 1 T [F] t318 = true := checkShortTree_node_of h319_ok t320_ok t327_ok
private def t328 : ShortTree := (PL 4 0)
private theorem t328_ok : checkShortTree certSigmaS1Tbl st_1878 1 T [T] t328 = true := rfl
private def t317 : ShortTree := SN none t318 t328
private theorem t317_ok : checkShortTree certSigmaS1Tbl st_1878 1 T [] t317 = true := checkShortTree_node_of rfl t318_ok t328_ok
private theorem st_1878_ok : ∃ st mv, certSigmaS1Tbl.get 1878 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1878) (mv := MF 1 T (LS (SW 2132 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t317) rfl (checkSigmaMove_freeze_of rfl rfl t317_ok)

private def st_1879 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T] [T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T] [T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,T,F,F,T,F,F,T] [T,F,F,T,T,F,F,T,F,F,T])] 1)
private def h331 : HereWit := (DF 4)
private theorem h331_ok : checkHereWit certSigmaS1Tbl st_1879 1 [F] h331 = true := rfl
private def t332 : ShortTree := (PL 4 0)
private theorem t332_ok : checkShortTree certSigmaS1Tbl st_1879 1 T [F,F] t332 = true := rfl
private def h334 : HereWit := (HS (SW 1880 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h334_ok : checkHereWit certSigmaS1Tbl st_1879 1 [F,T] h334 = true := rfl
private def t335 : ShortTree := (PL 2 1)
private theorem t335_ok : checkShortTree certSigmaS1Tbl st_1879 1 T [F,T,F] t335 = true := rfl
private def h337 : HereWit := (DF 2)
private theorem h337_ok : checkHereWit certSigmaS1Tbl st_1879 1 [F,T,T] h337 = true := rfl
private def t338 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 2 1) (SN (some (HS (SW 1881 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 4)) PF) PF)) PF) PF))) PF)
private theorem t338_ok : checkShortTree certSigmaS1Tbl st_1879 1 T [F,T,T,F] t338 = true := rfl
private def t339 : ShortTree := PF
private theorem t339_ok : checkShortTree certSigmaS1Tbl st_1879 1 T [F,T,T,T] t339 = true := rfl
private def t336 : ShortTree := SN (some h337) t338 t339
private theorem t336_ok : checkShortTree certSigmaS1Tbl st_1879 1 T [F,T,T] t336 = true := checkShortTree_node_of h337_ok t338_ok t339_ok
private def t333 : ShortTree := SN (some h334) t335 t336
private theorem t333_ok : checkShortTree certSigmaS1Tbl st_1879 1 T [F,T] t333 = true := checkShortTree_node_of h334_ok t335_ok t336_ok
private def t330 : ShortTree := SN (some h331) t332 t333
private theorem t330_ok : checkShortTree certSigmaS1Tbl st_1879 1 T [F] t330 = true := checkShortTree_node_of h331_ok t332_ok t333_ok
private def t340 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 4)) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 2 1)) (PL 2 1))
private theorem t340_ok : checkShortTree certSigmaS1Tbl st_1879 1 T [T] t340 = true := rfl
private def t329 : ShortTree := SN none t330 t340
private theorem t329_ok : checkShortTree certSigmaS1Tbl st_1879 1 T [] t329 = true := checkShortTree_node_of rfl t330_ok t340_ok
private theorem st_1879_ok : ∃ st mv, certSigmaS1Tbl.get 1879 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1879) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0)])) t329) rfl (checkSigmaMove_freeze_of rfl rfl t329_ok)

private def sl26 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0)))
]
private theorem sl26_ok : checkSigmaMoveSlice certSigmaS1Tbl 1880 sl26 = true := rfl

private def st_1882 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,T,F,F,T,F,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,T])] 1)
private def t341 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t341_ok : checkShortTree certSigmaS1Tbl st_1882 1 T [] t341 = true := rfl
private theorem st_1882_ok : ∃ st mv, certSigmaS1Tbl.get 1882 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1882) (mv := MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t341) rfl (checkSigmaMove_freeze_of rfl rfl t341_ok)

private def st_1883 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T] [T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,T,F,F,T,F,F,T,F,T] [T,F,F,T,T,F,F,T,F,F,T,F,T])] 1)
private def t343 : ShortTree := (PL 4 0)
private theorem t343_ok : checkShortTree certSigmaS1Tbl st_1883 1 T [F] t343 = true := rfl
private def h345 : HereWit := (DF 2)
private theorem h345_ok : checkHereWit certSigmaS1Tbl st_1883 1 [T] h345 = true := rfl
private def h347 : HereWit := (DF 2)
private theorem h347_ok : checkHereWit certSigmaS1Tbl st_1883 1 [T,F] h347 = true := rfl
private def h349 : HereWit := (DF 4)
private theorem h349_ok : checkHereWit certSigmaS1Tbl st_1883 1 [T,F,F] h349 = true := rfl
private def t350 : ShortTree := PF
private theorem t350_ok : checkShortTree certSigmaS1Tbl st_1883 1 T [T,F,F,F] t350 = true := rfl
private def h352 : HereWit := (DF 4)
private theorem h352_ok : checkHereWit certSigmaS1Tbl st_1883 1 [T,F,F,T] h352 = true := rfl
private def t353 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (HS (SW 1884 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 2 1) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)))
private theorem t353_ok : checkShortTree certSigmaS1Tbl st_1883 1 T [T,F,F,T,F] t353 = true := rfl
private def t354 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SL (DF 2)))) PF) PF)) PF) PF)
private theorem t354_ok : checkShortTree certSigmaS1Tbl st_1883 1 T [T,F,F,T,T] t354 = true := rfl
private def t351 : ShortTree := SN (some h352) t353 t354
private theorem t351_ok : checkShortTree certSigmaS1Tbl st_1883 1 T [T,F,F,T] t351 = true := checkShortTree_node_of h352_ok t353_ok t354_ok
private def t348 : ShortTree := SN (some h349) t350 t351
private theorem t348_ok : checkShortTree certSigmaS1Tbl st_1883 1 T [T,F,F] t348 = true := checkShortTree_node_of h349_ok t350_ok t351_ok
private def t355 : ShortTree := (PL 2 1)
private theorem t355_ok : checkShortTree certSigmaS1Tbl st_1883 1 T [T,F,T] t355 = true := rfl
private def t346 : ShortTree := SN (some h347) t348 t355
private theorem t346_ok : checkShortTree certSigmaS1Tbl st_1883 1 T [T,F] t346 = true := checkShortTree_node_of h347_ok t348_ok t355_ok
private def t356 : ShortTree := (PL 2 1)
private theorem t356_ok : checkShortTree certSigmaS1Tbl st_1883 1 T [T,T] t356 = true := rfl
private def t344 : ShortTree := SN (some h345) t346 t356
private theorem t344_ok : checkShortTree certSigmaS1Tbl st_1883 1 T [T] t344 = true := checkShortTree_node_of h345_ok t346_ok t356_ok
private def t342 : ShortTree := SN none t343 t344
private theorem t342_ok : checkShortTree certSigmaS1Tbl st_1883 1 T [] t342 = true := checkShortTree_node_of rfl t343_ok t344_ok
private theorem st_1883_ok : ∃ st mv, certSigmaS1Tbl.get 1883 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1883) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t342) rfl (checkSigmaMove_freeze_of rfl rfl t342_ok)

private def sl27 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl27_ok : checkSigmaMoveSlice certSigmaS1Tbl 1884 sl27 = true := rfl

private def st_1885 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F,T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,F,T,T,F,F,T,F,F,T,F,T,T] [T,F,F,T,T,F,F,T,F,F,T,F,T,T])] 1)
private def h359 : HereWit := (DF 4)
private theorem h359_ok : checkHereWit certSigmaS1Tbl st_1885 1 [F] h359 = true := rfl
private def h361 : HereWit := (DF 4)
private theorem h361_ok : checkHereWit certSigmaS1Tbl st_1885 1 [F,F] h361 = true := rfl
private def t362 : ShortTree := PF
private theorem t362_ok : checkShortTree certSigmaS1Tbl st_1885 1 T [F,F,F] t362 = true := rfl
private def h364 : HereWit := (DF 4)
private theorem h364_ok : checkHereWit certSigmaS1Tbl st_1885 1 [F,F,T] h364 = true := rfl
private def t365 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (HS (SW 1866 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SL (HS (SW 1877 0 2 0 0 [4,0,2,1,3,5,6]))) PF) PF))) PF) PF)))
private theorem t365_ok : checkShortTree certSigmaS1Tbl st_1885 1 T [F,F,T,F] t365 = true := rfl
private def t366 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)) PF) PF)
private theorem t366_ok : checkShortTree certSigmaS1Tbl st_1885 1 T [F,F,T,T] t366 = true := rfl
private def t363 : ShortTree := SN (some h364) t365 t366
private theorem t363_ok : checkShortTree certSigmaS1Tbl st_1885 1 T [F,F,T] t363 = true := checkShortTree_node_of h364_ok t365_ok t366_ok
private def t360 : ShortTree := SN (some h361) t362 t363
private theorem t360_ok : checkShortTree certSigmaS1Tbl st_1885 1 T [F,F] t360 = true := checkShortTree_node_of h361_ok t362_ok t363_ok
private def t367 : ShortTree := (PL 4 0)
private theorem t367_ok : checkShortTree certSigmaS1Tbl st_1885 1 T [F,T] t367 = true := rfl
private def t358 : ShortTree := SN (some h359) t360 t367
private theorem t358_ok : checkShortTree certSigmaS1Tbl st_1885 1 T [F] t358 = true := checkShortTree_node_of h359_ok t360_ok t367_ok
private def t368 : ShortTree := (PL 4 0)
private theorem t368_ok : checkShortTree certSigmaS1Tbl st_1885 1 T [T] t368 = true := rfl
private def t357 : ShortTree := SN none t358 t368
private theorem t357_ok : checkShortTree certSigmaS1Tbl st_1885 1 T [] t357 = true := checkShortTree_node_of rfl t358_ok t368_ok
private theorem st_1885_ok : ∃ st mv, certSigmaS1Tbl.get 1885 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1885) (mv := MF 1 T (LS (SW 2133 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t357) rfl (checkSigmaMove_freeze_of rfl rfl t357_ok)

private def st_1886 : SState := (SS [(SF [0] [] [F,T,T] [T,F,T,T]),(SF [0,0] [[T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T] [T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T,T] [T,F,T,T])] 1)
private def h371 : HereWit := (DF 4)
private theorem h371_ok : checkHereWit certSigmaS1Tbl st_1886 1 [F] h371 = true := rfl
private def h373 : HereWit := (HS (SW 1843 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h373_ok : checkHereWit certSigmaS1Tbl st_1886 1 [F,F] h373 = true := rfl
private def t374 : ShortTree := PF
private theorem t374_ok : checkShortTree certSigmaS1Tbl st_1886 1 T [F,F,F] t374 = true := rfl
private def h376 : HereWit := (DF 4)
private theorem h376_ok : checkHereWit certSigmaS1Tbl st_1886 1 [F,F,T] h376 = true := rfl
private def t377 : ShortTree := (SN (some (DF 4)) (PL 6 1) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 4)) PF) PF))) PF) PF)))
private theorem t377_ok : checkShortTree certSigmaS1Tbl st_1886 1 T [F,F,T,F] t377 = true := rfl
private def t378 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1880 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)) PF) PF)
private theorem t378_ok : checkShortTree certSigmaS1Tbl st_1886 1 T [F,F,T,T] t378 = true := rfl
private def t375 : ShortTree := SN (some h376) t377 t378
private theorem t375_ok : checkShortTree certSigmaS1Tbl st_1886 1 T [F,F,T] t375 = true := checkShortTree_node_of h376_ok t377_ok t378_ok
private def t372 : ShortTree := SN (some h373) t374 t375
private theorem t372_ok : checkShortTree certSigmaS1Tbl st_1886 1 T [F,F] t372 = true := checkShortTree_node_of h373_ok t374_ok t375_ok
private def t379 : ShortTree := (PL 4 0)
private theorem t379_ok : checkShortTree certSigmaS1Tbl st_1886 1 T [F,T] t379 = true := rfl
private def t370 : ShortTree := SN (some h371) t372 t379
private theorem t370_ok : checkShortTree certSigmaS1Tbl st_1886 1 T [F] t370 = true := checkShortTree_node_of h371_ok t372_ok t379_ok
private def t380 : ShortTree := (PL 4 0)
private theorem t380_ok : checkShortTree certSigmaS1Tbl st_1886 1 T [T] t380 = true := rfl
private def t369 : ShortTree := SN none t370 t380
private theorem t369_ok : checkShortTree certSigmaS1Tbl st_1886 1 T [] t369 = true := checkShortTree_node_of rfl t370_ok t380_ok
private theorem st_1886_ok : ∃ st mv, certSigmaS1Tbl.get 1886 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1886) (mv := MF 1 T (LD (BP 0 [(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t369) rfl (checkSigmaMove_freeze_of rfl rfl t369_ok)

private def st_1887 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T])] 1)
private def h383 : HereWit := (DF 4)
private theorem h383_ok : checkHereWit certSigmaS1Tbl st_1887 1 [F] h383 = true := rfl
private def h385 : HereWit := (DF 6)
private theorem h385_ok : checkHereWit certSigmaS1Tbl st_1887 1 [F,F] h385 = true := rfl
private def t386 : ShortTree := PF
private theorem t386_ok : checkShortTree certSigmaS1Tbl st_1887 1 F [F,F,F] t386 = true := rfl
private def h388 : HereWit := (DF 4)
private theorem h388_ok : checkHereWit certSigmaS1Tbl st_1887 1 [T,F,F] h388 = true := rfl
private def t389 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (HS (SW 1888 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SL (DF 4)) PF) (SN (some (DF 2)) (SL (HS (SW 1889 0 2 0 0 [0,4,1,2,3,6,5]))) PF))) PF) PF))) PF)
private theorem t389_ok : checkShortTree certSigmaS1Tbl st_1887 1 F [F,T,F,F] t389 = true := rfl
private def t390 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (HS (SW 1890 0 2 0 0 [0,4,1,2,3,6,5])))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t390_ok : checkShortTree certSigmaS1Tbl st_1887 1 F [T,T,F,F] t390 = true := rfl
private def t387 : ShortTree := SN (some h388) t389 t390
private theorem t387_ok : checkShortTree certSigmaS1Tbl st_1887 1 F [T,F,F] t387 = true := checkShortTree_node_of h388_ok t389_ok t390_ok
private def t384 : ShortTree := SN (some h385) t386 t387
private theorem t384_ok : checkShortTree certSigmaS1Tbl st_1887 1 F [F,F] t384 = true := checkShortTree_node_of h385_ok t386_ok t387_ok
private def t391 : ShortTree := (PR 4 0)
private theorem t391_ok : checkShortTree certSigmaS1Tbl st_1887 1 F [T,F] t391 = true := rfl
private def t382 : ShortTree := SN (some h383) t384 t391
private theorem t382_ok : checkShortTree certSigmaS1Tbl st_1887 1 F [F] t382 = true := checkShortTree_node_of h383_ok t384_ok t391_ok
private def t392 : ShortTree := (PR 4 0)
private theorem t392_ok : checkShortTree certSigmaS1Tbl st_1887 1 F [T] t392 = true := rfl
private def t381 : ShortTree := SN none t382 t392
private theorem t381_ok : checkShortTree certSigmaS1Tbl st_1887 1 F [] t381 = true := checkShortTree_node_of rfl t382_ok t392_ok
private theorem st_1887_ok : ∃ st mv, certSigmaS1Tbl.get 1887 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1887) (mv := MF 1 F (LS (SW 2134 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t381) rfl (checkSigmaMove_freeze_of rfl rfl t381_ok)

private def st_1888 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T])] 0)
private def h395 : HereWit := (DF 0)
private theorem h395_ok : checkHereWit certSigmaS1Tbl st_1888 0 [F] h395 = true := rfl
private def h397 : HereWit := (DF 1)
private theorem h397_ok : checkHereWit certSigmaS1Tbl st_1888 0 [F,F] h397 = true := rfl
private def t398 : ShortTree := PF
private theorem t398_ok : checkShortTree certSigmaS1Tbl st_1888 0 F [F,F,F] t398 = true := rfl
private def h400 : HereWit := (DF 0)
private theorem h400_ok : checkHereWit certSigmaS1Tbl st_1888 0 [T,F,F] h400 = true := rfl
private def t401 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SL (DF 3)) PF))) PF) PF))) PF)
private theorem t401_ok : checkShortTree certSigmaS1Tbl st_1888 0 F [F,T,F,F] t401 = true := rfl
private def t402 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF) (PR 0 0))) PF) PF)) PF)
private theorem t402_ok : checkShortTree certSigmaS1Tbl st_1888 0 F [T,T,F,F] t402 = true := rfl
private def t399 : ShortTree := SN (some h400) t401 t402
private theorem t399_ok : checkShortTree certSigmaS1Tbl st_1888 0 F [T,F,F] t399 = true := checkShortTree_node_of h400_ok t401_ok t402_ok
private def t396 : ShortTree := SN (some h397) t398 t399
private theorem t396_ok : checkShortTree certSigmaS1Tbl st_1888 0 F [F,F] t396 = true := checkShortTree_node_of h397_ok t398_ok t399_ok
private def t403 : ShortTree := (PR 0 0)
private theorem t403_ok : checkShortTree certSigmaS1Tbl st_1888 0 F [T,F] t403 = true := rfl
private def t394 : ShortTree := SN (some h395) t396 t403
private theorem t394_ok : checkShortTree certSigmaS1Tbl st_1888 0 F [F] t394 = true := checkShortTree_node_of h395_ok t396_ok t403_ok
private def t404 : ShortTree := (PR 0 0)
private theorem t404_ok : checkShortTree certSigmaS1Tbl st_1888 0 F [T] t404 = true := rfl
private def t393 : ShortTree := SN none t394 t404
private theorem t393_ok : checkShortTree certSigmaS1Tbl st_1888 0 F [] t393 = true := checkShortTree_node_of rfl t394_ok t404_ok
private theorem st_1888_ok : ∃ st mv, certSigmaS1Tbl.get 1888 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1888) (mv := MF 0 F (LS (SW 2135 0 1 0 0 [0,1,2,3,4,5,6])) t393) rfl (checkSigmaMove_freeze_of rfl rfl t393_ok)

private def st_1889 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T])] 0)
private def h407 : HereWit := (DF 0)
private theorem h407_ok : checkHereWit certSigmaS1Tbl st_1889 0 [F] h407 = true := rfl
private def h409 : HereWit := (DF 1)
private theorem h409_ok : checkHereWit certSigmaS1Tbl st_1889 0 [F,F] h409 = true := rfl
private def t410 : ShortTree := PF
private theorem t410_ok : checkShortTree certSigmaS1Tbl st_1889 0 F [F,F,F] t410 = true := rfl
private def h412 : HereWit := (DF 0)
private theorem h412_ok : checkHereWit certSigmaS1Tbl st_1889 0 [T,F,F] h412 = true := rfl
private def t413 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SL (DF 1)) PF))) PF) PF))) PF)
private theorem t413_ok : checkShortTree certSigmaS1Tbl st_1889 0 F [F,T,F,F] t413 = true := rfl
private def t414 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 2137 1 0 0 0 [1,2,0])))) PF) (PR 0 0))) PF) PF)) PF)
private theorem t414_ok : checkShortTree certSigmaS1Tbl st_1889 0 F [T,T,F,F] t414 = true := rfl
private def t411 : ShortTree := SN (some h412) t413 t414
private theorem t411_ok : checkShortTree certSigmaS1Tbl st_1889 0 F [T,F,F] t411 = true := checkShortTree_node_of h412_ok t413_ok t414_ok
private def t408 : ShortTree := SN (some h409) t410 t411
private theorem t408_ok : checkShortTree certSigmaS1Tbl st_1889 0 F [F,F] t408 = true := checkShortTree_node_of h409_ok t410_ok t411_ok
private def t415 : ShortTree := (PR 0 0)
private theorem t415_ok : checkShortTree certSigmaS1Tbl st_1889 0 F [T,F] t415 = true := rfl
private def t406 : ShortTree := SN (some h407) t408 t415
private theorem t406_ok : checkShortTree certSigmaS1Tbl st_1889 0 F [F] t406 = true := checkShortTree_node_of h407_ok t408_ok t415_ok
private def t416 : ShortTree := (PR 0 0)
private theorem t416_ok : checkShortTree certSigmaS1Tbl st_1889 0 F [T] t416 = true := rfl
private def t405 : ShortTree := SN none t406 t416
private theorem t405_ok : checkShortTree certSigmaS1Tbl st_1889 0 F [] t405 = true := checkShortTree_node_of rfl t406_ok t416_ok
private theorem st_1889_ok : ∃ st mv, certSigmaS1Tbl.get 1889 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1889) (mv := MF 0 F (LS (SW 2136 0 1 0 0 [0,1,2,3,4,5,6])) t405) rfl (checkSigmaMove_freeze_of rfl rfl t405_ok)

private def st_1890 : SState := (SS [(SF [0] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T] [T,F,T,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T])] 0)
private def h419 : HereWit := (DF 0)
private theorem h419_ok : checkHereWit certSigmaS1Tbl st_1890 0 [F] h419 = true := rfl
private def h421 : HereWit := (DF 1)
private theorem h421_ok : checkHereWit certSigmaS1Tbl st_1890 0 [F,F] h421 = true := rfl
private def t422 : ShortTree := PF
private theorem t422_ok : checkShortTree certSigmaS1Tbl st_1890 0 F [F,F,F] t422 = true := rfl
private def h424 : HereWit := (DF 0)
private theorem h424_ok : checkHereWit certSigmaS1Tbl st_1890 0 [T,F,F] h424 = true := rfl
private def t425 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 3)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SL (HS (SW 2137 1 0 0 0 [1,0,2]))) PF))) PF) PF))) PF)
private theorem t425_ok : checkShortTree certSigmaS1Tbl st_1890 0 F [F,T,F,F] t425 = true := rfl
private def t426 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PR 1 0) (PR 0 0))) PF) PF)) PF)
private theorem t426_ok : checkShortTree certSigmaS1Tbl st_1890 0 F [T,T,F,F] t426 = true := rfl
private def t423 : ShortTree := SN (some h424) t425 t426
private theorem t423_ok : checkShortTree certSigmaS1Tbl st_1890 0 F [T,F,F] t423 = true := checkShortTree_node_of h424_ok t425_ok t426_ok
private def t420 : ShortTree := SN (some h421) t422 t423
private theorem t420_ok : checkShortTree certSigmaS1Tbl st_1890 0 F [F,F] t420 = true := checkShortTree_node_of h421_ok t422_ok t423_ok
private def t427 : ShortTree := (PR 0 0)
private theorem t427_ok : checkShortTree certSigmaS1Tbl st_1890 0 F [T,F] t427 = true := rfl
private def t418 : ShortTree := SN (some h419) t420 t427
private theorem t418_ok : checkShortTree certSigmaS1Tbl st_1890 0 F [F] t418 = true := checkShortTree_node_of h419_ok t420_ok t427_ok
private def t428 : ShortTree := (PR 0 0)
private theorem t428_ok : checkShortTree certSigmaS1Tbl st_1890 0 F [T] t428 = true := rfl
private def t417 : ShortTree := SN none t418 t428
private theorem t417_ok : checkShortTree certSigmaS1Tbl st_1890 0 F [] t417 = true := checkShortTree_node_of rfl t418_ok t428_ok
private theorem st_1890_ok : ∃ st mv, certSigmaS1Tbl.get 1890 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1890) (mv := MF 0 F (LS (SW 2138 0 1 0 0 [0,1,2,3,4,5,6])) t417) rfl (checkSigmaMove_freeze_of rfl rfl t417_ok)

private def st_1891 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T] [T,F,T,T,F,F,T,T]),(SF [0,0] [[T,F,T,T,F,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,T] [T,F,T,T,F,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T,T,F,F,T,T] [T,F,T,T,F,F,T,T])] 1)
private def h431 : HereWit := (DF 4)
private theorem h431_ok : checkHereWit certSigmaS1Tbl st_1891 1 [F] h431 = true := rfl
private def h433 : HereWit := (DF 4)
private theorem h433_ok : checkHereWit certSigmaS1Tbl st_1891 1 [F,F] h433 = true := rfl
private def t434 : ShortTree := PF
private theorem t434_ok : checkShortTree certSigmaS1Tbl st_1891 1 T [F,F,F] t434 = true := rfl
private def h436 : HereWit := (DF 4)
private theorem h436_ok : checkHereWit certSigmaS1Tbl st_1891 1 [F,F,T] h436 = true := rfl
private def h438 : HereWit := (DF 4)
private theorem h438_ok : checkHereWit certSigmaS1Tbl st_1891 1 [F,F,T,F] h438 = true := rfl
private def t439 : ShortTree := (SN (some (HS (SW 1850 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1858 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SL (DF 4))) PF) PF))) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 4)) PF) PF)) PF) PF)))
private theorem t439_ok : checkShortTree certSigmaS1Tbl st_1891 1 T [F,F,T,F,F] t439 = true := rfl
private def t440 : ShortTree := (PL 4 0)
private theorem t440_ok : checkShortTree certSigmaS1Tbl st_1891 1 T [F,F,T,F,T] t440 = true := rfl
private def t437 : ShortTree := SN (some h438) t439 t440
private theorem t437_ok : checkShortTree certSigmaS1Tbl st_1891 1 T [F,F,T,F] t437 = true := checkShortTree_node_of h438_ok t439_ok t440_ok
private def t441 : ShortTree := (PL 4 0)
private theorem t441_ok : checkShortTree certSigmaS1Tbl st_1891 1 T [F,F,T,T] t441 = true := rfl
private def t435 : ShortTree := SN (some h436) t437 t441
private theorem t435_ok : checkShortTree certSigmaS1Tbl st_1891 1 T [F,F,T] t435 = true := checkShortTree_node_of h436_ok t437_ok t441_ok
private def t432 : ShortTree := SN (some h433) t434 t435
private theorem t432_ok : checkShortTree certSigmaS1Tbl st_1891 1 T [F,F] t432 = true := checkShortTree_node_of h433_ok t434_ok t435_ok
private def t442 : ShortTree := (PL 4 0)
private theorem t442_ok : checkShortTree certSigmaS1Tbl st_1891 1 T [F,T] t442 = true := rfl
private def t430 : ShortTree := SN (some h431) t432 t442
private theorem t430_ok : checkShortTree certSigmaS1Tbl st_1891 1 T [F] t430 = true := checkShortTree_node_of h431_ok t432_ok t442_ok
private def t443 : ShortTree := (PL 4 0)
private theorem t443_ok : checkShortTree certSigmaS1Tbl st_1891 1 T [T] t443 = true := rfl
private def t429 : ShortTree := SN none t430 t443
private theorem t429_ok : checkShortTree certSigmaS1Tbl st_1891 1 T [] t429 = true := checkShortTree_node_of rfl t430_ok t443_ok
private theorem st_1891_ok : ∃ st mv, certSigmaS1Tbl.get 1891 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1891) (mv := MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t429) rfl (checkSigmaMove_freeze_of rfl rfl t429_ok)

private def st_1892 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T] [T,F,T,T,F,F,T,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,F,T] [T,F,T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T,T,F,F,T,F,T] [T,F,T,T,F,F,T,F,T])] 1)
private def t444 : ShortTree := (SN none (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1893 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 2)))) PF) PF)) PF) PF))) (PL 2 1)) (PL 2 1)))
private theorem t444_ok : checkShortTree certSigmaS1Tbl st_1892 1 T [] t444 = true := rfl
private theorem st_1892_ok : ∃ st mv, certSigmaS1Tbl.get 1892 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1892) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t444) rfl (checkSigmaMove_freeze_of rfl rfl t444_ok)

private def sl28 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PR 1 0) (PR 0 0)) (PR 0 0)))
]
private theorem sl28_ok : checkSigmaMoveSlice certSigmaS1Tbl 1893 sl28 = true := rfl

private def st_1894 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T] [T,F,T,T,F,F,T,F,T,T]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,F,T,T] [T,F,T,T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T,T,F,F,T,F,T,T] [T,F,T,T,F,F,T,F,T,T])] 1)
private def t445 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1881 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SL (DF 4))) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)) PF) PF))) (PL 4 0)) (PL 4 0))
private theorem t445_ok : checkShortTree certSigmaS1Tbl st_1894 1 T [] t445 = true := rfl
private theorem st_1894_ok : ∃ st mv, certSigmaS1Tbl.get 1894 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1894) (mv := MF 1 T (LD (BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t445) rfl (checkSigmaMove_freeze_of rfl rfl t445_ok)

private def st_1895 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T,T,F,F,T,F,T,T,F,F,T] [T,F,T,T,F,F,T,F,T,T,F,F,T])] 1)
private def t446 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (HS (SW 1896 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SL (DF 4)) PF) (SN (some (DF 2)) (SL (DF 4)) PF))) PF) PF))) PF) (PR 4 0))) (PR 4 0)) (PR 4 0))
private theorem t446_ok : checkShortTree certSigmaS1Tbl st_1895 1 F [] t446 = true := rfl
private theorem st_1895_ok : ∃ st mv, certSigmaS1Tbl.get 1895 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1895) (mv := MF 1 F (LS (SW 2139 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t446) rfl (checkSigmaMove_freeze_of rfl rfl t446_ok)

private def sl29 : List SigmaMove := [
  (MF 0 T (LS (SW 2140 0 1 0 0 [0,1,2,3,4,5,6])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 1 0))) (PL 0 0)) (PL 0 0))) (PL 0 0)) (PL 0 0))))
]
private theorem sl29_ok : checkSigmaMoveSlice certSigmaS1Tbl 1896 sl29 = true := rfl

private def st_1897 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F,T,T] [T,F,T,T,F,F,T,F,T,T,F,F,T,T]),(SF [0,0] [[T,F,T,T,F,F,T,F,T,T,F,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,F,T,T,F,F,T,T] [T,F,T,T,F,F,T,F,T,T,F,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,F,T,T,F,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T,T,F,F,T,F,T,T,F,F,T,T] [T,F,T,T,F,F,T,F,T,T,F,F,T,T])] 1)
private def t448 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (HS (SW 1851 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SL (HS (SW 1862 0 2 0 0 [4,0,2,1,3,5,6]))) PF) (SN (some (DF 2)) (SL (DF 4)) PF))) PF) PF))) PF) (PR 4 0))) (PR 4 0))
private theorem t448_ok : checkShortTree certSigmaS1Tbl st_1897 1 F [F] t448 = true := rfl
private def t449 : ShortTree := (PR 4 0)
private theorem t449_ok : checkShortTree certSigmaS1Tbl st_1897 1 F [T] t449 = true := rfl
private def t447 : ShortTree := SN none t448 t449
private theorem t447_ok : checkShortTree certSigmaS1Tbl st_1897 1 F [] t447 = true := checkShortTree_node_of rfl t448_ok t449_ok
private theorem st_1897_ok : ∃ st mv, certSigmaS1Tbl.get 1897 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1897) (mv := MF 1 F (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t447) rfl (checkSigmaMove_freeze_of rfl rfl t447_ok)

private def st_1898 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T,T,F,F,T,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T])] 1)
private def h452 : HereWit := (DF 4)
private theorem h452_ok : checkHereWit certSigmaS1Tbl st_1898 1 [F] h452 = true := rfl
private def h454 : HereWit := (HS (SW 1842 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h454_ok : checkHereWit certSigmaS1Tbl st_1898 1 [F,F] h454 = true := rfl
private def t455 : ShortTree := PF
private theorem t455_ok : checkShortTree certSigmaS1Tbl st_1898 1 F [F,F,F] t455 = true := rfl
private def h457 : HereWit := (DF 4)
private theorem h457_ok : checkHereWit certSigmaS1Tbl st_1898 1 [T,F,F] h457 = true := rfl
private def t458 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 2)) (SL (DF 4)) PF))) PF) PF))) PF)
private theorem t458_ok : checkShortTree certSigmaS1Tbl st_1898 1 F [F,T,F,F] t458 = true := rfl
private def t459 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1868 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 4))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t459_ok : checkShortTree certSigmaS1Tbl st_1898 1 F [T,T,F,F] t459 = true := rfl
private def t456 : ShortTree := SN (some h457) t458 t459
private theorem t456_ok : checkShortTree certSigmaS1Tbl st_1898 1 F [T,F,F] t456 = true := checkShortTree_node_of h457_ok t458_ok t459_ok
private def t453 : ShortTree := SN (some h454) t455 t456
private theorem t453_ok : checkShortTree certSigmaS1Tbl st_1898 1 F [F,F] t453 = true := checkShortTree_node_of h454_ok t455_ok t456_ok
private def t460 : ShortTree := (PR 4 0)
private theorem t460_ok : checkShortTree certSigmaS1Tbl st_1898 1 F [T,F] t460 = true := rfl
private def t451 : ShortTree := SN (some h452) t453 t460
private theorem t451_ok : checkShortTree certSigmaS1Tbl st_1898 1 F [F] t451 = true := checkShortTree_node_of h452_ok t453_ok t460_ok
private def t461 : ShortTree := (PR 4 0)
private theorem t461_ok : checkShortTree certSigmaS1Tbl st_1898 1 F [T] t461 = true := rfl
private def t450 : ShortTree := SN none t451 t461
private theorem t450_ok : checkShortTree certSigmaS1Tbl st_1898 1 F [] t450 = true := checkShortTree_node_of rfl t451_ok t461_ok
private theorem st_1898_ok : ∃ st mv, certSigmaS1Tbl.get 1898 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1898) (mv := MF 1 F (LD (BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t450) rfl (checkSigmaMove_freeze_of rfl rfl t450_ok)

private def st_1899 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T])] 1)
private def h464 : HereWit := (DF 4)
private theorem h464_ok : checkHereWit certSigmaS1Tbl st_1899 1 [F] h464 = true := rfl
private def h466 : HereWit := (DF 4)
private theorem h466_ok : checkHereWit certSigmaS1Tbl st_1899 1 [F,F] h466 = true := rfl
private def t467 : ShortTree := PF
private theorem t467_ok : checkShortTree certSigmaS1Tbl st_1899 1 F [F,F,F] t467 = true := rfl
private def h469 : HereWit := (DF 4)
private theorem h469_ok : checkHereWit certSigmaS1Tbl st_1899 1 [T,F,F] h469 = true := rfl
private def t470 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 2)) (SL (DF 4)) PF))) PF) PF))) PF)
private theorem t470_ok : checkShortTree certSigmaS1Tbl st_1899 1 F [F,T,F,F] t470 = true := rfl
private def t471 : ShortTree := (SN (some (DF 2)) (SN (some (HS (SW 1889 0 2 0 0 [4,0,2,1,3,5,6]))) (PR 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (HS (SW 1900 0 2 0 0 [0,4,1,2,3,6,5])))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t471_ok : checkShortTree certSigmaS1Tbl st_1899 1 F [T,T,F,F] t471 = true := rfl
private def t468 : ShortTree := SN (some h469) t470 t471
private theorem t468_ok : checkShortTree certSigmaS1Tbl st_1899 1 F [T,F,F] t468 = true := checkShortTree_node_of h469_ok t470_ok t471_ok
private def t465 : ShortTree := SN (some h466) t467 t468
private theorem t465_ok : checkShortTree certSigmaS1Tbl st_1899 1 F [F,F] t465 = true := checkShortTree_node_of h466_ok t467_ok t468_ok
private def t472 : ShortTree := (PR 4 0)
private theorem t472_ok : checkShortTree certSigmaS1Tbl st_1899 1 F [T,F] t472 = true := rfl
private def t463 : ShortTree := SN (some h464) t465 t472
private theorem t463_ok : checkShortTree certSigmaS1Tbl st_1899 1 F [F] t463 = true := checkShortTree_node_of h464_ok t465_ok t472_ok
private def t473 : ShortTree := (PR 4 0)
private theorem t473_ok : checkShortTree certSigmaS1Tbl st_1899 1 F [T] t473 = true := rfl
private def t462 : ShortTree := SN none t463 t473
private theorem t462_ok : checkShortTree certSigmaS1Tbl st_1899 1 F [] t462 = true := checkShortTree_node_of rfl t463_ok t473_ok
private theorem st_1899_ok : ∃ st mv, certSigmaS1Tbl.get 1899 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1899) (mv := MF 1 F (LS (SW 2141 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t462) rfl (checkSigmaMove_freeze_of rfl rfl t462_ok)

private def st_1900 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,F,T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T] [T,F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T])] 0)
private def h476 : HereWit := (DF 0)
private theorem h476_ok : checkHereWit certSigmaS1Tbl st_1900 0 [F] h476 = true := rfl
private def h478 : HereWit := (DF 0)
private theorem h478_ok : checkHereWit certSigmaS1Tbl st_1900 0 [F,F] h478 = true := rfl
private def t479 : ShortTree := PF
private theorem t479_ok : checkShortTree certSigmaS1Tbl st_1900 0 F [F,F,F] t479 = true := rfl
private def h481 : HereWit := (DF 0)
private theorem h481_ok : checkHereWit certSigmaS1Tbl st_1900 0 [T,F,F] h481 = true := rfl
private def t482 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF))) PF)
private theorem t482_ok : checkShortTree certSigmaS1Tbl st_1900 0 F [F,T,F,F] t482 = true := rfl
private def t483 : ShortTree := (SN (some (DF 0)) (SN (some (HS (SW 2137 1 0 0 0 [0,1,2]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (PR 0 0))) PF) PF)) PF)
private theorem t483_ok : checkShortTree certSigmaS1Tbl st_1900 0 F [T,T,F,F] t483 = true := rfl
private def t480 : ShortTree := SN (some h481) t482 t483
private theorem t480_ok : checkShortTree certSigmaS1Tbl st_1900 0 F [T,F,F] t480 = true := checkShortTree_node_of h481_ok t482_ok t483_ok
private def t477 : ShortTree := SN (some h478) t479 t480
private theorem t477_ok : checkShortTree certSigmaS1Tbl st_1900 0 F [F,F] t477 = true := checkShortTree_node_of h478_ok t479_ok t480_ok
private def t484 : ShortTree := (PR 0 0)
private theorem t484_ok : checkShortTree certSigmaS1Tbl st_1900 0 F [T,F] t484 = true := rfl
private def t475 : ShortTree := SN (some h476) t477 t484
private theorem t475_ok : checkShortTree certSigmaS1Tbl st_1900 0 F [F] t475 = true := checkShortTree_node_of h476_ok t477_ok t484_ok
private def t485 : ShortTree := (PR 0 0)
private theorem t485_ok : checkShortTree certSigmaS1Tbl st_1900 0 F [T] t485 = true := rfl
private def t474 : ShortTree := SN none t475 t485
private theorem t474_ok : checkShortTree certSigmaS1Tbl st_1900 0 F [] t474 = true := checkShortTree_node_of rfl t475_ok t485_ok
private theorem st_1900_ok : ∃ st mv, certSigmaS1Tbl.get 1900 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1900) (mv := MF 0 F (LS (SW 2142 0 1 0 0 [0,1,2,3,4,5,6])) t474) rfl (checkSigmaMove_freeze_of rfl rfl t474_ok)

private def st_1901 : SState := (SS [(SF [0] [] [T,F,F,T] [T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T] [T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T] [T,T,F,F,T])] 1)
private def lst_1901 : SState := ⟨st_1901.frags, setBit4 st_1901.lmask 1⟩
private def d486_tl : List DesubTree := [(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d486_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1901 A0 0 F 3 d486_tl = true := rfl
private def d487_tl : List DesubTree := [(DG 2 0),(DG 2 0),(BP 1 [(DR 4),(DR 4),(DG 6 0),(DR 4),(BS 0 [(DG 2 1),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d487_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1901 (A0.setP 0 2) 1 T 5 d487_tl = true := rfl
private def d488 : DesubTree := (BP 1 [(DR 4),(DR 4),(DG 6 0),(DR 4),(BS 0 [(DG 2 1),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DR 4)])
private theorem d488_ok : checkDesubTree certSigmaS1Tbl lst_1901 ((A0.setP 0 2).setS 1 4) d488 = true := rfl
private def d487_l4 : List DesubTree := d488 :: d487_tl
private theorem d487_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1901 (A0.setP 0 2) 1 T 4 d487_l4 = true := checkDesubChildren_cons_of d488_ok d487_tl_ok
private def d489 : DesubTree := (DG 2 0)
private theorem d489_ok : checkDesubTree certSigmaS1Tbl lst_1901 ((A0.setP 0 2).setS 1 3) d489 = true := rfl
private def d487_l3 : List DesubTree := d489 :: d487_l4
private theorem d487_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1901 (A0.setP 0 2) 1 T 3 d487_l3 = true := checkDesubChildren_cons_of d489_ok d487_l4_ok
private def d490 : DesubTree := (DG 2 0)
private theorem d490_ok : checkDesubTree certSigmaS1Tbl lst_1901 ((A0.setP 0 2).setS 1 2) d490 = true := rfl
private def d487_l2 : List DesubTree := d490 :: d487_l3
private theorem d487_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1901 (A0.setP 0 2) 1 T 2 d487_l2 = true := checkDesubChildren_cons_of d490_ok d487_l3_ok
private def d491 : DesubTree := (DG 2 0)
private theorem d491_ok : checkDesubTree certSigmaS1Tbl lst_1901 ((A0.setP 0 2).setS 1 1) d491 = true := rfl
private def d487_l1 : List DesubTree := d491 :: d487_l2
private theorem d487_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1901 (A0.setP 0 2) 1 T 1 d487_l1 = true := checkDesubChildren_cons_of d491_ok d487_l2_ok
private def d492 : DesubTree := (DG 2 0)
private theorem d492_ok : checkDesubTree certSigmaS1Tbl lst_1901 ((A0.setP 0 2).setS 1 0) d492 = true := rfl
private def d487_l0 : List DesubTree := d492 :: d487_l1
private theorem d487_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1901 (A0.setP 0 2) 1 T 0 d487_l0 = true := checkDesubChildren_cons_of d492_ok d487_l1_ok
private def d487 : DesubTree := BS 1 d487_l0
private theorem d487_ok : checkDesubTree certSigmaS1Tbl lst_1901 (A0.setP 0 2) d487 = true := checkDesubTree_branchS_of rfl d487_l0_ok
private def d486_l2 : List DesubTree := d487 :: d486_tl
private theorem d486_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1901 A0 0 F 2 d486_l2 = true := checkDesubChildren_cons_of d487_ok d486_tl_ok
private def d493 : DesubTree := (DR 0)
private theorem d493_ok : checkDesubTree certSigmaS1Tbl lst_1901 (A0.setP 0 1) d493 = true := rfl
private def d486_l1 : List DesubTree := d493 :: d486_l2
private theorem d486_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1901 A0 0 F 1 d486_l1 = true := checkDesubChildren_cons_of d493_ok d486_l2_ok
private def d494 : DesubTree := (DR 0)
private theorem d494_ok : checkDesubTree certSigmaS1Tbl lst_1901 (A0.setP 0 0) d494 = true := rfl
private def d486_l0 : List DesubTree := d494 :: d486_l1
private theorem d486_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1901 A0 0 F 0 d486_l0 = true := checkDesubChildren_cons_of d494_ok d486_l1_ok
private def d486 : DesubTree := BP 0 d486_l0
private theorem d486_ok : checkDesubTree certSigmaS1Tbl lst_1901 A0 d486 = true := checkDesubTree_branchP_of rfl d486_l0_ok
private def h497 : HereWit := (HS (SW 1838 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h497_ok : checkHereWit certSigmaS1Tbl st_1901 1 [F] h497 = true := rfl
private def h499 : HereWit := (HS (SW 1841 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h499_ok : checkHereWit certSigmaS1Tbl st_1901 1 [F,F] h499 = true := rfl
private def t500 : ShortTree := PF
private theorem t500_ok : checkShortTree certSigmaS1Tbl st_1901 1 F [F,F,F] t500 = true := rfl
private def h502 : HereWit := (DF 4)
private theorem h502_ok : checkHereWit certSigmaS1Tbl st_1901 1 [T,F,F] h502 = true := rfl
private def t503 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 6)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 2)) (SL (DF 6)) PF))) PF) PF))) PF)
private theorem t503_ok : checkShortTree certSigmaS1Tbl st_1901 1 F [F,T,F,F] t503 = true := rfl
private def t504 : ShortTree := (SN (some (DF 2)) (SN (some (DF 6)) (PR 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1869 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 6))) PF) (SN (some (DF 2)) (SN (some (DF 6)) PF (SL (DF 2))) PF))) PF) PF)) PF)
private theorem t504_ok : checkShortTree certSigmaS1Tbl st_1901 1 F [T,T,F,F] t504 = true := rfl
private def t501 : ShortTree := SN (some h502) t503 t504
private theorem t501_ok : checkShortTree certSigmaS1Tbl st_1901 1 F [T,F,F] t501 = true := checkShortTree_node_of h502_ok t503_ok t504_ok
private def t498 : ShortTree := SN (some h499) t500 t501
private theorem t498_ok : checkShortTree certSigmaS1Tbl st_1901 1 F [F,F] t498 = true := checkShortTree_node_of h499_ok t500_ok t501_ok
private def h506 : HereWit := (DF 2)
private theorem h506_ok : checkHereWit certSigmaS1Tbl st_1901 1 [T,F] h506 = true := rfl
private def h508 : HereWit := (DF 2)
private theorem h508_ok : checkHereWit certSigmaS1Tbl st_1901 1 [F,T,F] h508 = true := rfl
private def t509 : ShortTree := (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 6)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SL (DF 4))) PF) PF))) PF) (SN (some (DF 2)) (SN (some (DF 6)) (PR 2 2) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 2)) (SL (DF 2)) PF)) PF) PF)) PF)))
private theorem t509_ok : checkShortTree certSigmaS1Tbl st_1901 1 F [F,F,T,F] t509 = true := rfl
private def t510 : ShortTree := PF
private theorem t510_ok : checkShortTree certSigmaS1Tbl st_1901 1 F [T,F,T,F] t510 = true := rfl
private def t507 : ShortTree := SN (some h508) t509 t510
private theorem t507_ok : checkShortTree certSigmaS1Tbl st_1901 1 F [F,T,F] t507 = true := checkShortTree_node_of h508_ok t509_ok t510_ok
private def t511 : ShortTree := (PR 2 2)
private theorem t511_ok : checkShortTree certSigmaS1Tbl st_1901 1 F [T,T,F] t511 = true := rfl
private def t505 : ShortTree := SN (some h506) t507 t511
private theorem t505_ok : checkShortTree certSigmaS1Tbl st_1901 1 F [T,F] t505 = true := checkShortTree_node_of h506_ok t507_ok t511_ok
private def t496 : ShortTree := SN (some h497) t498 t505
private theorem t496_ok : checkShortTree certSigmaS1Tbl st_1901 1 F [F] t496 = true := checkShortTree_node_of h497_ok t498_ok t505_ok
private def t512 : ShortTree := (PR 4 0)
private theorem t512_ok : checkShortTree certSigmaS1Tbl st_1901 1 F [T] t512 = true := rfl
private def t495 : ShortTree := SN none t496 t512
private theorem t495_ok : checkShortTree certSigmaS1Tbl st_1901 1 F [] t495 = true := checkShortTree_node_of rfl t496_ok t512_ok
private theorem st_1901_ok : ∃ st mv, certSigmaS1Tbl.get 1901 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1901) (mv := MF 1 F (LD d486) t495) rfl (checkSigmaMove_freeze_of rfl d486_ok t495_ok)

private def st_1902 : SState := (SS [(SF [0] [] [T,F,F,T,T] [T,T,F,F,T,T]),(SF [0,0] [[T,T,F,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,T] [T,T,F,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T] [T,T,F,F,T,T])] 1)
private def h515 : HereWit := (DF 4)
private theorem h515_ok : checkHereWit certSigmaS1Tbl st_1902 1 [F] h515 = true := rfl
private def h517 : HereWit := (DF 4)
private theorem h517_ok : checkHereWit certSigmaS1Tbl st_1902 1 [F,F] h517 = true := rfl
private def t518 : ShortTree := PF
private theorem t518_ok : checkShortTree certSigmaS1Tbl st_1902 1 T [F,F,F] t518 = true := rfl
private def t519 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 4)) PF) PF)) PF) PF))) (PL 4 0)) (PL 4 0))
private theorem t519_ok : checkShortTree certSigmaS1Tbl st_1902 1 T [F,F,T] t519 = true := rfl
private def t516 : ShortTree := SN (some h517) t518 t519
private theorem t516_ok : checkShortTree certSigmaS1Tbl st_1902 1 T [F,F] t516 = true := checkShortTree_node_of h517_ok t518_ok t519_ok
private def t520 : ShortTree := (PL 4 0)
private theorem t520_ok : checkShortTree certSigmaS1Tbl st_1902 1 T [F,T] t520 = true := rfl
private def t514 : ShortTree := SN (some h515) t516 t520
private theorem t514_ok : checkShortTree certSigmaS1Tbl st_1902 1 T [F] t514 = true := checkShortTree_node_of h515_ok t516_ok t520_ok
private def t521 : ShortTree := (PL 4 0)
private theorem t521_ok : checkShortTree certSigmaS1Tbl st_1902 1 T [T] t521 = true := rfl
private def t513 : ShortTree := SN none t514 t521
private theorem t513_ok : checkShortTree certSigmaS1Tbl st_1902 1 T [] t513 = true := checkShortTree_node_of rfl t514_ok t521_ok
private theorem st_1902_ok : ∃ st mv, certSigmaS1Tbl.get 1902 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1902) (mv := MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t513) rfl (checkSigmaMove_freeze_of rfl rfl t513_ok)

private def st_1903 : SState := (SS [(SF [0] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,T] [T,T,F,F,T,F,T])] 1)
private def t522 : ShortTree := (SN none (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PL 6 1) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (HS (SW 1904 0 2 0 0 [0,4,1,2,3,6,5]))) (SL (DF 2)))) PF) PF)) PF) PF))) (PL 2 1)) (PL 2 1)))
private theorem t522_ok : checkShortTree certSigmaS1Tbl st_1903 1 T [] t522 = true := rfl
private theorem st_1903_ok : ∃ st mv, certSigmaS1Tbl.get 1903 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1903) (mv := MF 1 T (LS (SW 2143 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t522) rfl (checkSigmaMove_freeze_of rfl rfl t522_ok)

private def sl30 : List SigmaMove := [
  (MF 0 F (LS (SW 2144 0 1 0 0 [0,1,2,3,4,5,6])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (PR 0 0))) PF) (PR 0 0))) (PR 0 0)))
]
private theorem sl30_ok : checkSigmaMoveSlice certSigmaS1Tbl 1904 sl30 = true := rfl

private def st_1905 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,F,T] [T,T,F,F,T,F,F,T])] 1)
private def h525 : HereWit := (DF 4)
private theorem h525_ok : checkHereWit certSigmaS1Tbl st_1905 1 [F] h525 = true := rfl
private def h527 : HereWit := (DF 4)
private theorem h527_ok : checkHereWit certSigmaS1Tbl st_1905 1 [F,F] h527 = true := rfl
private def t528 : ShortTree := PF
private theorem t528_ok : checkShortTree certSigmaS1Tbl st_1905 1 F [F,F,F] t528 = true := rfl
private def h530 : HereWit := (DF 4)
private theorem h530_ok : checkHereWit certSigmaS1Tbl st_1905 1 [T,F,F] h530 = true := rfl
private def t531 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 2)) (SL (DF 6)) PF))) PF) PF))) PF)
private theorem t531_ok : checkShortTree certSigmaS1Tbl st_1905 1 F [F,T,F,F] t531 = true := rfl
private def t532 : ShortTree := (SN (some (DF 2)) (SN (some (HS (SW 1888 0 2 0 0 [4,0,2,1,3,5,6]))) (PR 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 4))) PF) (SN (some (DF 2)) (SN (some (HS (SW 1896 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SL (DF 2))) PF))) PF) PF)) PF)
private theorem t532_ok : checkShortTree certSigmaS1Tbl st_1905 1 F [T,T,F,F] t532 = true := rfl
private def t529 : ShortTree := SN (some h530) t531 t532
private theorem t529_ok : checkShortTree certSigmaS1Tbl st_1905 1 F [T,F,F] t529 = true := checkShortTree_node_of h530_ok t531_ok t532_ok
private def t526 : ShortTree := SN (some h527) t528 t529
private theorem t526_ok : checkShortTree certSigmaS1Tbl st_1905 1 F [F,F] t526 = true := checkShortTree_node_of h527_ok t528_ok t529_ok
private def t533 : ShortTree := (PR 4 0)
private theorem t533_ok : checkShortTree certSigmaS1Tbl st_1905 1 F [T,F] t533 = true := rfl
private def t524 : ShortTree := SN (some h525) t526 t533
private theorem t524_ok : checkShortTree certSigmaS1Tbl st_1905 1 F [F] t524 = true := checkShortTree_node_of h525_ok t526_ok t533_ok
private def t534 : ShortTree := (PR 4 0)
private theorem t534_ok : checkShortTree certSigmaS1Tbl st_1905 1 F [T] t534 = true := rfl
private def t523 : ShortTree := SN none t524 t534
private theorem t523_ok : checkShortTree certSigmaS1Tbl st_1905 1 F [] t523 = true := checkShortTree_node_of rfl t524_ok t534_ok
private theorem st_1905_ok : ∃ st mv, certSigmaS1Tbl.get 1905 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1905) (mv := MF 1 F (LS (SW 2145 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t523) rfl (checkSigmaMove_freeze_of rfl rfl t523_ok)

private def st_1906 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,T] [T,T,F,F,T,F,F,T,T]),(SF [0,0] [[T,T,F,F,T,F,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,F,T,T] [T,T,F,F,T,F,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,F,T,T] [T,T,F,F,T,F,F,T,T])] 1)
private def t535 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t535_ok : checkShortTree certSigmaS1Tbl st_1906 1 T [] t535 = true := rfl
private theorem st_1906_ok : ∃ st mv, certSigmaS1Tbl.get 1906 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1906) (mv := MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t535) rfl (checkSigmaMove_freeze_of rfl rfl t535_ok)

private def st_1907 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T] [T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,F,T,F,T] [T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,F,T,F,T] [T,T,F,F,T,F,F,T,F,T])] 1)
private def t537 : ShortTree := (PL 4 0)
private theorem t537_ok : checkShortTree certSigmaS1Tbl st_1907 1 T [F] t537 = true := rfl
private def h539 : HereWit := (DF 2)
private theorem h539_ok : checkHereWit certSigmaS1Tbl st_1907 1 [T] h539 = true := rfl
private def h541 : HereWit := (DF 2)
private theorem h541_ok : checkHereWit certSigmaS1Tbl st_1907 1 [T,F] h541 = true := rfl
private def h543 : HereWit := (DF 4)
private theorem h543_ok : checkHereWit certSigmaS1Tbl st_1907 1 [T,F,F] h543 = true := rfl
private def t544 : ShortTree := PF
private theorem t544_ok : checkShortTree certSigmaS1Tbl st_1907 1 T [T,F,F,F] t544 = true := rfl
private def h546 : HereWit := (DF 4)
private theorem h546_ok : checkHereWit certSigmaS1Tbl st_1907 1 [T,F,F,T] h546 = true := rfl
private def t547 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1908 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 4)) (PL 2 1) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)))
private theorem t547_ok : checkShortTree certSigmaS1Tbl st_1907 1 T [T,F,F,T,F] t547 = true := rfl
private def t548 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 4)) (PL 4 0) (SL (DF 2)))) PF) PF)) PF) PF)
private theorem t548_ok : checkShortTree certSigmaS1Tbl st_1907 1 T [T,F,F,T,T] t548 = true := rfl
private def t545 : ShortTree := SN (some h546) t547 t548
private theorem t545_ok : checkShortTree certSigmaS1Tbl st_1907 1 T [T,F,F,T] t545 = true := checkShortTree_node_of h546_ok t547_ok t548_ok
private def t542 : ShortTree := SN (some h543) t544 t545
private theorem t542_ok : checkShortTree certSigmaS1Tbl st_1907 1 T [T,F,F] t542 = true := checkShortTree_node_of h543_ok t544_ok t545_ok
private def t549 : ShortTree := (PL 2 1)
private theorem t549_ok : checkShortTree certSigmaS1Tbl st_1907 1 T [T,F,T] t549 = true := rfl
private def t540 : ShortTree := SN (some h541) t542 t549
private theorem t540_ok : checkShortTree certSigmaS1Tbl st_1907 1 T [T,F] t540 = true := checkShortTree_node_of h541_ok t542_ok t549_ok
private def t550 : ShortTree := (PL 2 1)
private theorem t550_ok : checkShortTree certSigmaS1Tbl st_1907 1 T [T,T] t550 = true := rfl
private def t538 : ShortTree := SN (some h539) t540 t550
private theorem t538_ok : checkShortTree certSigmaS1Tbl st_1907 1 T [T] t538 = true := checkShortTree_node_of h539_ok t540_ok t550_ok
private def t536 : ShortTree := SN none t537 t538
private theorem t536_ok : checkShortTree certSigmaS1Tbl st_1907 1 T [] t536 = true := checkShortTree_node_of rfl t537_ok t538_ok
private theorem st_1907_ok : ∃ st mv, certSigmaS1Tbl.get 1907 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1907) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t536) rfl (checkSigmaMove_freeze_of rfl rfl t536_ok)

private def sl31 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PR 1 0) (PR 0 0)) (PR 0 0)))
]
private theorem sl31_ok : checkSigmaMoveSlice certSigmaS1Tbl 1908 sl31 = true := rfl

private def st_1909 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T] [T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T] [T,T,F,F,T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,F,T,F,T,T] [T,T,F,F,T,F,F,T,F,T,T])] 1)
private def h553 : HereWit := (DF 4)
private theorem h553_ok : checkHereWit certSigmaS1Tbl st_1909 1 [F] h553 = true := rfl
private def h555 : HereWit := (DF 4)
private theorem h555_ok : checkHereWit certSigmaS1Tbl st_1909 1 [F,F] h555 = true := rfl
private def t556 : ShortTree := PF
private theorem t556_ok : checkShortTree certSigmaS1Tbl st_1909 1 T [F,F,F] t556 = true := rfl
private def h558 : HereWit := (DF 4)
private theorem h558_ok : checkHereWit certSigmaS1Tbl st_1909 1 [F,F,T] h558 = true := rfl
private def t559 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1870 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 4)) PF) PF))) PF) PF)))
private theorem t559_ok : checkShortTree certSigmaS1Tbl st_1909 1 T [F,F,T,F] t559 = true := rfl
private def t560 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)) PF) PF)
private theorem t560_ok : checkShortTree certSigmaS1Tbl st_1909 1 T [F,F,T,T] t560 = true := rfl
private def t557 : ShortTree := SN (some h558) t559 t560
private theorem t557_ok : checkShortTree certSigmaS1Tbl st_1909 1 T [F,F,T] t557 = true := checkShortTree_node_of h558_ok t559_ok t560_ok
private def t554 : ShortTree := SN (some h555) t556 t557
private theorem t554_ok : checkShortTree certSigmaS1Tbl st_1909 1 T [F,F] t554 = true := checkShortTree_node_of h555_ok t556_ok t557_ok
private def t561 : ShortTree := (PL 4 0)
private theorem t561_ok : checkShortTree certSigmaS1Tbl st_1909 1 T [F,T] t561 = true := rfl
private def t552 : ShortTree := SN (some h553) t554 t561
private theorem t552_ok : checkShortTree certSigmaS1Tbl st_1909 1 T [F] t552 = true := checkShortTree_node_of h553_ok t554_ok t561_ok
private def t562 : ShortTree := (PL 4 0)
private theorem t562_ok : checkShortTree certSigmaS1Tbl st_1909 1 T [T] t562 = true := rfl
private def t551 : ShortTree := SN none t552 t562
private theorem t551_ok : checkShortTree certSigmaS1Tbl st_1909 1 T [] t551 = true := checkShortTree_node_of rfl t552_ok t562_ok
private theorem st_1909_ok : ∃ st mv, certSigmaS1Tbl.get 1909 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1909) (mv := MF 1 T (LD (BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t551) rfl (checkSigmaMove_freeze_of rfl rfl t551_ok)

private def st_1910 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,F,T,T,F,F,T])] 1)
private def h565 : HereWit := (DF 4)
private theorem h565_ok : checkHereWit certSigmaS1Tbl st_1910 1 [F] h565 = true := rfl
private def h567 : HereWit := (DF 4)
private theorem h567_ok : checkHereWit certSigmaS1Tbl st_1910 1 [F,F] h567 = true := rfl
private def t568 : ShortTree := PF
private theorem t568_ok : checkShortTree certSigmaS1Tbl st_1910 1 F [F,F,F] t568 = true := rfl
private def h570 : HereWit := (DF 4)
private theorem h570_ok : checkHereWit certSigmaS1Tbl st_1910 1 [T,F,F] h570 = true := rfl
private def t571 : ShortTree := (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 6)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 2)) (SL (HS (SW 1900 0 2 0 0 [4,0,2,1,3,5,6]))) PF))) PF) PF))) PF)
private theorem t571_ok : checkShortTree certSigmaS1Tbl st_1910 1 F [F,T,F,F] t571 = true := rfl
private def t572 : ShortTree := (SN (some (DF 2)) (SN (some (HS (SW 1890 0 2 0 0 [4,0,2,1,3,5,6]))) (PR 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 2))) PF))) PF) PF)) PF)
private theorem t572_ok : checkShortTree certSigmaS1Tbl st_1910 1 F [T,T,F,F] t572 = true := rfl
private def t569 : ShortTree := SN (some h570) t571 t572
private theorem t569_ok : checkShortTree certSigmaS1Tbl st_1910 1 F [T,F,F] t569 = true := checkShortTree_node_of h570_ok t571_ok t572_ok
private def t566 : ShortTree := SN (some h567) t568 t569
private theorem t566_ok : checkShortTree certSigmaS1Tbl st_1910 1 F [F,F] t566 = true := checkShortTree_node_of h567_ok t568_ok t569_ok
private def t573 : ShortTree := (PR 4 0)
private theorem t573_ok : checkShortTree certSigmaS1Tbl st_1910 1 F [T,F] t573 = true := rfl
private def t564 : ShortTree := SN (some h565) t566 t573
private theorem t564_ok : checkShortTree certSigmaS1Tbl st_1910 1 F [F] t564 = true := checkShortTree_node_of h565_ok t566_ok t573_ok
private def t574 : ShortTree := (PR 4 0)
private theorem t574_ok : checkShortTree certSigmaS1Tbl st_1910 1 F [T] t574 = true := rfl
private def t563 : ShortTree := SN none t564 t574
private theorem t563_ok : checkShortTree certSigmaS1Tbl st_1910 1 F [] t563 = true := checkShortTree_node_of rfl t564_ok t574_ok
private theorem st_1910_ok : ∃ st mv, certSigmaS1Tbl.get 1910 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1910) (mv := MF 1 F (LS (SW 2146 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t563) rfl (checkSigmaMove_freeze_of rfl rfl t563_ok)

private def st_1911 : SState := (SS [(SF [0] [] [T,F,F,T,F,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,F,T,T,F,F,T] [T,T,F,F,T,F,F,T,T,F,F,T])] 1)
private def t575 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SL (DF 2)))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t575_ok : checkShortTree certSigmaS1Tbl st_1911 1 T [] t575 = true := rfl
private theorem st_1911_ok : ∃ st mv, certSigmaS1Tbl.get 1911 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1911) (mv := MF 1 T (LD (BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t575) rfl (checkSigmaMove_freeze_of rfl rfl t575_ok)

private def st_1912 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T] [T,T,F,F,T,F,T,T]),(SF [0,0] [[T,T,F,F,T,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T,T] [T,T,F,F,T,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,T,T] [T,T,F,F,T,F,T,T])] 1)
private def t576 : ShortTree := (SN none (SN (some (DF 4)) (PR 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1884 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SL (DF 4))) PF) PF))) PF) (PR 4 0))) PF) (PR 2 2))) (PR 4 0))
private theorem t576_ok : checkShortTree certSigmaS1Tbl st_1912 1 F [] t576 = true := rfl
private theorem st_1912_ok : ∃ st mv, certSigmaS1Tbl.get 1912 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1912) (mv := MF 1 F (LD (BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t576) rfl (checkSigmaMove_freeze_of rfl rfl t576_ok)

private def st_1913 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T] [T,T,F,F,T,F,T,T,F,F,T])] 1)
private def t577 : ShortTree := (SN none (SN (some (DF 4)) (PR 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (HS (SW 1908 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF) (PR 4 0))) PF) (PR 2 2))) (PR 4 0))
private theorem t577_ok : checkShortTree certSigmaS1Tbl st_1913 1 F [] t577 = true := rfl
private theorem st_1913_ok : ∃ st mv, certSigmaS1Tbl.get 1913 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1913) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) t577) rfl (checkSigmaMove_freeze_of rfl rfl t577_ok)

private def st_1914 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T] [T,T,F,F,T,F,T,T,F,F,T,T]),(SF [0,0] [[T,T,F,F,T,F,T,T,F,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T] [T,T,F,F,T,F,T,T,F,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,F,T,T,F,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T] [T,T,F,F,T,F,T,T,F,F,T,T])] 1)
private def t578 : ShortTree := (SN none (SN (some (DF 4)) (PR 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (HS (SW 1854 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF) (PR 4 0))) PF) (PR 2 2))) (PR 4 0))
private theorem t578_ok : checkShortTree certSigmaS1Tbl st_1914 1 F [] t578 = true := rfl
private theorem st_1914_ok : ∃ st mv, certSigmaS1Tbl.get 1914 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1914) (mv := MF 1 F (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t578) rfl (checkSigmaMove_freeze_of rfl rfl t578_ok)

private def st_1915 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T] [T,T,F,F,T,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F,T] [T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F,T] [T,T,F,F,T,T,F,F,T])] 1)
private def h581 : HereWit := (DF 4)
private theorem h581_ok : checkHereWit certSigmaS1Tbl st_1915 1 [F] h581 = true := rfl
private def t582 : ShortTree := (PR 4 0)
private theorem t582_ok : checkShortTree certSigmaS1Tbl st_1915 1 F [F,F] t582 = true := rfl
private def h584 : HereWit := (DF 2)
private theorem h584_ok : checkHereWit certSigmaS1Tbl st_1915 1 [T,F] h584 = true := rfl
private def h586 : HereWit := (DF 2)
private theorem h586_ok : checkHereWit certSigmaS1Tbl st_1915 1 [F,T,F] h586 = true := rfl
private def h588 : HereWit := (HS (SW 1848 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h588_ok : checkHereWit certSigmaS1Tbl st_1915 1 [F,F,T,F] h588 = true := rfl
private def t589 : ShortTree := PF
private theorem t589_ok : checkShortTree certSigmaS1Tbl st_1915 1 F [F,F,F,T,F] t589 = true := rfl
private def t590 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF) (SN (some (DF 2)) (SN (some (DF 4)) (PR 2 2) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1873 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 2)) (SL (DF 2)) PF)) PF) PF)) PF))
private theorem t590_ok : checkShortTree certSigmaS1Tbl st_1915 1 F [T,F,F,T,F] t590 = true := rfl
private def t587 : ShortTree := SN (some h588) t589 t590
private theorem t587_ok : checkShortTree certSigmaS1Tbl st_1915 1 F [F,F,T,F] t587 = true := checkShortTree_node_of h588_ok t589_ok t590_ok
private def t591 : ShortTree := PF
private theorem t591_ok : checkShortTree certSigmaS1Tbl st_1915 1 F [T,F,T,F] t591 = true := rfl
private def t585 : ShortTree := SN (some h586) t587 t591
private theorem t585_ok : checkShortTree certSigmaS1Tbl st_1915 1 F [F,T,F] t585 = true := checkShortTree_node_of h586_ok t587_ok t591_ok
private def t592 : ShortTree := (PR 2 2)
private theorem t592_ok : checkShortTree certSigmaS1Tbl st_1915 1 F [T,T,F] t592 = true := rfl
private def t583 : ShortTree := SN (some h584) t585 t592
private theorem t583_ok : checkShortTree certSigmaS1Tbl st_1915 1 F [T,F] t583 = true := checkShortTree_node_of h584_ok t585_ok t592_ok
private def t580 : ShortTree := SN (some h581) t582 t583
private theorem t580_ok : checkShortTree certSigmaS1Tbl st_1915 1 F [F] t580 = true := checkShortTree_node_of h581_ok t582_ok t583_ok
private def t593 : ShortTree := (PR 4 0)
private theorem t593_ok : checkShortTree certSigmaS1Tbl st_1915 1 F [T] t593 = true := rfl
private def t579 : ShortTree := SN none t580 t593
private theorem t579_ok : checkShortTree certSigmaS1Tbl st_1915 1 F [] t579 = true := checkShortTree_node_of rfl t580_ok t593_ok
private theorem st_1915_ok : ∃ st mv, certSigmaS1Tbl.get 1915 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1915) (mv := MF 1 F (LD (BS 0 [(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DR 4)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t579) rfl (checkSigmaMove_freeze_of rfl rfl t579_ok)

private def st_1916 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T] [T,T,F,F,T,T,F,F,T,F,F,T])] 1)
private def h596 : HereWit := (HS (SW 1839 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h596_ok : checkHereWit certSigmaS1Tbl st_1916 1 [F] h596 = true := rfl
private def t597 : ShortTree := (PR 4 0)
private theorem t597_ok : checkShortTree certSigmaS1Tbl st_1916 1 F [F,F] t597 = true := rfl
private def h599 : HereWit := (DF 2)
private theorem h599_ok : checkHereWit certSigmaS1Tbl st_1916 1 [T,F] h599 = true := rfl
private def h601 : HereWit := (DF 2)
private theorem h601_ok : checkHereWit certSigmaS1Tbl st_1916 1 [F,T,F] h601 = true := rfl
private def h603 : HereWit := (DF 4)
private theorem h603_ok : checkHereWit certSigmaS1Tbl st_1916 1 [F,F,T,F] h603 = true := rfl
private def t604 : ShortTree := PF
private theorem t604_ok : checkShortTree certSigmaS1Tbl st_1916 1 F [F,F,F,T,F] t604 = true := rfl
private def t605 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) PF) (SN (some (DF 2)) (SN (some (HS (SW 1893 0 2 0 0 [4,0,2,1,3,5,6]))) (PR 2 2) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SL (DF 2)) PF)) PF) PF)) PF))
private theorem t605_ok : checkShortTree certSigmaS1Tbl st_1916 1 F [T,F,F,T,F] t605 = true := rfl
private def t602 : ShortTree := SN (some h603) t604 t605
private theorem t602_ok : checkShortTree certSigmaS1Tbl st_1916 1 F [F,F,T,F] t602 = true := checkShortTree_node_of h603_ok t604_ok t605_ok
private def t606 : ShortTree := PF
private theorem t606_ok : checkShortTree certSigmaS1Tbl st_1916 1 F [T,F,T,F] t606 = true := rfl
private def t600 : ShortTree := SN (some h601) t602 t606
private theorem t600_ok : checkShortTree certSigmaS1Tbl st_1916 1 F [F,T,F] t600 = true := checkShortTree_node_of h601_ok t602_ok t606_ok
private def t607 : ShortTree := (PR 2 2)
private theorem t607_ok : checkShortTree certSigmaS1Tbl st_1916 1 F [T,T,F] t607 = true := rfl
private def t598 : ShortTree := SN (some h599) t600 t607
private theorem t598_ok : checkShortTree certSigmaS1Tbl st_1916 1 F [T,F] t598 = true := checkShortTree_node_of h599_ok t600_ok t607_ok
private def t595 : ShortTree := SN (some h596) t597 t598
private theorem t595_ok : checkShortTree certSigmaS1Tbl st_1916 1 F [F] t595 = true := checkShortTree_node_of h596_ok t597_ok t598_ok
private def t608 : ShortTree := (PR 4 0)
private theorem t608_ok : checkShortTree certSigmaS1Tbl st_1916 1 F [T] t608 = true := rfl
private def t594 : ShortTree := SN none t595 t608
private theorem t594_ok : checkShortTree certSigmaS1Tbl st_1916 1 F [] t594 = true := checkShortTree_node_of rfl t595_ok t608_ok
private theorem st_1916_ok : ∃ st mv, certSigmaS1Tbl.get 1916 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1916) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) t594) rfl (checkSigmaMove_freeze_of rfl rfl t594_ok)

private def st_1917 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,T] [T,T,F,F,T,T,F,F,T,F,F,T,T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,T] [T,T,F,F,T,T,F,F,T,F,F,T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,T] [T,T,F,F,T,T,F,F,T,F,F,T,T])] 1)
private def t609 : ShortTree := (SN none (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SN (some (DF 4)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SL (DF 4))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0)) (PL 4 0))
private theorem t609_ok : checkShortTree certSigmaS1Tbl st_1917 1 T [] t609 = true := rfl
private theorem st_1917_ok : ∃ st mv, certSigmaS1Tbl.get 1917 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1917) (mv := MF 1 T (LD (BS 0 [(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t609) rfl (checkSigmaMove_freeze_of rfl rfl t609_ok)

private def st_1918 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [0,0] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T,F,F,T,T,F,F,T,F,F,T,F,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F,T] [T,T,F,F,T,T,F,F,T,F,F,T,F,T])] 1)
private def t610 : ShortTree := (SN none (SN (some (DF 4)) (PR 4 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (HS (SW 1904 0 2 0 0 [4,0,2,1,3,5,6]))) (PR 4 0) (SN (some (DF 2)) (SN (some (DF 4)) (PR 2 2) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SL (DF 2)) PF)) PF) PF)) PF))) PF) (PR 2 2))) (PR 4 0))
private theorem t610_ok : checkShortTree certSigmaS1Tbl st_1918 1 F [] t610 = true := rfl
private theorem st_1918_ok : ∃ st mv, certSigmaS1Tbl.get 1918 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1918) (mv := MF 1 F (LS (SW 2147 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t610) rfl (checkSigmaMove_freeze_of rfl rfl t610_ok)

private def sl32 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 2)) (PL 1 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) PF) PF))) (SN (some (DF 0)) (PL 1 0) (PL 0 0)))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (SN (some (DF 3)) (PL 1 0) (PL 3 1))))
]
private theorem sl32_ok : checkSigmaMoveSlice certSigmaS1Tbl 1919 sl32 = true := rfl

private def sl33 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 1),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 1 0) (PL 0 0))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl33_ok : checkSigmaMoveSlice certSigmaS1Tbl 1921 sl33 = true := rfl

private def sl34 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(BP 0 [(DR 1),(DG 2 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DR 1),(DG 3 0),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 4)) (SN (some (DF 0)) PF (SN (some (DF 2)) (SN (some (DF 0)) (PL 0 0) (PL 4 1)) (PL 4 1))) (PL 1 0)) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 2),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PL 2 0) (PL 1 0)))
]
private theorem sl34_ok : checkSigmaMoveSlice certSigmaS1Tbl 1923 sl34 = true := rfl

private def sl35 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 2),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (SN (some (DF 1)) (PL 0 0) (SN (some (DF 1)) (PL 1 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 2)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 1 0) (PL 0 0)) (PL 0 0))) PF) PF))) (SN (some (DF 1)) (PL 2 0) (PL 1 0))))
]
private theorem sl35_ok : checkSigmaMoveSlice certSigmaS1Tbl 1925 sl35 = true := rfl

theorem sigmaS1P18_ok :
    ∀ i, 1810 ≤ i → i < 1926 →
      ∃ st mv, certSigmaS1Tbl.get i = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 1871
  · 
    by_cases h1 : i < 1841
    · 
      by_cases h2 : i < 1825
      · 
        by_cases h3 : i < 1817
        · 
          by_cases h4 : i < 1814
          · 
            by_cases h5 : i < 1811
            · exact (by omega : 1810 = i) ▸ st_1810_ok
            · 
              by_cases h6 : i < 1813
              · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 1813; omega)
              · exact (by omega : 1813 = i) ▸ st_1813_ok
          · 
            by_cases h7 : i < 1815
            · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 1815; omega)
            · 
              by_cases h8 : i < 1816
              · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 1816; omega)
              · exact (by omega : 1816 = i) ▸ st_1816_ok
        · 
          by_cases h9 : i < 1820
          · 
            by_cases h10 : i < 1818
            · exact (by omega : 1817 = i) ▸ st_1817_ok
            · 
              by_cases h11 : i < 1819
              · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 1819; omega)
              · exact (by omega : 1819 = i) ▸ st_1819_ok
          · 
            by_cases h12 : i < 1821
            · exact (by omega : 1820 = i) ▸ st_1820_ok
            · 
              by_cases h13 : i < 1824
              · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 1824; omega)
              · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 1825; omega)
      · 
        by_cases h14 : i < 1833
        · 
          by_cases h15 : i < 1828
          · 
            by_cases h16 : i < 1826
            · exact (by omega : 1825 = i) ▸ st_1825_ok
            · 
              by_cases h17 : i < 1827
              · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 1827; omega)
              · exact (by omega : 1827 = i) ▸ st_1827_ok
          · 
            by_cases h18 : i < 1830
            · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 1830; omega)
            · 
              by_cases h19 : i < 1831
              · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 1831; omega)
              · exact sigma_step_of_checkMoveSlice sl9_ok i (by omega) (by change i < 1833; omega)
        · 
          by_cases h20 : i < 1836
          · 
            by_cases h21 : i < 1834
            · exact (by omega : 1833 = i) ▸ st_1833_ok
            · 
              by_cases h22 : i < 1835
              · exact sigma_step_of_checkMoveSlice sl10_ok i (by omega) (by change i < 1835; omega)
              · exact (by omega : 1835 = i) ▸ st_1835_ok
          · 
            by_cases h23 : i < 1838
            · 
              by_cases h24 : i < 1837
              · exact (by omega : 1836 = i) ▸ st_1836_ok
              · exact (by omega : 1837 = i) ▸ st_1837_ok
            · 
              by_cases h25 : i < 1840
              · exact sigma_step_of_checkMoveSlice sl11_ok i (by omega) (by change i < 1840; omega)
              · exact (by omega : 1840 = i) ▸ st_1840_ok
    · 
      by_cases h26 : i < 1856
      · 
        by_cases h27 : i < 1849
        · 
          by_cases h28 : i < 1846
          · 
            by_cases h29 : i < 1843
            · exact sigma_step_of_checkMoveSlice sl12_ok i (by omega) (by change i < 1843; omega)
            · 
              by_cases h30 : i < 1845
              · exact sigma_step_of_checkMoveSlice sl13_ok i (by omega) (by change i < 1845; omega)
              · exact sigma_step_of_checkMoveSlice sl14_ok i (by omega) (by change i < 1846; omega)
          · 
            by_cases h31 : i < 1847
            · exact (by omega : 1846 = i) ▸ st_1846_ok
            · 
              by_cases h32 : i < 1848
              · exact (by omega : 1847 = i) ▸ st_1847_ok
              · exact sigma_step_of_checkMoveSlice sl15_ok i (by omega) (by change i < 1849; omega)
        · 
          by_cases h33 : i < 1853
          · 
            by_cases h34 : i < 1850
            · exact (by omega : 1849 = i) ▸ st_1849_ok
            · 
              by_cases h35 : i < 1852
              · exact sigma_step_of_checkMoveSlice sl16_ok i (by omega) (by change i < 1852; omega)
              · exact sigma_step_of_checkMoveSlice sl17_ok i (by omega) (by change i < 1853; omega)
          · 
            by_cases h36 : i < 1854
            · exact (by omega : 1853 = i) ▸ st_1853_ok
            · 
              by_cases h37 : i < 1855
              · exact sigma_step_of_checkMoveSlice sl18_ok i (by omega) (by change i < 1855; omega)
              · exact (by omega : 1855 = i) ▸ st_1855_ok
      · 
        by_cases h38 : i < 1863
        · 
          by_cases h39 : i < 1860
          · 
            by_cases h40 : i < 1857
            · exact sigma_step_of_checkMoveSlice sl19_ok i (by omega) (by change i < 1857; omega)
            · 
              by_cases h41 : i < 1858
              · exact (by omega : 1857 = i) ▸ st_1857_ok
              · exact sigma_step_of_checkMoveSlice sl20_ok i (by omega) (by change i < 1860; omega)
          · 
            by_cases h42 : i < 1861
            · exact (by omega : 1860 = i) ▸ st_1860_ok
            · 
              by_cases h43 : i < 1862
              · exact (by omega : 1861 = i) ▸ st_1861_ok
              · exact sigma_step_of_checkMoveSlice sl21_ok i (by omega) (by change i < 1863; omega)
        · 
          by_cases h44 : i < 1866
          · 
            by_cases h45 : i < 1864
            · exact (by omega : 1863 = i) ▸ st_1863_ok
            · 
              by_cases h46 : i < 1865
              · exact (by omega : 1864 = i) ▸ st_1864_ok
              · exact (by omega : 1865 = i) ▸ st_1865_ok
          · 
            by_cases h47 : i < 1868
            · 
              by_cases h48 : i < 1867
              · exact (by omega : 1866 = i) ▸ st_1866_ok
              · exact (by omega : 1867 = i) ▸ st_1867_ok
            · 
              by_cases h49 : i < 1870
              · exact sigma_step_of_checkMoveSlice sl22_ok i (by omega) (by change i < 1870; omega)
              · exact sigma_step_of_checkMoveSlice sl23_ok i (by omega) (by change i < 1871; omega)
  · 
    by_cases h50 : i < 1897
    · 
      by_cases h51 : i < 1884
      · 
        by_cases h52 : i < 1877
        · 
          by_cases h53 : i < 1874
          · 
            by_cases h54 : i < 1872
            · exact (by omega : 1871 = i) ▸ st_1871_ok
            · 
              by_cases h55 : i < 1873
              · exact (by omega : 1872 = i) ▸ st_1872_ok
              · exact sigma_step_of_checkMoveSlice sl24_ok i (by omega) (by change i < 1874; omega)
          · 
            by_cases h56 : i < 1875
            · exact (by omega : 1874 = i) ▸ st_1874_ok
            · 
              by_cases h57 : i < 1876
              · exact sigma_step_of_checkMoveSlice sl25_ok i (by omega) (by change i < 1876; omega)
              · exact (by omega : 1876 = i) ▸ st_1876_ok
        · 
          by_cases h58 : i < 1880
          · 
            by_cases h59 : i < 1878
            · exact (by omega : 1877 = i) ▸ st_1877_ok
            · 
              by_cases h60 : i < 1879
              · exact (by omega : 1878 = i) ▸ st_1878_ok
              · exact (by omega : 1879 = i) ▸ st_1879_ok
          · 
            by_cases h61 : i < 1882
            · exact sigma_step_of_checkMoveSlice sl26_ok i (by omega) (by change i < 1882; omega)
            · 
              by_cases h62 : i < 1883
              · exact (by omega : 1882 = i) ▸ st_1882_ok
              · exact (by omega : 1883 = i) ▸ st_1883_ok
      · 
        by_cases h63 : i < 1890
        · 
          by_cases h64 : i < 1887
          · 
            by_cases h65 : i < 1885
            · exact sigma_step_of_checkMoveSlice sl27_ok i (by omega) (by change i < 1885; omega)
            · 
              by_cases h66 : i < 1886
              · exact (by omega : 1885 = i) ▸ st_1885_ok
              · exact (by omega : 1886 = i) ▸ st_1886_ok
          · 
            by_cases h67 : i < 1888
            · exact (by omega : 1887 = i) ▸ st_1887_ok
            · 
              by_cases h68 : i < 1889
              · exact (by omega : 1888 = i) ▸ st_1888_ok
              · exact (by omega : 1889 = i) ▸ st_1889_ok
        · 
          by_cases h69 : i < 1893
          · 
            by_cases h70 : i < 1891
            · exact (by omega : 1890 = i) ▸ st_1890_ok
            · 
              by_cases h71 : i < 1892
              · exact (by omega : 1891 = i) ▸ st_1891_ok
              · exact (by omega : 1892 = i) ▸ st_1892_ok
          · 
            by_cases h72 : i < 1895
            · 
              by_cases h73 : i < 1894
              · exact sigma_step_of_checkMoveSlice sl28_ok i (by omega) (by change i < 1894; omega)
              · exact (by omega : 1894 = i) ▸ st_1894_ok
            · 
              by_cases h74 : i < 1896
              · exact (by omega : 1895 = i) ▸ st_1895_ok
              · exact sigma_step_of_checkMoveSlice sl29_ok i (by omega) (by change i < 1897; omega)
    · 
      by_cases h75 : i < 1910
      · 
        by_cases h76 : i < 1903
        · 
          by_cases h77 : i < 1900
          · 
            by_cases h78 : i < 1898
            · exact (by omega : 1897 = i) ▸ st_1897_ok
            · 
              by_cases h79 : i < 1899
              · exact (by omega : 1898 = i) ▸ st_1898_ok
              · exact (by omega : 1899 = i) ▸ st_1899_ok
          · 
            by_cases h80 : i < 1901
            · exact (by omega : 1900 = i) ▸ st_1900_ok
            · 
              by_cases h81 : i < 1902
              · exact (by omega : 1901 = i) ▸ st_1901_ok
              · exact (by omega : 1902 = i) ▸ st_1902_ok
        · 
          by_cases h82 : i < 1906
          · 
            by_cases h83 : i < 1904
            · exact (by omega : 1903 = i) ▸ st_1903_ok
            · 
              by_cases h84 : i < 1905
              · exact sigma_step_of_checkMoveSlice sl30_ok i (by omega) (by change i < 1905; omega)
              · exact (by omega : 1905 = i) ▸ st_1905_ok
          · 
            by_cases h85 : i < 1908
            · 
              by_cases h86 : i < 1907
              · exact (by omega : 1906 = i) ▸ st_1906_ok
              · exact (by omega : 1907 = i) ▸ st_1907_ok
            · 
              by_cases h87 : i < 1909
              · exact sigma_step_of_checkMoveSlice sl31_ok i (by omega) (by change i < 1909; omega)
              · exact (by omega : 1909 = i) ▸ st_1909_ok
      · 
        by_cases h88 : i < 1916
        · 
          by_cases h89 : i < 1913
          · 
            by_cases h90 : i < 1911
            · exact (by omega : 1910 = i) ▸ st_1910_ok
            · 
              by_cases h91 : i < 1912
              · exact (by omega : 1911 = i) ▸ st_1911_ok
              · exact (by omega : 1912 = i) ▸ st_1912_ok
          · 
            by_cases h92 : i < 1914
            · exact (by omega : 1913 = i) ▸ st_1913_ok
            · 
              by_cases h93 : i < 1915
              · exact (by omega : 1914 = i) ▸ st_1914_ok
              · exact (by omega : 1915 = i) ▸ st_1915_ok
        · 
          by_cases h94 : i < 1919
          · 
            by_cases h95 : i < 1917
            · exact (by omega : 1916 = i) ▸ st_1916_ok
            · 
              by_cases h96 : i < 1918
              · exact (by omega : 1917 = i) ▸ st_1917_ok
              · exact (by omega : 1918 = i) ▸ st_1918_ok
          · 
            by_cases h97 : i < 1923
            · 
              by_cases h98 : i < 1921
              · exact sigma_step_of_checkMoveSlice sl32_ok i (by omega) (by change i < 1921; omega)
              · exact sigma_step_of_checkMoveSlice sl33_ok i (by omega) (by change i < 1923; omega)
            · 
              by_cases h99 : i < 1925
              · exact sigma_step_of_checkMoveSlice sl34_ok i (by omega) (by change i < 1925; omega)
              · exact sigma_step_of_checkMoveSlice sl35_ok i (by omega) (by change i < 1926; omega)

end SigmaS1P18

end XYXAvoid
