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
# Pure-Kernel `W_sigma` Verification Part 8 for `S1` (states 606..704)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS1P8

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

private def st_606 : SState := (SS [(SF [0,1,0] [[F],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,3,0] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[F],[T]] [T] []),(SF [2,3,2] [[T],[T]] [T] []),(SF [3,0,3] [[T],[T]] [T] []),(SF [3,1,3] [[F],[T]] [T] []),(SF [3,2,3] [[T],[T]] [T] [])] 0)
private def t1 : ShortTree := (SN (some (HS (SW 836 1 2 3 0 [0,1,4,3,5,2,7,8,6]))) (PR 0 1) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (HS (SW 837 1 2 3 0 [0,1,4,3,5,2,7,8,6]))) PF (SN (some (HS (SW 838 1 2 3 0 [0,1,4,3,5,2,7,8,6]))) (PR 0 1) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 1) (PR 0 1)) PF))) PF) (PR 1 1)))
private theorem t1_ok : checkShortTree certSigmaS1Tbl st_606 0 F [F] t1 = true := rfl
private def h3 : HereWit := (DF 1)
private theorem h3_ok : checkHereWit certSigmaS1Tbl st_606 0 [T] h3 = true := rfl
private def h5 : HereWit := (DF 0)
private theorem h5_ok : checkHereWit certSigmaS1Tbl st_606 0 [F,T] h5 = true := rfl
private def h7 : HereWit := (HS (SW 839 1 2 3 0 [0,1,4,3,5,2,7,8,6]))
private theorem h7_ok : checkHereWit certSigmaS1Tbl st_606 0 [F,F,T] h7 = true := rfl
private def t8 : ShortTree := PF
private theorem t8_ok : checkShortTree certSigmaS1Tbl st_606 0 F [F,F,F,T] t8 = true := rfl
private def h10 : HereWit := (HS (SW 840 1 2 3 0 [0,1,4,3,5,2,7,8,6]))
private theorem h10_ok : checkHereWit certSigmaS1Tbl st_606 0 [T,F,F,T] h10 = true := rfl
private def t11 : ShortTree := (SN (some (DF 0)) (SN (some (HS (SW 841 1 2 3 0 [0,1,4,3,5,2,7,8,6]))) PF (SN (some (HS (SW 842 1 2 3 0 [0,1,4,3,5,2,7,8,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 843 1 2 3 0 [0,1,4,3,5,2,7,8,6]))) PF (SN (some (HS (SW 844 1 2 3 0 [0,1,4,3,5,2,7,8,6]))) (PR 1 1) (SL (DF 0)))) PF) PF))) PF)
private theorem t11_ok : checkShortTree certSigmaS1Tbl st_606 0 F [F,T,F,F,T] t11 = true := rfl
private def t12 : ShortTree := (SN (some (DF 0)) (SN (some (HS (SW 845 1 2 3 0 [0,1,4,3,5,2,7,8,6]))) (PR 1 1) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 846 1 2 3 0 [0,1,4,3,5,2,7,8,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 847 1 2 3 0 [0,1,4,3,5,2,7,8,6]))) PF) (PR 0 1))) PF) PF)) PF)
private theorem t12_ok : checkShortTree certSigmaS1Tbl st_606 0 F [T,T,F,F,T] t12 = true := rfl
private def t9 : ShortTree := SN (some h10) t11 t12
private theorem t9_ok : checkShortTree certSigmaS1Tbl st_606 0 F [T,F,F,T] t9 = true := checkShortTree_node_of h10_ok t11_ok t12_ok
private def t6 : ShortTree := SN (some h7) t8 t9
private theorem t6_ok : checkShortTree certSigmaS1Tbl st_606 0 F [F,F,T] t6 = true := checkShortTree_node_of h7_ok t8_ok t9_ok
private def t13 : ShortTree := (PR 0 1)
private theorem t13_ok : checkShortTree certSigmaS1Tbl st_606 0 F [T,F,T] t13 = true := rfl
private def t4 : ShortTree := SN (some h5) t6 t13
private theorem t4_ok : checkShortTree certSigmaS1Tbl st_606 0 F [F,T] t4 = true := checkShortTree_node_of h5_ok t6_ok t13_ok
private def t14 : ShortTree := (PR 1 1)
private theorem t14_ok : checkShortTree certSigmaS1Tbl st_606 0 F [T,T] t14 = true := rfl
private def t2 : ShortTree := SN (some h3) t4 t14
private theorem t2_ok : checkShortTree certSigmaS1Tbl st_606 0 F [T] t2 = true := checkShortTree_node_of h3_ok t4_ok t14_ok
private def t0 : ShortTree := SN none t1 t2
private theorem t0_ok : checkShortTree certSigmaS1Tbl st_606 0 F [] t0 = true := checkShortTree_node_of rfl t1_ok t2_ok
private theorem st_606_ok : ∃ st mv, certSigmaS1Tbl.get 606 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_606) (mv := MF 0 F (LS (SW 835 0 1 2 3 [0,1,2,3,4,5,6,7,8])) t0) rfl (checkSigmaMove_freeze_of rfl rfl t0_ok)

private def st_607 : SState := (SS [(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [0,3,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [1,3,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,3,2] [[T],[T]] [T] [])] 0)
private def h17 : HereWit := (HS (SW 849 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h17_ok : checkHereWit certSigmaS1Tbl st_607 0 [F] h17 = true := rfl
private def h19 : HereWit := (HS (SW 850 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h19_ok : checkHereWit certSigmaS1Tbl st_607 0 [F,F] h19 = true := rfl
private def t20 : ShortTree := PF
private theorem t20_ok : checkShortTree certSigmaS1Tbl st_607 0 T [F,F,F] t20 = true := rfl
private def h22 : HereWit := (HS (SW 851 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h22_ok : checkHereWit certSigmaS1Tbl st_607 0 [F,F,T] h22 = true := rfl
private def h24 : HereWit := (HS (SW 852 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h24_ok : checkHereWit certSigmaS1Tbl st_607 0 [F,F,T,F] h24 = true := rfl
private def h26 : HereWit := (HS (SW 853 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h26_ok : checkHereWit certSigmaS1Tbl st_607 0 [F,F,T,F,F] h26 = true := rfl
private def t27 : ShortTree := PF
private theorem t27_ok : checkShortTree certSigmaS1Tbl st_607 0 T [F,F,T,F,F,F] t27 = true := rfl
private def h29 : HereWit := (HS (SW 854 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h29_ok : checkHereWit certSigmaS1Tbl st_607 0 [F,F,T,F,F,T] h29 = true := rfl
private def t30 : ShortTree := (SN (some (HS (SW 855 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (HS (SW 856 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 857 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SL (HS (SW 858 1 2 3 0 [0,3,4,5,1,7,6,8,2])))) PF) PF)))
private theorem t30_ok : checkShortTree certSigmaS1Tbl st_607 0 T [F,F,T,F,F,T,F] t30 = true := rfl
private def t31 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 859 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 860 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF) PF)) PF) PF)
private theorem t31_ok : checkShortTree certSigmaS1Tbl st_607 0 T [F,F,T,F,F,T,T] t31 = true := rfl
private def t28 : ShortTree := SN (some h29) t30 t31
private theorem t28_ok : checkShortTree certSigmaS1Tbl st_607 0 T [F,F,T,F,F,T] t28 = true := checkShortTree_node_of h29_ok t30_ok t31_ok
private def t25 : ShortTree := SN (some h26) t27 t28
private theorem t25_ok : checkShortTree certSigmaS1Tbl st_607 0 T [F,F,T,F,F] t25 = true := checkShortTree_node_of h26_ok t27_ok t28_ok
private def h33 : HereWit := (HS (SW 861 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h33_ok : checkHereWit certSigmaS1Tbl st_607 0 [F,F,T,F,T] h33 = true := rfl
private def t34 : ShortTree := PF
private theorem t34_ok : checkShortTree certSigmaS1Tbl st_607 0 T [F,F,T,F,T,F] t34 = true := rfl
private def t35 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 862 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (HS (SW 863 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 864 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (HS (SW 865 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SL (DF 0)))) (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 866 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF) PF))) PF) PF)
private theorem t35_ok : checkShortTree certSigmaS1Tbl st_607 0 T [F,F,T,F,T,T] t35 = true := rfl
private def t32 : ShortTree := SN (some h33) t34 t35
private theorem t32_ok : checkShortTree certSigmaS1Tbl st_607 0 T [F,F,T,F,T] t32 = true := checkShortTree_node_of h33_ok t34_ok t35_ok
private def t23 : ShortTree := SN (some h24) t25 t32
private theorem t23_ok : checkShortTree certSigmaS1Tbl st_607 0 T [F,F,T,F] t23 = true := checkShortTree_node_of h24_ok t25_ok t32_ok
private def t36 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 867 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 868 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (HS (SW 869 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 870 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SL (HS (SW 871 1 2 3 0 [0,3,4,5,1,7,6,8,2])))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF)
private theorem t36_ok : checkShortTree certSigmaS1Tbl st_607 0 T [F,F,T,T] t36 = true := rfl
private def t21 : ShortTree := SN (some h22) t23 t36
private theorem t21_ok : checkShortTree certSigmaS1Tbl st_607 0 T [F,F,T] t21 = true := checkShortTree_node_of h22_ok t23_ok t36_ok
private def t18 : ShortTree := SN (some h19) t20 t21
private theorem t18_ok : checkShortTree certSigmaS1Tbl st_607 0 T [F,F] t18 = true := checkShortTree_node_of h19_ok t20_ok t21_ok
private def h38 : HereWit := (HS (SW 872 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h38_ok : checkHereWit certSigmaS1Tbl st_607 0 [F,T] h38 = true := rfl
private def t39 : ShortTree := (PL 0 0)
private theorem t39_ok : checkShortTree certSigmaS1Tbl st_607 0 T [F,T,F] t39 = true := rfl
private def h41 : HereWit := (DF 0)
private theorem h41_ok : checkHereWit certSigmaS1Tbl st_607 0 [F,T,T] h41 = true := rfl
private def h43 : HereWit := (DF 0)
private theorem h43_ok : checkHereWit certSigmaS1Tbl st_607 0 [F,T,T,F] h43 = true := rfl
private def h45 : HereWit := (HS (SW 873 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h45_ok : checkHereWit certSigmaS1Tbl st_607 0 [F,T,T,F,F] h45 = true := rfl
private def t46 : ShortTree := PF
private theorem t46_ok : checkShortTree certSigmaS1Tbl st_607 0 T [F,T,T,F,F,F] t46 = true := rfl
private def h48 : HereWit := (HS (SW 874 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h48_ok : checkHereWit certSigmaS1Tbl st_607 0 [F,T,T,F,F,T] h48 = true := rfl
private def t49 : ShortTree := (SN (some (HS (SW 875 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (PL 0 0) (SN (some (HS (SW 876 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 877 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SL (HS (SW 878 1 2 3 0 [0,3,4,5,1,7,6,8,2])))) PF) PF)))
private theorem t49_ok : checkShortTree certSigmaS1Tbl st_607 0 T [F,T,T,F,F,T,F] t49 = true := rfl
private def t50 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 879 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 880 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF) PF)) PF) PF)
private theorem t50_ok : checkShortTree certSigmaS1Tbl st_607 0 T [F,T,T,F,F,T,T] t50 = true := rfl
private def t47 : ShortTree := SN (some h48) t49 t50
private theorem t47_ok : checkShortTree certSigmaS1Tbl st_607 0 T [F,T,T,F,F,T] t47 = true := checkShortTree_node_of h48_ok t49_ok t50_ok
private def t44 : ShortTree := SN (some h45) t46 t47
private theorem t44_ok : checkShortTree certSigmaS1Tbl st_607 0 T [F,T,T,F,F] t44 = true := checkShortTree_node_of h45_ok t46_ok t47_ok
private def t51 : ShortTree := PF
private theorem t51_ok : checkShortTree certSigmaS1Tbl st_607 0 T [F,T,T,F,T] t51 = true := rfl
private def t42 : ShortTree := SN (some h43) t44 t51
private theorem t42_ok : checkShortTree certSigmaS1Tbl st_607 0 T [F,T,T,F] t42 = true := checkShortTree_node_of h43_ok t44_ok t51_ok
private def t52 : ShortTree := PF
private theorem t52_ok : checkShortTree certSigmaS1Tbl st_607 0 T [F,T,T,T] t52 = true := rfl
private def t40 : ShortTree := SN (some h41) t42 t52
private theorem t40_ok : checkShortTree certSigmaS1Tbl st_607 0 T [F,T,T] t40 = true := checkShortTree_node_of h41_ok t42_ok t52_ok
private def t37 : ShortTree := SN (some h38) t39 t40
private theorem t37_ok : checkShortTree certSigmaS1Tbl st_607 0 T [F,T] t37 = true := checkShortTree_node_of h38_ok t39_ok t40_ok
private def t16 : ShortTree := SN (some h17) t18 t37
private theorem t16_ok : checkShortTree certSigmaS1Tbl st_607 0 T [F] t16 = true := checkShortTree_node_of h17_ok t18_ok t37_ok
private def h54 : HereWit := (DF 0)
private theorem h54_ok : checkHereWit certSigmaS1Tbl st_607 0 [T] h54 = true := rfl
private def h56 : HereWit := (DF 0)
private theorem h56_ok : checkHereWit certSigmaS1Tbl st_607 0 [T,F] h56 = true := rfl
private def h58 : HereWit := (HS (SW 881 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h58_ok : checkHereWit certSigmaS1Tbl st_607 0 [T,F,F] h58 = true := rfl
private def t59 : ShortTree := PF
private theorem t59_ok : checkShortTree certSigmaS1Tbl st_607 0 T [T,F,F,F] t59 = true := rfl
private def h61 : HereWit := (HS (SW 882 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h61_ok : checkHereWit certSigmaS1Tbl st_607 0 [T,F,F,T] h61 = true := rfl
private def h63 : HereWit := (HS (SW 883 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h63_ok : checkHereWit certSigmaS1Tbl st_607 0 [T,F,F,T,F] h63 = true := rfl
private def h65 : HereWit := (HS (SW 884 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h65_ok : checkHereWit certSigmaS1Tbl st_607 0 [T,F,F,T,F,F] h65 = true := rfl
private def t66 : ShortTree := PF
private theorem t66_ok : checkShortTree certSigmaS1Tbl st_607 0 T [T,F,F,T,F,F,F] t66 = true := rfl
private def t67 : ShortTree := (SN (some (HS (SW 885 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 886 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (HS (SW 887 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 888 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 889 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF) PF))
private theorem t67_ok : checkShortTree certSigmaS1Tbl st_607 0 T [T,F,F,T,F,F,T] t67 = true := rfl
private def t64 : ShortTree := SN (some h65) t66 t67
private theorem t64_ok : checkShortTree certSigmaS1Tbl st_607 0 T [T,F,F,T,F,F] t64 = true := checkShortTree_node_of h65_ok t66_ok t67_ok
private def t68 : ShortTree := (SN (some (HS (SW 890 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 891 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (HS (SW 892 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF))
private theorem t68_ok : checkShortTree certSigmaS1Tbl st_607 0 T [T,F,F,T,F,T] t68 = true := rfl
private def t62 : ShortTree := SN (some h63) t64 t68
private theorem t62_ok : checkShortTree certSigmaS1Tbl st_607 0 T [T,F,F,T,F] t62 = true := checkShortTree_node_of h63_ok t64_ok t68_ok
private def t69 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 893 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 894 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (HS (SW 895 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SL (HS (SW 896 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SL (DF 0)))) PF) PF)) PF) PF)
private theorem t69_ok : checkShortTree certSigmaS1Tbl st_607 0 T [T,F,F,T,T] t69 = true := rfl
private def t60 : ShortTree := SN (some h61) t62 t69
private theorem t60_ok : checkShortTree certSigmaS1Tbl st_607 0 T [T,F,F,T] t60 = true := checkShortTree_node_of h61_ok t62_ok t69_ok
private def t57 : ShortTree := SN (some h58) t59 t60
private theorem t57_ok : checkShortTree certSigmaS1Tbl st_607 0 T [T,F,F] t57 = true := checkShortTree_node_of h58_ok t59_ok t60_ok
private def t70 : ShortTree := (PL 0 0)
private theorem t70_ok : checkShortTree certSigmaS1Tbl st_607 0 T [T,F,T] t70 = true := rfl
private def t55 : ShortTree := SN (some h56) t57 t70
private theorem t55_ok : checkShortTree certSigmaS1Tbl st_607 0 T [T,F] t55 = true := checkShortTree_node_of h56_ok t57_ok t70_ok
private def t71 : ShortTree := (PL 0 0)
private theorem t71_ok : checkShortTree certSigmaS1Tbl st_607 0 T [T,T] t71 = true := rfl
private def t53 : ShortTree := SN (some h54) t55 t71
private theorem t53_ok : checkShortTree certSigmaS1Tbl st_607 0 T [T] t53 = true := checkShortTree_node_of h54_ok t55_ok t71_ok
private def t15 : ShortTree := SN none t16 t53
private theorem t15_ok : checkShortTree certSigmaS1Tbl st_607 0 T [] t15 = true := checkShortTree_node_of rfl t16_ok t53_ok
private theorem st_607_ok : ∃ st mv, certSigmaS1Tbl.get 607 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_607) (mv := MF 0 T (LS (SW 848 0 1 2 3 [0,1,2,3,4,5,6,7,8])) t15) rfl (checkSigmaMove_freeze_of rfl rfl t15_ok)

private def st_608 : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,3,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,3,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,3,2] [[F],[F]] [] [F])] 0)
private def h74 : HereWit := (DF 0)
private theorem h74_ok : checkHereWit certSigmaS1Tbl st_608 0 [F] h74 = true := rfl
private def t75 : ShortTree := (PR 0 0)
private theorem t75_ok : checkShortTree certSigmaS1Tbl st_608 0 F [F,F] t75 = true := rfl
private def h77 : HereWit := (HS (SW 898 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h77_ok : checkHereWit certSigmaS1Tbl st_608 0 [T,F] h77 = true := rfl
private def h79 : HereWit := (HS (SW 899 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h79_ok : checkHereWit certSigmaS1Tbl st_608 0 [F,T,F] h79 = true := rfl
private def h81 : HereWit := (DF 0)
private theorem h81_ok : checkHereWit certSigmaS1Tbl st_608 0 [F,F,T,F] h81 = true := rfl
private def t82 : ShortTree := PF
private theorem t82_ok : checkShortTree certSigmaS1Tbl st_608 0 F [F,F,F,T,F] t82 = true := rfl
private def h84 : HereWit := (DF 0)
private theorem h84_ok : checkHereWit certSigmaS1Tbl st_608 0 [T,F,F,T,F] h84 = true := rfl
private def t85 : ShortTree := (PR 0 0)
private theorem t85_ok : checkShortTree certSigmaS1Tbl st_608 0 F [F,T,F,F,T,F] t85 = true := rfl
private def t86 : ShortTree := (SN (some (HS (SW 900 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 901 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (DF 0)) PF (SN (some (HS (SW 902 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 903 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (DF 0)) PF (SL (DF 0))) PF) (SN (some (HS (SW 904 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (DF 0)) PF (SL (HS (SW 905 1 2 3 0 [0,3,4,5,1,7,6,8,2])))) PF))) (PR 0 0)) PF)
private theorem t86_ok : checkShortTree certSigmaS1Tbl st_608 0 F [T,T,F,F,T,F] t86 = true := rfl
private def t83 : ShortTree := SN (some h84) t85 t86
private theorem t83_ok : checkShortTree certSigmaS1Tbl st_608 0 F [T,F,F,T,F] t83 = true := checkShortTree_node_of h84_ok t85_ok t86_ok
private def t80 : ShortTree := SN (some h81) t82 t83
private theorem t80_ok : checkShortTree certSigmaS1Tbl st_608 0 F [F,F,T,F] t80 = true := checkShortTree_node_of h81_ok t82_ok t83_ok
private def t87 : ShortTree := PF
private theorem t87_ok : checkShortTree certSigmaS1Tbl st_608 0 F [T,F,T,F] t87 = true := rfl
private def t78 : ShortTree := SN (some h79) t80 t87
private theorem t78_ok : checkShortTree certSigmaS1Tbl st_608 0 F [F,T,F] t78 = true := checkShortTree_node_of h79_ok t80_ok t87_ok
private def h89 : HereWit := (HS (SW 906 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h89_ok : checkHereWit certSigmaS1Tbl st_608 0 [T,T,F] h89 = true := rfl
private def h91 : HereWit := (HS (SW 907 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h91_ok : checkHereWit certSigmaS1Tbl st_608 0 [F,T,T,F] h91 = true := rfl
private def h93 : HereWit := (DF 0)
private theorem h93_ok : checkHereWit certSigmaS1Tbl st_608 0 [F,F,T,T,F] h93 = true := rfl
private def t94 : ShortTree := PF
private theorem t94_ok : checkShortTree certSigmaS1Tbl st_608 0 F [F,F,F,T,T,F] t94 = true := rfl
private def h96 : HereWit := (HS (SW 908 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h96_ok : checkHereWit certSigmaS1Tbl st_608 0 [T,F,F,T,T,F] h96 = true := rfl
private def t97 : ShortTree := (SN (some (HS (SW 909 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 910 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 911 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SL (DF 0)) PF) PF))) PF)
private theorem t97_ok : checkShortTree certSigmaS1Tbl st_608 0 F [F,T,F,F,T,T,F] t97 = true := rfl
private def t98 : ShortTree := (SN (some (HS (SW 912 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (DF 0)) PF (SN (some (HS (SW 913 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 914 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (DF 0)) PF (SL (HS (SW 915 1 2 3 0 [0,3,4,5,1,7,6,8,2])))) PF) PF)) PF)
private theorem t98_ok : checkShortTree certSigmaS1Tbl st_608 0 F [T,T,F,F,T,T,F] t98 = true := rfl
private def t95 : ShortTree := SN (some h96) t97 t98
private theorem t95_ok : checkShortTree certSigmaS1Tbl st_608 0 F [T,F,F,T,T,F] t95 = true := checkShortTree_node_of h96_ok t97_ok t98_ok
private def t92 : ShortTree := SN (some h93) t94 t95
private theorem t92_ok : checkShortTree certSigmaS1Tbl st_608 0 F [F,F,T,T,F] t92 = true := checkShortTree_node_of h93_ok t94_ok t95_ok
private def h100 : HereWit := (HS (SW 916 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h100_ok : checkHereWit certSigmaS1Tbl st_608 0 [T,F,T,T,F] h100 = true := rfl
private def h102 : HereWit := (HS (SW 917 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h102_ok : checkHereWit certSigmaS1Tbl st_608 0 [F,T,F,T,T,F] h102 = true := rfl
private def t103 : ShortTree := (SN (some (DF 0)) PF (SN (some (HS (SW 918 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 919 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (HS (SW 920 1 2 3 0 [0,3,4,5,1,7,6,8,2]))))) PF) (SN (some (HS (SW 921 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (DF 0)) PF (SN (some (HS (SW 922 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SL (HS (SW 923 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF)) PF)))
private theorem t103_ok : checkShortTree certSigmaS1Tbl st_608 0 F [F,F,T,F,T,T,F] t103 = true := rfl
private def t104 : ShortTree := PF
private theorem t104_ok : checkShortTree certSigmaS1Tbl st_608 0 F [T,F,T,F,T,T,F] t104 = true := rfl
private def t101 : ShortTree := SN (some h102) t103 t104
private theorem t101_ok : checkShortTree certSigmaS1Tbl st_608 0 F [F,T,F,T,T,F] t101 = true := checkShortTree_node_of h102_ok t103_ok t104_ok
private def t105 : ShortTree := PF
private theorem t105_ok : checkShortTree certSigmaS1Tbl st_608 0 F [T,T,F,T,T,F] t105 = true := rfl
private def t99 : ShortTree := SN (some h100) t101 t105
private theorem t99_ok : checkShortTree certSigmaS1Tbl st_608 0 F [T,F,T,T,F] t99 = true := checkShortTree_node_of h100_ok t101_ok t105_ok
private def t90 : ShortTree := SN (some h91) t92 t99
private theorem t90_ok : checkShortTree certSigmaS1Tbl st_608 0 F [F,T,T,F] t90 = true := checkShortTree_node_of h91_ok t92_ok t99_ok
private def t106 : ShortTree := PF
private theorem t106_ok : checkShortTree certSigmaS1Tbl st_608 0 F [T,T,T,F] t106 = true := rfl
private def t88 : ShortTree := SN (some h89) t90 t106
private theorem t88_ok : checkShortTree certSigmaS1Tbl st_608 0 F [T,T,F] t88 = true := checkShortTree_node_of h89_ok t90_ok t106_ok
private def t76 : ShortTree := SN (some h77) t78 t88
private theorem t76_ok : checkShortTree certSigmaS1Tbl st_608 0 F [T,F] t76 = true := checkShortTree_node_of h77_ok t78_ok t88_ok
private def t73 : ShortTree := SN (some h74) t75 t76
private theorem t73_ok : checkShortTree certSigmaS1Tbl st_608 0 F [F] t73 = true := checkShortTree_node_of h74_ok t75_ok t76_ok
private def h108 : HereWit := (HS (SW 924 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h108_ok : checkHereWit certSigmaS1Tbl st_608 0 [T] h108 = true := rfl
private def h110 : HereWit := (HS (SW 925 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h110_ok : checkHereWit certSigmaS1Tbl st_608 0 [F,T] h110 = true := rfl
private def h112 : HereWit := (DF 0)
private theorem h112_ok : checkHereWit certSigmaS1Tbl st_608 0 [F,F,T] h112 = true := rfl
private def t113 : ShortTree := PF
private theorem t113_ok : checkShortTree certSigmaS1Tbl st_608 0 F [F,F,F,T] t113 = true := rfl
private def h115 : HereWit := (HS (SW 926 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h115_ok : checkHereWit certSigmaS1Tbl st_608 0 [T,F,F,T] h115 = true := rfl
private def t116 : ShortTree := (SN (some (HS (SW 927 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 928 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 929 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (DF 0)) PF (SN (some (HS (SW 930 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SL (HS (SW 931 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SL (HS (SW 932 1 2 3 0 [0,3,4,5,1,7,6,8,2]))))) PF) PF))) PF)
private theorem t116_ok : checkShortTree certSigmaS1Tbl st_608 0 F [F,T,F,F,T] t116 = true := rfl
private def h118 : HereWit := (HS (SW 933 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h118_ok : checkHereWit certSigmaS1Tbl st_608 0 [T,T,F,F,T] h118 = true := rfl
private def h120 : HereWit := (HS (SW 934 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h120_ok : checkHereWit certSigmaS1Tbl st_608 0 [F,T,T,F,F,T] h120 = true := rfl
private def t121 : ShortTree := (SN (some (DF 0)) PF (SN (some (HS (SW 935 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 936 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (HS (SW 937 1 2 3 0 [0,3,4,5,1,7,6,8,2]))))) PF) (SN (some (HS (SW 938 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (DF 0)) PF (SN (some (HS (SW 939 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SL (HS (SW 940 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF)) PF)))
private theorem t121_ok : checkShortTree certSigmaS1Tbl st_608 0 F [F,F,T,T,F,F,T] t121 = true := rfl
private def t122 : ShortTree := (SN (some (HS (SW 941 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 942 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (DF 0)) PF (SN (some (HS (SW 943 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 944 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SL (DF 0)) PF) (PR 0 0))) PF) PF)
private theorem t122_ok : checkShortTree certSigmaS1Tbl st_608 0 F [T,F,T,T,F,F,T] t122 = true := rfl
private def t119 : ShortTree := SN (some h120) t121 t122
private theorem t119_ok : checkShortTree certSigmaS1Tbl st_608 0 F [F,T,T,F,F,T] t119 = true := checkShortTree_node_of h120_ok t121_ok t122_ok
private def t123 : ShortTree := PF
private theorem t123_ok : checkShortTree certSigmaS1Tbl st_608 0 F [T,T,T,F,F,T] t123 = true := rfl
private def t117 : ShortTree := SN (some h118) t119 t123
private theorem t117_ok : checkShortTree certSigmaS1Tbl st_608 0 F [T,T,F,F,T] t117 = true := checkShortTree_node_of h118_ok t119_ok t123_ok
private def t114 : ShortTree := SN (some h115) t116 t117
private theorem t114_ok : checkShortTree certSigmaS1Tbl st_608 0 F [T,F,F,T] t114 = true := checkShortTree_node_of h115_ok t116_ok t117_ok
private def t111 : ShortTree := SN (some h112) t113 t114
private theorem t111_ok : checkShortTree certSigmaS1Tbl st_608 0 F [F,F,T] t111 = true := checkShortTree_node_of h112_ok t113_ok t114_ok
private def t124 : ShortTree := (PR 0 0)
private theorem t124_ok : checkShortTree certSigmaS1Tbl st_608 0 F [T,F,T] t124 = true := rfl
private def t109 : ShortTree := SN (some h110) t111 t124
private theorem t109_ok : checkShortTree certSigmaS1Tbl st_608 0 F [F,T] t109 = true := checkShortTree_node_of h110_ok t111_ok t124_ok
private def h126 : HereWit := (HS (SW 945 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h126_ok : checkHereWit certSigmaS1Tbl st_608 0 [T,T] h126 = true := rfl
private def h128 : HereWit := (HS (SW 946 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h128_ok : checkHereWit certSigmaS1Tbl st_608 0 [F,T,T] h128 = true := rfl
private def h130 : HereWit := (DF 0)
private theorem h130_ok : checkHereWit certSigmaS1Tbl st_608 0 [F,F,T,T] h130 = true := rfl
private def t131 : ShortTree := PF
private theorem t131_ok : checkShortTree certSigmaS1Tbl st_608 0 F [F,F,F,T,T] t131 = true := rfl
private def h133 : HereWit := (HS (SW 947 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h133_ok : checkHereWit certSigmaS1Tbl st_608 0 [T,F,F,T,T] h133 = true := rfl
private def t134 : ShortTree := (SN (some (HS (SW 948 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 949 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 950 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF)
private theorem t134_ok : checkShortTree certSigmaS1Tbl st_608 0 F [F,T,F,F,T,T] t134 = true := rfl
private def t135 : ShortTree := (SN (some (HS (SW 951 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (DF 0)) PF (SN (some (HS (SW 952 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 953 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (DF 0)) PF (SN (some (HS (SW 954 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SL (HS (SW 955 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SL (HS (SW 956 1 2 3 0 [0,3,4,5,1,7,6,8,2]))))) PF) PF)) PF)
private theorem t135_ok : checkShortTree certSigmaS1Tbl st_608 0 F [T,T,F,F,T,T] t135 = true := rfl
private def t132 : ShortTree := SN (some h133) t134 t135
private theorem t132_ok : checkShortTree certSigmaS1Tbl st_608 0 F [T,F,F,T,T] t132 = true := checkShortTree_node_of h133_ok t134_ok t135_ok
private def t129 : ShortTree := SN (some h130) t131 t132
private theorem t129_ok : checkShortTree certSigmaS1Tbl st_608 0 F [F,F,T,T] t129 = true := checkShortTree_node_of h130_ok t131_ok t132_ok
private def h137 : HereWit := (HS (SW 957 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h137_ok : checkHereWit certSigmaS1Tbl st_608 0 [T,F,T,T] h137 = true := rfl
private def h139 : HereWit := (HS (SW 958 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h139_ok : checkHereWit certSigmaS1Tbl st_608 0 [F,T,F,T,T] h139 = true := rfl
private def h141 : HereWit := (DF 0)
private theorem h141_ok : checkHereWit certSigmaS1Tbl st_608 0 [F,F,T,F,T,T] h141 = true := rfl
private def t142 : ShortTree := PF
private theorem t142_ok : checkShortTree certSigmaS1Tbl st_608 0 F [F,F,F,T,F,T,T] t142 = true := rfl
private def h144 : HereWit := (HS (SW 959 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h144_ok : checkHereWit certSigmaS1Tbl st_608 0 [T,F,F,T,F,T,T] h144 = true := rfl
private def t145 : ShortTree := (SN (some (HS (SW 960 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 961 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SL (HS (SW 962 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF))) PF)
private theorem t145_ok : checkShortTree certSigmaS1Tbl st_608 0 F [F,T,F,F,T,F,T,T] t145 = true := rfl
private def t146 : ShortTree := (SN (some (HS (SW 963 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (DF 0)) PF (SN (some (HS (SW 964 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 965 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SL (DF 0)) PF) PF)) PF)
private theorem t146_ok : checkShortTree certSigmaS1Tbl st_608 0 F [T,T,F,F,T,F,T,T] t146 = true := rfl
private def t143 : ShortTree := SN (some h144) t145 t146
private theorem t143_ok : checkShortTree certSigmaS1Tbl st_608 0 F [T,F,F,T,F,T,T] t143 = true := checkShortTree_node_of h144_ok t145_ok t146_ok
private def t140 : ShortTree := SN (some h141) t142 t143
private theorem t140_ok : checkShortTree certSigmaS1Tbl st_608 0 F [F,F,T,F,T,T] t140 = true := checkShortTree_node_of h141_ok t142_ok t143_ok
private def t147 : ShortTree := PF
private theorem t147_ok : checkShortTree certSigmaS1Tbl st_608 0 F [T,F,T,F,T,T] t147 = true := rfl
private def t138 : ShortTree := SN (some h139) t140 t147
private theorem t138_ok : checkShortTree certSigmaS1Tbl st_608 0 F [F,T,F,T,T] t138 = true := checkShortTree_node_of h139_ok t140_ok t147_ok
private def t148 : ShortTree := PF
private theorem t148_ok : checkShortTree certSigmaS1Tbl st_608 0 F [T,T,F,T,T] t148 = true := rfl
private def t136 : ShortTree := SN (some h137) t138 t148
private theorem t136_ok : checkShortTree certSigmaS1Tbl st_608 0 F [T,F,T,T] t136 = true := checkShortTree_node_of h137_ok t138_ok t148_ok
private def t127 : ShortTree := SN (some h128) t129 t136
private theorem t127_ok : checkShortTree certSigmaS1Tbl st_608 0 F [F,T,T] t127 = true := checkShortTree_node_of h128_ok t129_ok t136_ok
private def t149 : ShortTree := PF
private theorem t149_ok : checkShortTree certSigmaS1Tbl st_608 0 F [T,T,T] t149 = true := rfl
private def t125 : ShortTree := SN (some h126) t127 t149
private theorem t125_ok : checkShortTree certSigmaS1Tbl st_608 0 F [T,T] t125 = true := checkShortTree_node_of h126_ok t127_ok t149_ok
private def t107 : ShortTree := SN (some h108) t109 t125
private theorem t107_ok : checkShortTree certSigmaS1Tbl st_608 0 F [T] t107 = true := checkShortTree_node_of h108_ok t109_ok t125_ok
private def t72 : ShortTree := SN none t73 t107
private theorem t72_ok : checkShortTree certSigmaS1Tbl st_608 0 F [] t72 = true := checkShortTree_node_of rfl t73_ok t107_ok
private theorem st_608_ok : ∃ st mv, certSigmaS1Tbl.get 608 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_608) (mv := MF 0 F (LS (SW 897 0 1 2 3 [0,1,2,3,4,5,6,7,8])) t72) rfl (checkSigmaMove_freeze_of rfl rfl t72_ok)

private def st_609 : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,3,1] [[F],[T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,3,2] [[F],[T]] [] [F])] 0)
private def t151 : ShortTree := (SN (some (DF 0)) (PL 0 2) (SN (some (DF 2)) (PL 2 2) (SN (some (HS (SW 967 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 968 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (DF 0)) PF (SN (some (HS (SW 969 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (DF 2)) (PL 2 2) (PL 0 2)) (PL 0 2))) PF) PF)))
private theorem t151_ok : checkShortTree certSigmaS1Tbl st_609 0 T [F] t151 = true := rfl
private def h153 : HereWit := (HS (SW 970 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h153_ok : checkHereWit certSigmaS1Tbl st_609 0 [T] h153 = true := rfl
private def h155 : HereWit := (HS (SW 971 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h155_ok : checkHereWit certSigmaS1Tbl st_609 0 [T,F] h155 = true := rfl
private def h157 : HereWit := (DF 0)
private theorem h157_ok : checkHereWit certSigmaS1Tbl st_609 0 [T,F,F] h157 = true := rfl
private def t158 : ShortTree := PF
private theorem t158_ok : checkShortTree certSigmaS1Tbl st_609 0 T [T,F,F,F] t158 = true := rfl
private def h160 : HereWit := (HS (SW 972 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h160_ok : checkHereWit certSigmaS1Tbl st_609 0 [T,F,F,T] h160 = true := rfl
private def t161 : ShortTree := (SN (some (DF 0)) (PL 0 2) (SN (some (DF 0)) PF (SN (some (HS (SW 973 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 974 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (DF 0)) PF (SN (some (DF 2)) (PL 2 2) (SN (some (HS (SW 975 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SL (HS (SW 976 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF))) PF) PF)))
private theorem t161_ok : checkShortTree certSigmaS1Tbl st_609 0 T [T,F,F,T,F] t161 = true := rfl
private def t162 : ShortTree := (SN (some (HS (SW 977 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 978 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (DF 0)) PF (SN (some (HS (SW 979 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 980 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (DF 0)) PF (SN (some (HS (SW 981 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SL (DF 0)) (PL 0 2))) PF) PF)) PF) PF)
private theorem t162_ok : checkShortTree certSigmaS1Tbl st_609 0 T [T,F,F,T,T] t162 = true := rfl
private def t159 : ShortTree := SN (some h160) t161 t162
private theorem t159_ok : checkShortTree certSigmaS1Tbl st_609 0 T [T,F,F,T] t159 = true := checkShortTree_node_of h160_ok t161_ok t162_ok
private def t156 : ShortTree := SN (some h157) t158 t159
private theorem t156_ok : checkShortTree certSigmaS1Tbl st_609 0 T [T,F,F] t156 = true := checkShortTree_node_of h157_ok t158_ok t159_ok
private def t163 : ShortTree := (PL 2 2)
private theorem t163_ok : checkShortTree certSigmaS1Tbl st_609 0 T [T,F,T] t163 = true := rfl
private def t154 : ShortTree := SN (some h155) t156 t163
private theorem t154_ok : checkShortTree certSigmaS1Tbl st_609 0 T [T,F] t154 = true := checkShortTree_node_of h155_ok t156_ok t163_ok
private def t164 : ShortTree := (PL 2 2)
private theorem t164_ok : checkShortTree certSigmaS1Tbl st_609 0 T [T,T] t164 = true := rfl
private def t152 : ShortTree := SN (some h153) t154 t164
private theorem t152_ok : checkShortTree certSigmaS1Tbl st_609 0 T [T] t152 = true := checkShortTree_node_of h153_ok t154_ok t164_ok
private def t150 : ShortTree := SN none t151 t152
private theorem t150_ok : checkShortTree certSigmaS1Tbl st_609 0 T [] t150 = true := checkShortTree_node_of rfl t151_ok t152_ok
private theorem st_609_ok : ∃ st mv, certSigmaS1Tbl.get 609 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_609) (mv := MF 0 T (LS (SW 966 0 1 2 3 [0,1,2,3,4,5,6,7,8])) t150) rfl (checkSigmaMove_freeze_of rfl rfl t150_ok)

private def st_610 : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,3,1] [[F],[T]] [] [F]),(SF [3,0,3] [[T],[F]] [] [T]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,2,3] [[T],[F]] [] [T])] 0)
private def t166 : ShortTree := (SN (some (DF 0)) (PL 0 2) (SN (some (DF 2)) (PL 2 2) (SN (some (HS (SW 983 1 2 3 0 [0,3,4,5,1,2,7,8,6]))) (SN (some (HS (SW 984 1 2 3 0 [0,3,4,5,1,2,7,8,6]))) (SN (some (DF 0)) PF (SN (some (HS (SW 985 1 2 3 0 [0,3,4,5,1,2,7,8,6]))) (SN (some (DF 2)) (PL 2 2) (PL 0 2)) (PL 0 2))) PF) PF)))
private theorem t166_ok : checkShortTree certSigmaS1Tbl st_610 0 T [F] t166 = true := rfl
private def h168 : HereWit := (HS (SW 986 1 2 3 0 [0,3,4,5,1,2,7,8,6]))
private theorem h168_ok : checkHereWit certSigmaS1Tbl st_610 0 [T] h168 = true := rfl
private def h170 : HereWit := (HS (SW 987 1 2 3 0 [0,3,4,5,1,2,7,8,6]))
private theorem h170_ok : checkHereWit certSigmaS1Tbl st_610 0 [T,F] h170 = true := rfl
private def h172 : HereWit := (DF 0)
private theorem h172_ok : checkHereWit certSigmaS1Tbl st_610 0 [T,F,F] h172 = true := rfl
private def t173 : ShortTree := PF
private theorem t173_ok : checkShortTree certSigmaS1Tbl st_610 0 T [T,F,F,F] t173 = true := rfl
private def h175 : HereWit := (HS (SW 988 1 2 3 0 [0,3,4,5,1,2,7,8,6]))
private theorem h175_ok : checkHereWit certSigmaS1Tbl st_610 0 [T,F,F,T] h175 = true := rfl
private def t176 : ShortTree := (SN (some (DF 0)) (PL 0 2) (SN (some (DF 0)) PF (SN (some (HS (SW 989 1 2 3 0 [0,3,4,5,1,2,7,8,6]))) (SN (some (HS (SW 990 1 2 3 0 [0,3,4,5,1,2,7,8,6]))) (SN (some (DF 0)) PF (SN (some (DF 2)) (PL 2 2) (SN (some (HS (SW 991 1 2 3 0 [0,3,4,5,1,2,7,8,6]))) (SL (HS (SW 992 1 2 3 0 [0,3,4,5,1,2,7,8,6]))) PF))) PF) PF)))
private theorem t176_ok : checkShortTree certSigmaS1Tbl st_610 0 T [T,F,F,T,F] t176 = true := rfl
private def t177 : ShortTree := (SN (some (HS (SW 993 1 2 3 0 [0,3,4,5,1,2,7,8,6]))) (SN (some (HS (SW 994 1 2 3 0 [0,3,4,5,1,2,7,8,6]))) (SN (some (DF 0)) PF (SN (some (HS (SW 995 1 2 3 0 [0,3,4,5,1,2,7,8,6]))) (SN (some (HS (SW 996 1 2 3 0 [0,3,4,5,1,2,7,8,6]))) (SN (some (DF 0)) PF (SN (some (HS (SW 997 1 2 3 0 [0,3,4,5,1,2,7,8,6]))) (SL (DF 0)) (PL 0 2))) PF) PF)) PF) PF)
private theorem t177_ok : checkShortTree certSigmaS1Tbl st_610 0 T [T,F,F,T,T] t177 = true := rfl
private def t174 : ShortTree := SN (some h175) t176 t177
private theorem t174_ok : checkShortTree certSigmaS1Tbl st_610 0 T [T,F,F,T] t174 = true := checkShortTree_node_of h175_ok t176_ok t177_ok
private def t171 : ShortTree := SN (some h172) t173 t174
private theorem t171_ok : checkShortTree certSigmaS1Tbl st_610 0 T [T,F,F] t171 = true := checkShortTree_node_of h172_ok t173_ok t174_ok
private def t178 : ShortTree := (PL 2 2)
private theorem t178_ok : checkShortTree certSigmaS1Tbl st_610 0 T [T,F,T] t178 = true := rfl
private def t169 : ShortTree := SN (some h170) t171 t178
private theorem t169_ok : checkShortTree certSigmaS1Tbl st_610 0 T [T,F] t169 = true := checkShortTree_node_of h170_ok t171_ok t178_ok
private def t179 : ShortTree := (PL 2 2)
private theorem t179_ok : checkShortTree certSigmaS1Tbl st_610 0 T [T,T] t179 = true := rfl
private def t167 : ShortTree := SN (some h168) t169 t179
private theorem t167_ok : checkShortTree certSigmaS1Tbl st_610 0 T [T] t167 = true := checkShortTree_node_of h168_ok t169_ok t179_ok
private def t165 : ShortTree := SN none t166 t167
private theorem t165_ok : checkShortTree certSigmaS1Tbl st_610 0 T [] t165 = true := checkShortTree_node_of rfl t166_ok t167_ok
private theorem st_610_ok : ∃ st mv, certSigmaS1Tbl.get 610 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_610) (mv := MF 0 T (LS (SW 982 0 1 2 3 [0,1,2,3,4,5,6,7,8])) t165) rfl (checkSigmaMove_freeze_of rfl rfl t165_ok)

private def st_611 : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [1,3,1] [[F],[T]] [] [F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,3,2] [[T],[T]] [] [T])] 0)
private def t181 : ShortTree := (SN (some (HS (SW 999 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (PL 1 1) (SN (some (HS (SW 1000 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (PL 8 2) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1001 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (PL 8 2) (PL 1 1)) (PL 1 1))) PF) PF)))
private theorem t181_ok : checkShortTree certSigmaS1Tbl st_611 2 T [F] t181 = true := rfl
private def h183 : HereWit := (DF 8)
private theorem h183_ok : checkHereWit certSigmaS1Tbl st_611 2 [T] h183 = true := rfl
private def h185 : HereWit := (DF 8)
private theorem h185_ok : checkHereWit certSigmaS1Tbl st_611 2 [T,F] h185 = true := rfl
private def h187 : HereWit := (HS (SW 1002 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h187_ok : checkHereWit certSigmaS1Tbl st_611 2 [T,F,F] h187 = true := rfl
private def t188 : ShortTree := PF
private theorem t188_ok : checkShortTree certSigmaS1Tbl st_611 2 T [T,F,F,F] t188 = true := rfl
private def h190 : HereWit := (HS (SW 1003 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h190_ok : checkHereWit certSigmaS1Tbl st_611 2 [T,F,F,T] h190 = true := rfl
private def t191 : ShortTree := (SN (some (HS (SW 1004 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (PL 1 1) (SN (some (HS (SW 1005 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1006 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (HS (SW 1007 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (PL 8 2) (SN (some (DF 1)) (SL (DF 1)) PF))) PF) PF)))
private theorem t191_ok : checkShortTree certSigmaS1Tbl st_611 2 T [T,F,F,T,F] t191 = true := rfl
private def t192 : ShortTree := (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1008 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1009 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF (SN (some (DF 1)) (SL (HS (SW 1010 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (PL 1 1))) PF) PF)) PF) PF)
private theorem t192_ok : checkShortTree certSigmaS1Tbl st_611 2 T [T,F,F,T,T] t192 = true := rfl
private def t189 : ShortTree := SN (some h190) t191 t192
private theorem t189_ok : checkShortTree certSigmaS1Tbl st_611 2 T [T,F,F,T] t189 = true := checkShortTree_node_of h190_ok t191_ok t192_ok
private def t186 : ShortTree := SN (some h187) t188 t189
private theorem t186_ok : checkShortTree certSigmaS1Tbl st_611 2 T [T,F,F] t186 = true := checkShortTree_node_of h187_ok t188_ok t189_ok
private def t193 : ShortTree := (PL 8 2)
private theorem t193_ok : checkShortTree certSigmaS1Tbl st_611 2 T [T,F,T] t193 = true := rfl
private def t184 : ShortTree := SN (some h185) t186 t193
private theorem t184_ok : checkShortTree certSigmaS1Tbl st_611 2 T [T,F] t184 = true := checkShortTree_node_of h185_ok t186_ok t193_ok
private def t194 : ShortTree := (PL 8 2)
private theorem t194_ok : checkShortTree certSigmaS1Tbl st_611 2 T [T,T] t194 = true := rfl
private def t182 : ShortTree := SN (some h183) t184 t194
private theorem t182_ok : checkShortTree certSigmaS1Tbl st_611 2 T [T] t182 = true := checkShortTree_node_of h183_ok t184_ok t194_ok
private def t180 : ShortTree := SN none t181 t182
private theorem t180_ok : checkShortTree certSigmaS1Tbl st_611 2 T [] t180 = true := checkShortTree_node_of rfl t181_ok t182_ok
private theorem st_611_ok : ∃ st mv, certSigmaS1Tbl.get 611 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_611) (mv := MF 2 T (LS (SW 998 2 0 1 3 [6,7,8,1,0,2,4,3,5])) t180) rfl (checkSigmaMove_freeze_of rfl rfl t180_ok)

private def st_612 : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,3,2] [[T],[T]] [] [T]),(SF [3,0,3] [[T],[F]] [] [T]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,2,3] [[T],[T]] [] [T])] 0)
private def t196 : ShortTree := (SN (some (HS (SW 1012 0 1 3 0 [3,1,0,2,4,5,6,7,8]))) (PL 1 1) (SN (some (HS (SW 1013 0 1 3 0 [3,1,0,2,4,5,6,7,8]))) (PL 5 2) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1014 0 1 3 0 [3,1,0,2,4,5,6,7,8]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (PL 5 2) (PL 1 1)) (PL 1 1))) PF) PF)))
private theorem t196_ok : checkShortTree certSigmaS1Tbl st_612 2 T [F] t196 = true := rfl
private def h198 : HereWit := (DF 5)
private theorem h198_ok : checkHereWit certSigmaS1Tbl st_612 2 [T] h198 = true := rfl
private def h200 : HereWit := (DF 5)
private theorem h200_ok : checkHereWit certSigmaS1Tbl st_612 2 [T,F] h200 = true := rfl
private def h202 : HereWit := (HS (SW 1015 0 1 3 0 [3,1,0,2,4,5,6,7,8]))
private theorem h202_ok : checkHereWit certSigmaS1Tbl st_612 2 [T,F,F] h202 = true := rfl
private def t203 : ShortTree := PF
private theorem t203_ok : checkShortTree certSigmaS1Tbl st_612 2 T [T,F,F,F] t203 = true := rfl
private def h205 : HereWit := (HS (SW 1016 0 1 3 0 [3,1,0,2,4,5,6,7,8]))
private theorem h205_ok : checkHereWit certSigmaS1Tbl st_612 2 [T,F,F,T] h205 = true := rfl
private def t206 : ShortTree := (SN (some (HS (SW 1017 0 1 3 0 [3,1,0,2,4,5,6,7,8]))) (PL 1 1) (SN (some (HS (SW 1018 0 1 3 0 [3,1,0,2,4,5,6,7,8]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1019 0 1 3 0 [3,1,0,2,4,5,6,7,8]))) PF (SN (some (HS (SW 1020 0 1 3 0 [3,1,0,2,4,5,6,7,8]))) (PL 5 2) (SN (some (DF 1)) (SL (DF 1)) PF))) PF) PF)))
private theorem t206_ok : checkShortTree certSigmaS1Tbl st_612 2 T [T,F,F,T,F] t206 = true := rfl
private def t207 : ShortTree := (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1021 0 1 3 0 [3,1,0,2,4,5,6,7,8]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1022 0 1 3 0 [3,1,0,2,4,5,6,7,8]))) PF (SN (some (DF 1)) (SL (HS (SW 1023 0 1 3 0 [3,1,0,2,4,5,6,7,8]))) (PL 1 1))) PF) PF)) PF) PF)
private theorem t207_ok : checkShortTree certSigmaS1Tbl st_612 2 T [T,F,F,T,T] t207 = true := rfl
private def t204 : ShortTree := SN (some h205) t206 t207
private theorem t204_ok : checkShortTree certSigmaS1Tbl st_612 2 T [T,F,F,T] t204 = true := checkShortTree_node_of h205_ok t206_ok t207_ok
private def t201 : ShortTree := SN (some h202) t203 t204
private theorem t201_ok : checkShortTree certSigmaS1Tbl st_612 2 T [T,F,F] t201 = true := checkShortTree_node_of h202_ok t203_ok t204_ok
private def t208 : ShortTree := (PL 5 2)
private theorem t208_ok : checkShortTree certSigmaS1Tbl st_612 2 T [T,F,T] t208 = true := rfl
private def t199 : ShortTree := SN (some h200) t201 t208
private theorem t199_ok : checkShortTree certSigmaS1Tbl st_612 2 T [T,F] t199 = true := checkShortTree_node_of h200_ok t201_ok t208_ok
private def t209 : ShortTree := (PL 5 2)
private theorem t209_ok : checkShortTree certSigmaS1Tbl st_612 2 T [T,T] t209 = true := rfl
private def t197 : ShortTree := SN (some h198) t199 t209
private theorem t197_ok : checkShortTree certSigmaS1Tbl st_612 2 T [T] t197 = true := checkShortTree_node_of h198_ok t199_ok t209_ok
private def t195 : ShortTree := SN none t196 t197
private theorem t195_ok : checkShortTree certSigmaS1Tbl st_612 2 T [] t195 = true := checkShortTree_node_of rfl t196_ok t197_ok
private theorem st_612_ok : ∃ st mv, certSigmaS1Tbl.get 612 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_612) (mv := MF 2 T (LS (SW 1011 2 0 1 3 [3,4,5,1,0,2,8,6,7])) t195) rfl (checkSigmaMove_freeze_of rfl rfl t195_ok)

private def st_613 : SState := (SS [(SF [0,1,0] [[F],[T]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,3,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,3,2] [[T],[T]] [] [T])] 0)
private def t211 : ShortTree := (SN (some (HS (SW 1025 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (PL 0 1) (SN (some (HS (SW 1026 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (PL 4 2) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1027 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 4 2) (PL 0 1)) (PL 0 1))) PF) PF)))
private theorem t211_ok : checkShortTree certSigmaS1Tbl st_613 1 T [F] t211 = true := rfl
private def h213 : HereWit := (DF 4)
private theorem h213_ok : checkHereWit certSigmaS1Tbl st_613 1 [T] h213 = true := rfl
private def h215 : HereWit := (DF 4)
private theorem h215_ok : checkHereWit certSigmaS1Tbl st_613 1 [T,F] h215 = true := rfl
private def h217 : HereWit := (HS (SW 1028 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h217_ok : checkHereWit certSigmaS1Tbl st_613 1 [T,F,F] h217 = true := rfl
private def t218 : ShortTree := PF
private theorem t218_ok : checkShortTree certSigmaS1Tbl st_613 1 T [T,F,F,F] t218 = true := rfl
private def h220 : HereWit := (HS (SW 1029 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h220_ok : checkHereWit certSigmaS1Tbl st_613 1 [T,F,F,T] h220 = true := rfl
private def t221 : ShortTree := (SN (some (HS (SW 1030 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (PL 0 1) (SN (some (HS (SW 1031 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1032 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (HS (SW 1033 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (PL 4 2) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t221_ok : checkShortTree certSigmaS1Tbl st_613 1 T [T,F,F,T,F] t221 = true := rfl
private def t222 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1034 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1035 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF (SN (some (DF 0)) (SL (HS (SW 1036 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (PL 0 1))) PF) PF)) PF) PF)
private theorem t222_ok : checkShortTree certSigmaS1Tbl st_613 1 T [T,F,F,T,T] t222 = true := rfl
private def t219 : ShortTree := SN (some h220) t221 t222
private theorem t219_ok : checkShortTree certSigmaS1Tbl st_613 1 T [T,F,F,T] t219 = true := checkShortTree_node_of h220_ok t221_ok t222_ok
private def t216 : ShortTree := SN (some h217) t218 t219
private theorem t216_ok : checkShortTree certSigmaS1Tbl st_613 1 T [T,F,F] t216 = true := checkShortTree_node_of h217_ok t218_ok t219_ok
private def t223 : ShortTree := (PL 4 2)
private theorem t223_ok : checkShortTree certSigmaS1Tbl st_613 1 T [T,F,T] t223 = true := rfl
private def t214 : ShortTree := SN (some h215) t216 t223
private theorem t214_ok : checkShortTree certSigmaS1Tbl st_613 1 T [T,F] t214 = true := checkShortTree_node_of h215_ok t216_ok t223_ok
private def t224 : ShortTree := (PL 4 2)
private theorem t224_ok : checkShortTree certSigmaS1Tbl st_613 1 T [T,T] t224 = true := rfl
private def t212 : ShortTree := SN (some h213) t214 t224
private theorem t212_ok : checkShortTree certSigmaS1Tbl st_613 1 T [T] t212 = true := checkShortTree_node_of h213_ok t214_ok t224_ok
private def t210 : ShortTree := SN none t211 t212
private theorem t210_ok : checkShortTree certSigmaS1Tbl st_613 1 T [] t210 = true := checkShortTree_node_of rfl t211_ok t212_ok
private theorem st_613_ok : ∃ st mv, certSigmaS1Tbl.get 613 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_613) (mv := MF 1 T (LS (SW 1024 1 0 2 3 [3,4,5,0,1,2,7,6,8])) t210) rfl (checkSigmaMove_freeze_of rfl rfl t210_ok)

private def st_614 : SState := (SS [(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,3,0] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,3,2] [[T],[T]] [] [T]),(SF [3,0,3] [[T],[T]] [] [T]),(SF [3,1,3] [[T],[F]] [] [T]),(SF [3,2,3] [[T],[T]] [] [T])] 0)
private def t226 : ShortTree := (SN (some (HS (SW 1038 1 2 3 0 [0,1,4,3,5,2,7,8,6]))) (PL 0 2) (SN (some (HS (SW 1039 1 2 3 0 [0,1,4,3,5,2,7,8,6]))) (PL 1 2) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1040 1 2 3 0 [0,1,4,3,5,2,7,8,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 1 2) (PL 0 2)) (PL 0 2))) PF) PF)))
private theorem t226_ok : checkShortTree certSigmaS1Tbl st_614 0 T [F] t226 = true := rfl
private def h228 : HereWit := (DF 1)
private theorem h228_ok : checkHereWit certSigmaS1Tbl st_614 0 [T] h228 = true := rfl
private def h230 : HereWit := (DF 1)
private theorem h230_ok : checkHereWit certSigmaS1Tbl st_614 0 [T,F] h230 = true := rfl
private def h232 : HereWit := (HS (SW 1041 1 2 3 0 [0,1,4,3,5,2,7,8,6]))
private theorem h232_ok : checkHereWit certSigmaS1Tbl st_614 0 [T,F,F] h232 = true := rfl
private def t233 : ShortTree := PF
private theorem t233_ok : checkShortTree certSigmaS1Tbl st_614 0 T [T,F,F,F] t233 = true := rfl
private def h235 : HereWit := (HS (SW 1042 1 2 3 0 [0,1,4,3,5,2,7,8,6]))
private theorem h235_ok : checkHereWit certSigmaS1Tbl st_614 0 [T,F,F,T] h235 = true := rfl
private def t236 : ShortTree := (SN (some (HS (SW 1043 1 2 3 0 [0,1,4,3,5,2,7,8,6]))) (PL 0 2) (SN (some (HS (SW 1044 1 2 3 0 [0,1,4,3,5,2,7,8,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1045 1 2 3 0 [0,1,4,3,5,2,7,8,6]))) PF (SN (some (HS (SW 1046 1 2 3 0 [0,1,4,3,5,2,7,8,6]))) (PL 1 2) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t236_ok : checkShortTree certSigmaS1Tbl st_614 0 T [T,F,F,T,F] t236 = true := rfl
private def t237 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1047 1 2 3 0 [0,1,4,3,5,2,7,8,6]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1048 1 2 3 0 [0,1,4,3,5,2,7,8,6]))) PF (SN (some (DF 0)) (SL (HS (SW 1049 1 2 3 0 [0,1,4,3,5,2,7,8,6]))) (PL 0 2))) PF) PF)) PF) PF)
private theorem t237_ok : checkShortTree certSigmaS1Tbl st_614 0 T [T,F,F,T,T] t237 = true := rfl
private def t234 : ShortTree := SN (some h235) t236 t237
private theorem t234_ok : checkShortTree certSigmaS1Tbl st_614 0 T [T,F,F,T] t234 = true := checkShortTree_node_of h235_ok t236_ok t237_ok
private def t231 : ShortTree := SN (some h232) t233 t234
private theorem t231_ok : checkShortTree certSigmaS1Tbl st_614 0 T [T,F,F] t231 = true := checkShortTree_node_of h232_ok t233_ok t234_ok
private def t238 : ShortTree := (PL 1 2)
private theorem t238_ok : checkShortTree certSigmaS1Tbl st_614 0 T [T,F,T] t238 = true := rfl
private def t229 : ShortTree := SN (some h230) t231 t238
private theorem t229_ok : checkShortTree certSigmaS1Tbl st_614 0 T [T,F] t229 = true := checkShortTree_node_of h230_ok t231_ok t238_ok
private def t239 : ShortTree := (PL 1 2)
private theorem t239_ok : checkShortTree certSigmaS1Tbl st_614 0 T [T,T] t239 = true := rfl
private def t227 : ShortTree := SN (some h228) t229 t239
private theorem t227_ok : checkShortTree certSigmaS1Tbl st_614 0 T [T] t227 = true := checkShortTree_node_of h228_ok t229_ok t239_ok
private def t225 : ShortTree := SN none t226 t227
private theorem t225_ok : checkShortTree certSigmaS1Tbl st_614 0 T [] t225 = true := checkShortTree_node_of rfl t226_ok t227_ok
private theorem st_614_ok : ∃ st mv, certSigmaS1Tbl.get 614 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_614) (mv := MF 0 T (LS (SW 1037 0 1 2 3 [0,1,2,3,4,5,6,7,8])) t225) rfl (checkSigmaMove_freeze_of rfl rfl t225_ok)

private def st_615 : SState := (SS [(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [0,3,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [1,3,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,3,2] [[T],[T]] [] [T])] 0)
private def h242 : HereWit := (HS (SW 1051 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h242_ok : checkHereWit certSigmaS1Tbl st_615 0 [F] h242 = true := rfl
private def h244 : HereWit := (HS (SW 1052 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h244_ok : checkHereWit certSigmaS1Tbl st_615 0 [F,F] h244 = true := rfl
private def t245 : ShortTree := PF
private theorem t245_ok : checkShortTree certSigmaS1Tbl st_615 0 T [F,F,F] t245 = true := rfl
private def h247 : HereWit := (HS (SW 1053 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h247_ok : checkHereWit certSigmaS1Tbl st_615 0 [F,F,T] h247 = true := rfl
private def h249 : HereWit := (HS (SW 1054 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h249_ok : checkHereWit certSigmaS1Tbl st_615 0 [F,F,T,F] h249 = true := rfl
private def h251 : HereWit := (HS (SW 1055 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h251_ok : checkHereWit certSigmaS1Tbl st_615 0 [F,F,T,F,F] h251 = true := rfl
private def t252 : ShortTree := PF
private theorem t252_ok : checkShortTree certSigmaS1Tbl st_615 0 T [F,F,T,F,F,F] t252 = true := rfl
private def h254 : HereWit := (HS (SW 1056 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h254_ok : checkHereWit certSigmaS1Tbl st_615 0 [F,F,T,F,F,T] h254 = true := rfl
private def t255 : ShortTree := (SN (some (HS (SW 1057 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (HS (SW 1058 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1059 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SL (HS (SW 1060 1 2 3 0 [0,3,4,5,1,7,6,8,2])))) PF) PF)))
private theorem t255_ok : checkShortTree certSigmaS1Tbl st_615 0 T [F,F,T,F,F,T,F] t255 = true := rfl
private def t256 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1061 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 1062 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF) PF)) PF) PF)
private theorem t256_ok : checkShortTree certSigmaS1Tbl st_615 0 T [F,F,T,F,F,T,T] t256 = true := rfl
private def t253 : ShortTree := SN (some h254) t255 t256
private theorem t253_ok : checkShortTree certSigmaS1Tbl st_615 0 T [F,F,T,F,F,T] t253 = true := checkShortTree_node_of h254_ok t255_ok t256_ok
private def t250 : ShortTree := SN (some h251) t252 t253
private theorem t250_ok : checkShortTree certSigmaS1Tbl st_615 0 T [F,F,T,F,F] t250 = true := checkShortTree_node_of h251_ok t252_ok t253_ok
private def h258 : HereWit := (HS (SW 1063 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h258_ok : checkHereWit certSigmaS1Tbl st_615 0 [F,F,T,F,T] h258 = true := rfl
private def t259 : ShortTree := PF
private theorem t259_ok : checkShortTree certSigmaS1Tbl st_615 0 T [F,F,T,F,T,F] t259 = true := rfl
private def t260 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1064 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (HS (SW 1065 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 1066 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (HS (SW 1067 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SL (DF 0)))) (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 1068 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF) PF))) PF) PF)
private theorem t260_ok : checkShortTree certSigmaS1Tbl st_615 0 T [F,F,T,F,T,T] t260 = true := rfl
private def t257 : ShortTree := SN (some h258) t259 t260
private theorem t257_ok : checkShortTree certSigmaS1Tbl st_615 0 T [F,F,T,F,T] t257 = true := checkShortTree_node_of h258_ok t259_ok t260_ok
private def t248 : ShortTree := SN (some h249) t250 t257
private theorem t248_ok : checkShortTree certSigmaS1Tbl st_615 0 T [F,F,T,F] t248 = true := checkShortTree_node_of h249_ok t250_ok t257_ok
private def t261 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1069 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1070 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (HS (SW 1071 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 1072 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SL (HS (SW 1073 1 2 3 0 [0,3,4,5,1,7,6,8,2])))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF)
private theorem t261_ok : checkShortTree certSigmaS1Tbl st_615 0 T [F,F,T,T] t261 = true := rfl
private def t246 : ShortTree := SN (some h247) t248 t261
private theorem t246_ok : checkShortTree certSigmaS1Tbl st_615 0 T [F,F,T] t246 = true := checkShortTree_node_of h247_ok t248_ok t261_ok
private def t243 : ShortTree := SN (some h244) t245 t246
private theorem t243_ok : checkShortTree certSigmaS1Tbl st_615 0 T [F,F] t243 = true := checkShortTree_node_of h244_ok t245_ok t246_ok
private def h263 : HereWit := (HS (SW 1074 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h263_ok : checkHereWit certSigmaS1Tbl st_615 0 [F,T] h263 = true := rfl
private def t264 : ShortTree := (PL 0 2)
private theorem t264_ok : checkShortTree certSigmaS1Tbl st_615 0 T [F,T,F] t264 = true := rfl
private def h266 : HereWit := (DF 0)
private theorem h266_ok : checkHereWit certSigmaS1Tbl st_615 0 [F,T,T] h266 = true := rfl
private def h268 : HereWit := (DF 0)
private theorem h268_ok : checkHereWit certSigmaS1Tbl st_615 0 [F,T,T,F] h268 = true := rfl
private def h270 : HereWit := (HS (SW 1075 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h270_ok : checkHereWit certSigmaS1Tbl st_615 0 [F,T,T,F,F] h270 = true := rfl
private def t271 : ShortTree := PF
private theorem t271_ok : checkShortTree certSigmaS1Tbl st_615 0 T [F,T,T,F,F,F] t271 = true := rfl
private def h273 : HereWit := (HS (SW 1076 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h273_ok : checkHereWit certSigmaS1Tbl st_615 0 [F,T,T,F,F,T] h273 = true := rfl
private def t274 : ShortTree := (SN (some (HS (SW 1077 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (PL 0 2) (SN (some (HS (SW 1078 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1079 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SL (HS (SW 1080 1 2 3 0 [0,3,4,5,1,7,6,8,2])))) PF) PF)))
private theorem t274_ok : checkShortTree certSigmaS1Tbl st_615 0 T [F,T,T,F,F,T,F] t274 = true := rfl
private def t275 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1081 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 1082 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF) PF)) PF) PF)
private theorem t275_ok : checkShortTree certSigmaS1Tbl st_615 0 T [F,T,T,F,F,T,T] t275 = true := rfl
private def t272 : ShortTree := SN (some h273) t274 t275
private theorem t272_ok : checkShortTree certSigmaS1Tbl st_615 0 T [F,T,T,F,F,T] t272 = true := checkShortTree_node_of h273_ok t274_ok t275_ok
private def t269 : ShortTree := SN (some h270) t271 t272
private theorem t269_ok : checkShortTree certSigmaS1Tbl st_615 0 T [F,T,T,F,F] t269 = true := checkShortTree_node_of h270_ok t271_ok t272_ok
private def t276 : ShortTree := PF
private theorem t276_ok : checkShortTree certSigmaS1Tbl st_615 0 T [F,T,T,F,T] t276 = true := rfl
private def t267 : ShortTree := SN (some h268) t269 t276
private theorem t267_ok : checkShortTree certSigmaS1Tbl st_615 0 T [F,T,T,F] t267 = true := checkShortTree_node_of h268_ok t269_ok t276_ok
private def t277 : ShortTree := PF
private theorem t277_ok : checkShortTree certSigmaS1Tbl st_615 0 T [F,T,T,T] t277 = true := rfl
private def t265 : ShortTree := SN (some h266) t267 t277
private theorem t265_ok : checkShortTree certSigmaS1Tbl st_615 0 T [F,T,T] t265 = true := checkShortTree_node_of h266_ok t267_ok t277_ok
private def t262 : ShortTree := SN (some h263) t264 t265
private theorem t262_ok : checkShortTree certSigmaS1Tbl st_615 0 T [F,T] t262 = true := checkShortTree_node_of h263_ok t264_ok t265_ok
private def t241 : ShortTree := SN (some h242) t243 t262
private theorem t241_ok : checkShortTree certSigmaS1Tbl st_615 0 T [F] t241 = true := checkShortTree_node_of h242_ok t243_ok t262_ok
private def h279 : HereWit := (DF 0)
private theorem h279_ok : checkHereWit certSigmaS1Tbl st_615 0 [T] h279 = true := rfl
private def h281 : HereWit := (DF 0)
private theorem h281_ok : checkHereWit certSigmaS1Tbl st_615 0 [T,F] h281 = true := rfl
private def h283 : HereWit := (HS (SW 1083 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h283_ok : checkHereWit certSigmaS1Tbl st_615 0 [T,F,F] h283 = true := rfl
private def t284 : ShortTree := PF
private theorem t284_ok : checkShortTree certSigmaS1Tbl st_615 0 T [T,F,F,F] t284 = true := rfl
private def h286 : HereWit := (HS (SW 1084 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h286_ok : checkHereWit certSigmaS1Tbl st_615 0 [T,F,F,T] h286 = true := rfl
private def h288 : HereWit := (HS (SW 1085 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h288_ok : checkHereWit certSigmaS1Tbl st_615 0 [T,F,F,T,F] h288 = true := rfl
private def h290 : HereWit := (HS (SW 1086 1 2 3 0 [0,3,4,5,1,7,6,8,2]))
private theorem h290_ok : checkHereWit certSigmaS1Tbl st_615 0 [T,F,F,T,F,F] h290 = true := rfl
private def t291 : ShortTree := PF
private theorem t291_ok : checkShortTree certSigmaS1Tbl st_615 0 T [T,F,F,T,F,F,F] t291 = true := rfl
private def t292 : ShortTree := (SN (some (HS (SW 1087 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SN (some (HS (SW 1088 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (HS (SW 1089 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 1090 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1091 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF) PF))
private theorem t292_ok : checkShortTree certSigmaS1Tbl st_615 0 T [T,F,F,T,F,F,T] t292 = true := rfl
private def t289 : ShortTree := SN (some h290) t291 t292
private theorem t289_ok : checkShortTree certSigmaS1Tbl st_615 0 T [T,F,F,T,F,F] t289 = true := checkShortTree_node_of h290_ok t291_ok t292_ok
private def t293 : ShortTree := (SN (some (HS (SW 1092 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1093 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (HS (SW 1094 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (PL 0 2) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF))
private theorem t293_ok : checkShortTree certSigmaS1Tbl st_615 0 T [T,F,F,T,F,T] t293 = true := rfl
private def t287 : ShortTree := SN (some h288) t289 t293
private theorem t287_ok : checkShortTree certSigmaS1Tbl st_615 0 T [T,F,F,T,F] t287 = true := checkShortTree_node_of h288_ok t289_ok t293_ok
private def t294 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1095 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1096 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) PF (SN (some (HS (SW 1097 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SL (HS (SW 1098 1 2 3 0 [0,3,4,5,1,7,6,8,2]))) (SL (DF 0)))) PF) PF)) PF) PF)
private theorem t294_ok : checkShortTree certSigmaS1Tbl st_615 0 T [T,F,F,T,T] t294 = true := rfl
private def t285 : ShortTree := SN (some h286) t287 t294
private theorem t285_ok : checkShortTree certSigmaS1Tbl st_615 0 T [T,F,F,T] t285 = true := checkShortTree_node_of h286_ok t287_ok t294_ok
private def t282 : ShortTree := SN (some h283) t284 t285
private theorem t282_ok : checkShortTree certSigmaS1Tbl st_615 0 T [T,F,F] t282 = true := checkShortTree_node_of h283_ok t284_ok t285_ok
private def t295 : ShortTree := (PL 0 2)
private theorem t295_ok : checkShortTree certSigmaS1Tbl st_615 0 T [T,F,T] t295 = true := rfl
private def t280 : ShortTree := SN (some h281) t282 t295
private theorem t280_ok : checkShortTree certSigmaS1Tbl st_615 0 T [T,F] t280 = true := checkShortTree_node_of h281_ok t282_ok t295_ok
private def t296 : ShortTree := (PL 0 2)
private theorem t296_ok : checkShortTree certSigmaS1Tbl st_615 0 T [T,T] t296 = true := rfl
private def t278 : ShortTree := SN (some h279) t280 t296
private theorem t278_ok : checkShortTree certSigmaS1Tbl st_615 0 T [T] t278 = true := checkShortTree_node_of h279_ok t280_ok t296_ok
private def t240 : ShortTree := SN none t241 t278
private theorem t240_ok : checkShortTree certSigmaS1Tbl st_615 0 T [] t240 = true := checkShortTree_node_of rfl t241_ok t278_ok
private theorem st_615_ok : ∃ st mv, certSigmaS1Tbl.get 615 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_615) (mv := MF 0 T (LS (SW 1050 0 1 2 3 [0,1,2,3,4,5,6,7,8])) t240) rfl (checkSigmaMove_freeze_of rfl rfl t240_ok)

private def st_616 : SState := (SS [(SF [0,0] [[T,T]] [T] [T]),(SF [0,1,0] [[T],[T]] [T] [T]),(SF [0,2,0] [[T],[T]] [T] [T]),(SF [1,0,1] [[T],[T]] [T] [T]),(SF [1,1] [[T,T]] [T] [T]),(SF [1,2,1] [[T],[T]] [T] [T]),(SF [2,0,2] [[T],[T]] [T] [T]),(SF [2,1,2] [[T],[T]] [T] [T]),(SF [2,2] [[T,T]] [T] [T])] 0)
private def h299 : HereWit := (DF 0)
private theorem h299_ok : checkHereWit certSigmaS1Tbl st_616 0 [F] h299 = true := rfl
private def h301 : HereWit := (HS (SW 1100 1 2 0 0 [0,2,3,4,1,6,5,7]))
private theorem h301_ok : checkHereWit certSigmaS1Tbl st_616 0 [F,F] h301 = true := rfl
private def t302 : ShortTree := PF
private theorem t302_ok : checkShortTree certSigmaS1Tbl st_616 0 T [F,F,F] t302 = true := rfl
private def h304 : HereWit := (DF 0)
private theorem h304_ok : checkHereWit certSigmaS1Tbl st_616 0 [F,F,T] h304 = true := rfl
private def h306 : HereWit := (HS (SW 1101 1 2 0 0 [0,2,3,4,1,6,5,7]))
private theorem h306_ok : checkHereWit certSigmaS1Tbl st_616 0 [F,F,T,F] h306 = true := rfl
private def t307 : ShortTree := (SN (some (HS (SW 1102 1 2 0 0 [0,2,3,4,1,6,5,7]))) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF) PF)))
private theorem t307_ok : checkShortTree certSigmaS1Tbl st_616 0 T [F,F,T,F,F] t307 = true := rfl
private def t308 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 1) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) PF))
private theorem t308_ok : checkShortTree certSigmaS1Tbl st_616 0 T [F,F,T,F,T] t308 = true := rfl
private def t305 : ShortTree := SN (some h306) t307 t308
private theorem t305_ok : checkShortTree certSigmaS1Tbl st_616 0 T [F,F,T,F] t305 = true := checkShortTree_node_of h306_ok t307_ok t308_ok
private def t309 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF)
private theorem t309_ok : checkShortTree certSigmaS1Tbl st_616 0 T [F,F,T,T] t309 = true := rfl
private def t303 : ShortTree := SN (some h304) t305 t309
private theorem t303_ok : checkShortTree certSigmaS1Tbl st_616 0 T [F,F,T] t303 = true := checkShortTree_node_of h304_ok t305_ok t309_ok
private def t300 : ShortTree := SN (some h301) t302 t303
private theorem t300_ok : checkShortTree certSigmaS1Tbl st_616 0 T [F,F] t300 = true := checkShortTree_node_of h301_ok t302_ok t303_ok
private def t310 : ShortTree := (PL 0 1)
private theorem t310_ok : checkShortTree certSigmaS1Tbl st_616 0 T [F,T] t310 = true := rfl
private def t298 : ShortTree := SN (some h299) t300 t310
private theorem t298_ok : checkShortTree certSigmaS1Tbl st_616 0 T [F] t298 = true := checkShortTree_node_of h299_ok t300_ok t310_ok
private def t311 : ShortTree := (PL 0 1)
private theorem t311_ok : checkShortTree certSigmaS1Tbl st_616 0 T [T] t311 = true := rfl
private def t297 : ShortTree := SN none t298 t311
private theorem t297_ok : checkShortTree certSigmaS1Tbl st_616 0 T [] t297 = true := checkShortTree_node_of rfl t298_ok t311_ok
private theorem st_616_ok : ∃ st mv, certSigmaS1Tbl.get 616 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_616) (mv := MF 0 T (LS (SW 1099 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t297) rfl (checkSigmaMove_freeze_of rfl rfl t297_ok)

private def st_617 : SState := (SS [(SF [0,0] [[F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F]] [] [])] 0)
private def h314 : HereWit := (DF 0)
private theorem h314_ok : checkHereWit certSigmaS1Tbl st_617 0 [F] h314 = true := rfl
private def t315 : ShortTree := (PR 0 1)
private theorem t315_ok : checkShortTree certSigmaS1Tbl st_617 0 F [F,F] t315 = true := rfl
private def h317 : HereWit := (HS (SW 1104 1 2 0 0 [0,3,2,4,1,6,7,5]))
private theorem h317_ok : checkHereWit certSigmaS1Tbl st_617 0 [T,F] h317 = true := rfl
private def t318 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 1) (SN (some (HS (SW 1105 1 2 0 0 [0,3,2,4,1,6,7,5]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 1106 1 2 0 0 [0,3,2,4,1,6,7,5])))) PF))) (PR 0 1)) PF))) PF)
private theorem t318_ok : checkShortTree certSigmaS1Tbl st_617 0 F [F,T,F] t318 = true := rfl
private def h320 : HereWit := (HS (SW 1107 1 2 0 0 [0,3,2,4,1,6,7,5]))
private theorem h320_ok : checkHereWit certSigmaS1Tbl st_617 0 [T,T,F] h320 = true := rfl
private def h322 : HereWit := (DF 0)
private theorem h322_ok : checkHereWit certSigmaS1Tbl st_617 0 [F,T,T,F] h322 = true := rfl
private def t323 : ShortTree := (SN (some (DF 0)) PF (SN (some (HS (SW 1108 1 2 0 0 [0,3,2,4,1,6,7,5]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 1109 1 2 0 0 [0,3,2,4,1,6,7,5])))) PF) PF)) PF)))
private theorem t323_ok : checkShortTree certSigmaS1Tbl st_617 0 F [F,F,T,T,F] t323 = true := rfl
private def t324 : ShortTree := (SN (some (HS (SW 1110 1 2 0 0 [0,3,2,4,1,6,7,5]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF))) PF) PF)
private theorem t324_ok : checkShortTree certSigmaS1Tbl st_617 0 F [T,F,T,T,F] t324 = true := rfl
private def t321 : ShortTree := SN (some h322) t323 t324
private theorem t321_ok : checkShortTree certSigmaS1Tbl st_617 0 F [F,T,T,F] t321 = true := checkShortTree_node_of h322_ok t323_ok t324_ok
private def t325 : ShortTree := PF
private theorem t325_ok : checkShortTree certSigmaS1Tbl st_617 0 F [T,T,T,F] t325 = true := rfl
private def t319 : ShortTree := SN (some h320) t321 t325
private theorem t319_ok : checkShortTree certSigmaS1Tbl st_617 0 F [T,T,F] t319 = true := checkShortTree_node_of h320_ok t321_ok t325_ok
private def t316 : ShortTree := SN (some h317) t318 t319
private theorem t316_ok : checkShortTree certSigmaS1Tbl st_617 0 F [T,F] t316 = true := checkShortTree_node_of h317_ok t318_ok t319_ok
private def t313 : ShortTree := SN (some h314) t315 t316
private theorem t313_ok : checkShortTree certSigmaS1Tbl st_617 0 F [F] t313 = true := checkShortTree_node_of h314_ok t315_ok t316_ok
private def h327 : HereWit := (HS (SW 641 1 2 0 0 [0,3,2,4,1,6,7,5]))
private theorem h327_ok : checkHereWit certSigmaS1Tbl st_617 0 [T] h327 = true := rfl
private def h329 : HereWit := (HS (SW 1111 1 2 0 0 [0,3,2,4,1,6,7,5]))
private theorem h329_ok : checkHereWit certSigmaS1Tbl st_617 0 [F,T] h329 = true := rfl
private def h331 : HereWit := (DF 0)
private theorem h331_ok : checkHereWit certSigmaS1Tbl st_617 0 [F,F,T] h331 = true := rfl
private def t332 : ShortTree := PF
private theorem t332_ok : checkShortTree certSigmaS1Tbl st_617 0 F [F,F,F,T] t332 = true := rfl
private def h334 : HereWit := (DF 0)
private theorem h334_ok : checkHereWit certSigmaS1Tbl st_617 0 [T,F,F,T] h334 = true := rfl
private def t335 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (HS (SW 1112 1 2 0 0 [0,3,2,4,1,6,7,5]))))) PF) PF))) PF)
private theorem t335_ok : checkShortTree certSigmaS1Tbl st_617 0 F [F,T,F,F,T] t335 = true := rfl
private def h337 : HereWit := (HS (SW 1113 1 2 0 0 [0,3,2,4,1,6,7,5]))
private theorem h337_ok : checkHereWit certSigmaS1Tbl st_617 0 [T,T,F,F,T] h337 = true := rfl
private def h339 : HereWit := (HS (SW 1114 1 2 0 0 [0,3,2,4,1,6,7,5]))
private theorem h339_ok : checkHereWit certSigmaS1Tbl st_617 0 [F,T,T,F,F,T] h339 = true := rfl
private def t340 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (HS (SW 1115 1 2 0 0 [0,3,2,4,1,6,7,5]))) PF)) PF)))
private theorem t340_ok : checkShortTree certSigmaS1Tbl st_617 0 F [F,F,T,T,F,F,T] t340 = true := rfl
private def t341 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (PR 0 1))) PF) PF)
private theorem t341_ok : checkShortTree certSigmaS1Tbl st_617 0 F [T,F,T,T,F,F,T] t341 = true := rfl
private def t338 : ShortTree := SN (some h339) t340 t341
private theorem t338_ok : checkShortTree certSigmaS1Tbl st_617 0 F [F,T,T,F,F,T] t338 = true := checkShortTree_node_of h339_ok t340_ok t341_ok
private def t342 : ShortTree := PF
private theorem t342_ok : checkShortTree certSigmaS1Tbl st_617 0 F [T,T,T,F,F,T] t342 = true := rfl
private def t336 : ShortTree := SN (some h337) t338 t342
private theorem t336_ok : checkShortTree certSigmaS1Tbl st_617 0 F [T,T,F,F,T] t336 = true := checkShortTree_node_of h337_ok t338_ok t342_ok
private def t333 : ShortTree := SN (some h334) t335 t336
private theorem t333_ok : checkShortTree certSigmaS1Tbl st_617 0 F [T,F,F,T] t333 = true := checkShortTree_node_of h334_ok t335_ok t336_ok
private def t330 : ShortTree := SN (some h331) t332 t333
private theorem t330_ok : checkShortTree certSigmaS1Tbl st_617 0 F [F,F,T] t330 = true := checkShortTree_node_of h331_ok t332_ok t333_ok
private def t343 : ShortTree := (PR 0 1)
private theorem t343_ok : checkShortTree certSigmaS1Tbl st_617 0 F [T,F,T] t343 = true := rfl
private def t328 : ShortTree := SN (some h329) t330 t343
private theorem t328_ok : checkShortTree certSigmaS1Tbl st_617 0 F [F,T] t328 = true := checkShortTree_node_of h329_ok t330_ok t343_ok
private def h345 : HereWit := (DF 0)
private theorem h345_ok : checkHereWit certSigmaS1Tbl st_617 0 [T,T] h345 = true := rfl
private def h347 : HereWit := (HS (SW 1116 1 2 0 0 [0,3,2,4,1,6,7,5]))
private theorem h347_ok : checkHereWit certSigmaS1Tbl st_617 0 [F,T,T] h347 = true := rfl
private def h349 : HereWit := (DF 0)
private theorem h349_ok : checkHereWit certSigmaS1Tbl st_617 0 [F,F,T,T] h349 = true := rfl
private def t350 : ShortTree := PF
private theorem t350_ok : checkShortTree certSigmaS1Tbl st_617 0 F [F,F,F,T,T] t350 = true := rfl
private def t351 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF)) PF))
private theorem t351_ok : checkShortTree certSigmaS1Tbl st_617 0 F [T,F,F,T,T] t351 = true := rfl
private def t348 : ShortTree := SN (some h349) t350 t351
private theorem t348_ok : checkShortTree certSigmaS1Tbl st_617 0 F [F,F,T,T] t348 = true := checkShortTree_node_of h349_ok t350_ok t351_ok
private def t352 : ShortTree := (SN (some (DF 0)) (SN (some (HS (SW 1117 1 2 0 0 [0,3,2,4,1,6,7,5]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF))) PF) PF)
private theorem t352_ok : checkShortTree certSigmaS1Tbl st_617 0 F [T,F,T,T] t352 = true := rfl
private def t346 : ShortTree := SN (some h347) t348 t352
private theorem t346_ok : checkShortTree certSigmaS1Tbl st_617 0 F [F,T,T] t346 = true := checkShortTree_node_of h347_ok t348_ok t352_ok
private def t353 : ShortTree := PF
private theorem t353_ok : checkShortTree certSigmaS1Tbl st_617 0 F [T,T,T] t353 = true := rfl
private def t344 : ShortTree := SN (some h345) t346 t353
private theorem t344_ok : checkShortTree certSigmaS1Tbl st_617 0 F [T,T] t344 = true := checkShortTree_node_of h345_ok t346_ok t353_ok
private def t326 : ShortTree := SN (some h327) t328 t344
private theorem t326_ok : checkShortTree certSigmaS1Tbl st_617 0 F [T] t326 = true := checkShortTree_node_of h327_ok t328_ok t344_ok
private def t312 : ShortTree := SN none t313 t326
private theorem t312_ok : checkShortTree certSigmaS1Tbl st_617 0 F [] t312 = true := checkShortTree_node_of rfl t313_ok t326_ok
private theorem st_617_ok : ∃ st mv, certSigmaS1Tbl.get 617 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_617) (mv := MF 0 F (LS (SW 1103 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t312) rfl (checkSigmaMove_freeze_of rfl rfl t312_ok)

private def st_618 : SState := (SS [(SF [0,0] [[F,F]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[F,F]] [] [])] 0)
private def t355 : ShortTree := (PR 0 1)
private theorem t355_ok : checkShortTree certSigmaS1Tbl st_618 0 F [F] t355 = true := rfl
private def h357 : HereWit := (HS (SW 642 1 2 0 0 [0,3,2,4,1,6,7,5]))
private theorem h357_ok : checkHereWit certSigmaS1Tbl st_618 0 [T] h357 = true := rfl
private def h359 : HereWit := (DF 0)
private theorem h359_ok : checkHereWit certSigmaS1Tbl st_618 0 [F,T] h359 = true := rfl
private def t360 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 1) (SN (some (HS (SW 1119 1 2 0 0 [0,3,2,4,1,6,7,5]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1120 1 2 0 0 [0,3,2,4,1,6,7,5]))) (SL (DF 0)) PF)) PF))) (PR 0 1)) PF)))
private theorem t360_ok : checkShortTree certSigmaS1Tbl st_618 0 F [F,F,T] t360 = true := rfl
private def t361 : ShortTree := (PR 0 1)
private theorem t361_ok : checkShortTree certSigmaS1Tbl st_618 0 F [T,F,T] t361 = true := rfl
private def t358 : ShortTree := SN (some h359) t360 t361
private theorem t358_ok : checkShortTree certSigmaS1Tbl st_618 0 F [F,T] t358 = true := checkShortTree_node_of h359_ok t360_ok t361_ok
private def h363 : HereWit := (HS (SW 1121 1 2 0 0 [0,3,2,4,1,6,7,5]))
private theorem h363_ok : checkHereWit certSigmaS1Tbl st_618 0 [T,T] h363 = true := rfl
private def h365 : HereWit := (DF 0)
private theorem h365_ok : checkHereWit certSigmaS1Tbl st_618 0 [F,T,T] h365 = true := rfl
private def h367 : HereWit := (DF 0)
private theorem h367_ok : checkHereWit certSigmaS1Tbl st_618 0 [F,F,T,T] h367 = true := rfl
private def t368 : ShortTree := PF
private theorem t368_ok : checkShortTree certSigmaS1Tbl st_618 0 F [F,F,F,T,T] t368 = true := rfl
private def h370 : HereWit := (HS (SW 1122 1 2 0 0 [0,3,2,4,1,6,7,5]))
private theorem h370_ok : checkHereWit certSigmaS1Tbl st_618 0 [T,F,F,T,T] h370 = true := rfl
private def t371 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF)
private theorem t371_ok : checkShortTree certSigmaS1Tbl st_618 0 F [F,T,F,F,T,T] t371 = true := rfl
private def t372 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1123 1 2 0 0 [0,3,2,4,1,6,7,5]))) (SL (DF 0)) (SL (DF 0)))) PF) PF)) PF)
private theorem t372_ok : checkShortTree certSigmaS1Tbl st_618 0 F [T,T,F,F,T,T] t372 = true := rfl
private def t369 : ShortTree := SN (some h370) t371 t372
private theorem t369_ok : checkShortTree certSigmaS1Tbl st_618 0 F [T,F,F,T,T] t369 = true := checkShortTree_node_of h370_ok t371_ok t372_ok
private def t366 : ShortTree := SN (some h367) t368 t369
private theorem t366_ok : checkShortTree certSigmaS1Tbl st_618 0 F [F,F,T,T] t366 = true := checkShortTree_node_of h367_ok t368_ok t369_ok
private def t373 : ShortTree := (SN (some (HS (SW 1124 1 2 0 0 [0,3,2,4,1,6,7,5]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF))) PF) PF)
private theorem t373_ok : checkShortTree certSigmaS1Tbl st_618 0 F [T,F,T,T] t373 = true := rfl
private def t364 : ShortTree := SN (some h365) t366 t373
private theorem t364_ok : checkShortTree certSigmaS1Tbl st_618 0 F [F,T,T] t364 = true := checkShortTree_node_of h365_ok t366_ok t373_ok
private def t374 : ShortTree := PF
private theorem t374_ok : checkShortTree certSigmaS1Tbl st_618 0 F [T,T,T] t374 = true := rfl
private def t362 : ShortTree := SN (some h363) t364 t374
private theorem t362_ok : checkShortTree certSigmaS1Tbl st_618 0 F [T,T] t362 = true := checkShortTree_node_of h363_ok t364_ok t374_ok
private def t356 : ShortTree := SN (some h357) t358 t362
private theorem t356_ok : checkShortTree certSigmaS1Tbl st_618 0 F [T] t356 = true := checkShortTree_node_of h357_ok t358_ok t362_ok
private def t354 : ShortTree := SN none t355 t356
private theorem t354_ok : checkShortTree certSigmaS1Tbl st_618 0 F [] t354 = true := checkShortTree_node_of rfl t355_ok t356_ok
private theorem st_618_ok : ∃ st mv, certSigmaS1Tbl.get 618 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_618) (mv := MF 0 F (LS (SW 1118 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t354) rfl (checkSigmaMove_freeze_of rfl rfl t354_ok)

private def st_619 : SState := (SS [(SF [0,0] [[T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [0,2,0] [[],[]] [] []),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[T]] [] []),(SF [1,2,1] [[],[]] [] []),(SF [2,0,2] [[],[]] [] []),(SF [2,1,2] [[],[]] [] []),(SF [2,2] [[T]] [] [])] 0)
private def h377 : HereWit := (HS (SW 639 1 2 0 0 [0,2,3,4,1,6,5,7]))
private theorem h377_ok : checkHereWit certSigmaS1Tbl st_619 0 [F] h377 = true := rfl
private def h379 : HereWit := (HS (SW 640 1 2 0 0 [0,2,3,4,1,6,5,7]))
private theorem h379_ok : checkHereWit certSigmaS1Tbl st_619 0 [F,F] h379 = true := rfl
private def t380 : ShortTree := PF
private theorem t380_ok : checkShortTree certSigmaS1Tbl st_619 0 T [F,F,F] t380 = true := rfl
private def h382 : HereWit := (HS (SW 1126 1 2 0 0 [0,2,3,4,1,6,5,7]))
private theorem h382_ok : checkHereWit certSigmaS1Tbl st_619 0 [F,F,T] h382 = true := rfl
private def h384 : HereWit := (DF 0)
private theorem h384_ok : checkHereWit certSigmaS1Tbl st_619 0 [F,F,T,F] h384 = true := rfl
private def t385 : ShortTree := (SN (some (DF 0)) PF (SN (some (HS (SW 1127 1 2 0 0 [0,2,3,4,1,6,5,7]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF) PF)))
private theorem t385_ok : checkShortTree certSigmaS1Tbl st_619 0 T [F,F,T,F,F] t385 = true := rfl
private def t386 : ShortTree := (SN (some (HS (SW 1128 1 2 0 0 [0,2,3,4,1,6,5,7]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 1129 1 2 0 0 [0,2,3,4,1,6,5,7]))) PF) PF))) PF) PF))
private theorem t386_ok : checkShortTree certSigmaS1Tbl st_619 0 T [F,F,T,F,T] t386 = true := rfl
private def t383 : ShortTree := SN (some h384) t385 t386
private theorem t383_ok : checkShortTree certSigmaS1Tbl st_619 0 T [F,F,T,F] t383 = true := checkShortTree_node_of h384_ok t385_ok t386_ok
private def t387 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1130 1 2 0 0 [0,2,3,4,1,6,5,7]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF)
private theorem t387_ok : checkShortTree certSigmaS1Tbl st_619 0 T [F,F,T,T] t387 = true := rfl
private def t381 : ShortTree := SN (some h382) t383 t387
private theorem t381_ok : checkShortTree certSigmaS1Tbl st_619 0 T [F,F,T] t381 = true := checkShortTree_node_of h382_ok t383_ok t387_ok
private def t378 : ShortTree := SN (some h379) t380 t381
private theorem t378_ok : checkShortTree certSigmaS1Tbl st_619 0 T [F,F] t378 = true := checkShortTree_node_of h379_ok t380_ok t381_ok
private def h389 : HereWit := (DF 0)
private theorem h389_ok : checkHereWit certSigmaS1Tbl st_619 0 [F,T] h389 = true := rfl
private def t390 : ShortTree := (PL 0 1)
private theorem t390_ok : checkShortTree certSigmaS1Tbl st_619 0 T [F,T,F] t390 = true := rfl
private def h392 : HereWit := (DF 0)
private theorem h392_ok : checkHereWit certSigmaS1Tbl st_619 0 [F,T,T] h392 = true := rfl
private def h394 : HereWit := (DF 0)
private theorem h394_ok : checkHereWit certSigmaS1Tbl st_619 0 [F,T,T,F] h394 = true := rfl
private def t395 : ShortTree := (SN (some (HS (SW 1131 1 2 0 0 [0,2,3,4,1,6,5,7]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 1) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (HS (SW 1132 1 2 0 0 [0,2,3,4,1,6,5,7]))) PF) PF)) PF) PF)))
private theorem t395_ok : checkShortTree certSigmaS1Tbl st_619 0 T [F,T,T,F,F] t395 = true := rfl
private def t396 : ShortTree := PF
private theorem t396_ok : checkShortTree certSigmaS1Tbl st_619 0 T [F,T,T,F,T] t396 = true := rfl
private def t393 : ShortTree := SN (some h394) t395 t396
private theorem t393_ok : checkShortTree certSigmaS1Tbl st_619 0 T [F,T,T,F] t393 = true := checkShortTree_node_of h394_ok t395_ok t396_ok
private def t397 : ShortTree := PF
private theorem t397_ok : checkShortTree certSigmaS1Tbl st_619 0 T [F,T,T,T] t397 = true := rfl
private def t391 : ShortTree := SN (some h392) t393 t397
private theorem t391_ok : checkShortTree certSigmaS1Tbl st_619 0 T [F,T,T] t391 = true := checkShortTree_node_of h392_ok t393_ok t397_ok
private def t388 : ShortTree := SN (some h389) t390 t391
private theorem t388_ok : checkShortTree certSigmaS1Tbl st_619 0 T [F,T] t388 = true := checkShortTree_node_of h389_ok t390_ok t391_ok
private def t376 : ShortTree := SN (some h377) t378 t388
private theorem t376_ok : checkShortTree certSigmaS1Tbl st_619 0 T [F] t376 = true := checkShortTree_node_of h377_ok t378_ok t388_ok
private def h399 : HereWit := (DF 0)
private theorem h399_ok : checkHereWit certSigmaS1Tbl st_619 0 [T] h399 = true := rfl
private def h401 : HereWit := (HS (SW 1133 1 2 0 0 [0,3,2,4,1,6,7,5]))
private theorem h401_ok : checkHereWit certSigmaS1Tbl st_619 0 [T,F] h401 = true := rfl
private def h403 : HereWit := (HS (SW 1134 1 2 0 0 [0,3,2,4,1,6,7,5]))
private theorem h403_ok : checkHereWit certSigmaS1Tbl st_619 0 [T,F,F] h403 = true := rfl
private def t404 : ShortTree := PF
private theorem t404_ok : checkShortTree certSigmaS1Tbl st_619 0 T [T,F,F,F] t404 = true := rfl
private def h406 : HereWit := (DF 0)
private theorem h406_ok : checkHereWit certSigmaS1Tbl st_619 0 [T,F,F,T] h406 = true := rfl
private def h408 : HereWit := (HS (SW 1135 1 2 0 0 [0,3,2,4,1,6,7,5]))
private theorem h408_ok : checkHereWit certSigmaS1Tbl st_619 0 [T,F,F,T,F] h408 = true := rfl
private def t409 : ShortTree := (SN (some (HS (SW 1136 1 2 0 0 [0,3,2,4,1,6,7,5]))) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF) PF)))
private theorem t409_ok : checkShortTree certSigmaS1Tbl st_619 0 T [T,F,F,T,F,F] t409 = true := rfl
private def t410 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 1) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF))
private theorem t410_ok : checkShortTree certSigmaS1Tbl st_619 0 T [T,F,F,T,F,T] t410 = true := rfl
private def t407 : ShortTree := SN (some h408) t409 t410
private theorem t407_ok : checkShortTree certSigmaS1Tbl st_619 0 T [T,F,F,T,F] t407 = true := checkShortTree_node_of h408_ok t409_ok t410_ok
private def t411 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF)) PF) PF)
private theorem t411_ok : checkShortTree certSigmaS1Tbl st_619 0 T [T,F,F,T,T] t411 = true := rfl
private def t405 : ShortTree := SN (some h406) t407 t411
private theorem t405_ok : checkShortTree certSigmaS1Tbl st_619 0 T [T,F,F,T] t405 = true := checkShortTree_node_of h406_ok t407_ok t411_ok
private def t402 : ShortTree := SN (some h403) t404 t405
private theorem t402_ok : checkShortTree certSigmaS1Tbl st_619 0 T [T,F,F] t402 = true := checkShortTree_node_of h403_ok t404_ok t405_ok
private def t412 : ShortTree := (PL 0 1)
private theorem t412_ok : checkShortTree certSigmaS1Tbl st_619 0 T [T,F,T] t412 = true := rfl
private def t400 : ShortTree := SN (some h401) t402 t412
private theorem t400_ok : checkShortTree certSigmaS1Tbl st_619 0 T [T,F] t400 = true := checkShortTree_node_of h401_ok t402_ok t412_ok
private def t413 : ShortTree := (PL 0 1)
private theorem t413_ok : checkShortTree certSigmaS1Tbl st_619 0 T [T,T] t413 = true := rfl
private def t398 : ShortTree := SN (some h399) t400 t413
private theorem t398_ok : checkShortTree certSigmaS1Tbl st_619 0 T [T] t398 = true := checkShortTree_node_of h399_ok t400_ok t413_ok
private def t375 : ShortTree := SN none t376 t398
private theorem t375_ok : checkShortTree certSigmaS1Tbl st_619 0 T [] t375 = true := checkShortTree_node_of rfl t376_ok t398_ok
private theorem st_619_ok : ∃ st mv, certSigmaS1Tbl.get 619 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_619) (mv := MF 0 T (LS (SW 1125 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t375) rfl (checkSigmaMove_freeze_of rfl rfl t375_ok)

private def st_620 : SState := (SS [(SF [0,0] [[F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[F,F]] [F] [])] 0)
private def t415 : ShortTree := (PR 0 1)
private theorem t415_ok : checkShortTree certSigmaS1Tbl st_620 0 F [F] t415 = true := rfl
private def h417 : HereWit := (HS (SW 1138 1 2 0 0 [0,3,2,4,1,6,7,5]))
private theorem h417_ok : checkHereWit certSigmaS1Tbl st_620 0 [T] h417 = true := rfl
private def h419 : HereWit := (DF 0)
private theorem h419_ok : checkHereWit certSigmaS1Tbl st_620 0 [F,T] h419 = true := rfl
private def t420 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 1) (SN (some (HS (SW 1139 1 2 0 0 [0,3,2,4,1,6,7,5]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1140 1 2 0 0 [0,3,2,4,1,6,7,5]))) (SL (DF 0)) PF)) PF))) (PR 0 1)) PF)))
private theorem t420_ok : checkShortTree certSigmaS1Tbl st_620 0 F [F,F,T] t420 = true := rfl
private def t421 : ShortTree := (PR 0 1)
private theorem t421_ok : checkShortTree certSigmaS1Tbl st_620 0 F [T,F,T] t421 = true := rfl
private def t418 : ShortTree := SN (some h419) t420 t421
private theorem t418_ok : checkShortTree certSigmaS1Tbl st_620 0 F [F,T] t418 = true := checkShortTree_node_of h419_ok t420_ok t421_ok
private def h423 : HereWit := (HS (SW 1141 1 2 0 0 [0,3,2,4,1,6,7,5]))
private theorem h423_ok : checkHereWit certSigmaS1Tbl st_620 0 [T,T] h423 = true := rfl
private def h425 : HereWit := (DF 0)
private theorem h425_ok : checkHereWit certSigmaS1Tbl st_620 0 [F,T,T] h425 = true := rfl
private def h427 : HereWit := (DF 0)
private theorem h427_ok : checkHereWit certSigmaS1Tbl st_620 0 [F,F,T,T] h427 = true := rfl
private def t428 : ShortTree := PF
private theorem t428_ok : checkShortTree certSigmaS1Tbl st_620 0 F [F,F,F,T,T] t428 = true := rfl
private def t429 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF)) PF))
private theorem t429_ok : checkShortTree certSigmaS1Tbl st_620 0 F [T,F,F,T,T] t429 = true := rfl
private def t426 : ShortTree := SN (some h427) t428 t429
private theorem t426_ok : checkShortTree certSigmaS1Tbl st_620 0 F [F,F,T,T] t426 = true := checkShortTree_node_of h427_ok t428_ok t429_ok
private def t430 : ShortTree := (SN (some (HS (SW 1142 1 2 0 0 [0,3,2,4,1,6,7,5]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF))) PF) PF)
private theorem t430_ok : checkShortTree certSigmaS1Tbl st_620 0 F [T,F,T,T] t430 = true := rfl
private def t424 : ShortTree := SN (some h425) t426 t430
private theorem t424_ok : checkShortTree certSigmaS1Tbl st_620 0 F [F,T,T] t424 = true := checkShortTree_node_of h425_ok t426_ok t430_ok
private def t431 : ShortTree := PF
private theorem t431_ok : checkShortTree certSigmaS1Tbl st_620 0 F [T,T,T] t431 = true := rfl
private def t422 : ShortTree := SN (some h423) t424 t431
private theorem t422_ok : checkShortTree certSigmaS1Tbl st_620 0 F [T,T] t422 = true := checkShortTree_node_of h423_ok t424_ok t431_ok
private def t416 : ShortTree := SN (some h417) t418 t422
private theorem t416_ok : checkShortTree certSigmaS1Tbl st_620 0 F [T] t416 = true := checkShortTree_node_of h417_ok t418_ok t422_ok
private def t414 : ShortTree := SN none t415 t416
private theorem t414_ok : checkShortTree certSigmaS1Tbl st_620 0 F [] t414 = true := checkShortTree_node_of rfl t415_ok t416_ok
private theorem st_620_ok : ∃ st mv, certSigmaS1Tbl.get 620 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_620) (mv := MF 0 F (LS (SW 1137 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t414) rfl (checkSigmaMove_freeze_of rfl rfl t414_ok)

private def sl0 : List SigmaMove := [
  (MF 0 F (LS (SW 1143 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PR 0 1) (SN (some (HS (SW 1144 1 2 0 0 [0,3,2,4,1,6,7,5]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 1) (SN (some (HS (SW 1145 1 2 0 0 [0,3,2,4,1,6,7,5]))) (SN (some (DF 0)) (PR 2 1) (PR 0 1)) PF))) (PR 0 1)) (PR 2 1))))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS1Tbl 621 sl0 = true := rfl

private def sl1 : List SigmaMove := [
  (MF 0 F (LS (SW 1146 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PR 0 1) (SN (some (HS (SW 1147 1 2 0 0 [0,3,2,4,1,6,7,5]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 1) (SN (some (HS (SW 1148 1 2 0 0 [0,3,2,4,1,6,7,5]))) (SN (some (DF 0)) (PR 1 1) (PR 0 1)) PF))) (PR 0 1)) (PR 1 1))))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS1Tbl 622 sl1 = true := rfl

private def st_623 : SState := (SS [(SF [0,0] [[F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T]] [T] [])] 0)
private def t433 : ShortTree := (SN (some (HS (SW 1150 1 2 0 0 [0,3,2,4,1,6,7,5]))) (PR 0 1) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1151 1 2 0 0 [0,3,2,4,1,6,7,5]))) (PR 0 1) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 1) (PR 0 1)) PF))) PF) (PR 1 1)))
private theorem t433_ok : checkShortTree certSigmaS1Tbl st_623 0 F [F] t433 = true := rfl
private def h435 : HereWit := (DF 0)
private theorem h435_ok : checkHereWit certSigmaS1Tbl st_623 0 [T] h435 = true := rfl
private def h437 : HereWit := (DF 0)
private theorem h437_ok : checkHereWit certSigmaS1Tbl st_623 0 [F,T] h437 = true := rfl
private def h439 : HereWit := (DF 0)
private theorem h439_ok : checkHereWit certSigmaS1Tbl st_623 0 [F,F,T] h439 = true := rfl
private def t440 : ShortTree := PF
private theorem t440_ok : checkShortTree certSigmaS1Tbl st_623 0 F [F,F,F,T] t440 = true := rfl
private def h442 : HereWit := (HS (SW 1152 1 2 0 0 [0,3,2,4,1,6,7,5]))
private theorem h442_ok : checkHereWit certSigmaS1Tbl st_623 0 [T,F,F,T] h442 = true := rfl
private def t443 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1153 1 2 0 0 [0,3,2,4,1,6,7,5]))) (PR 1 1) (SL (DF 0)))) PF) PF))) PF)
private theorem t443_ok : checkShortTree certSigmaS1Tbl st_623 0 F [F,T,F,F,T] t443 = true := rfl
private def t444 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 1) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (PR 0 1))) PF) PF)) PF)
private theorem t444_ok : checkShortTree certSigmaS1Tbl st_623 0 F [T,T,F,F,T] t444 = true := rfl
private def t441 : ShortTree := SN (some h442) t443 t444
private theorem t441_ok : checkShortTree certSigmaS1Tbl st_623 0 F [T,F,F,T] t441 = true := checkShortTree_node_of h442_ok t443_ok t444_ok
private def t438 : ShortTree := SN (some h439) t440 t441
private theorem t438_ok : checkShortTree certSigmaS1Tbl st_623 0 F [F,F,T] t438 = true := checkShortTree_node_of h439_ok t440_ok t441_ok
private def t445 : ShortTree := (PR 0 1)
private theorem t445_ok : checkShortTree certSigmaS1Tbl st_623 0 F [T,F,T] t445 = true := rfl
private def t436 : ShortTree := SN (some h437) t438 t445
private theorem t436_ok : checkShortTree certSigmaS1Tbl st_623 0 F [F,T] t436 = true := checkShortTree_node_of h437_ok t438_ok t445_ok
private def t446 : ShortTree := (PR 0 1)
private theorem t446_ok : checkShortTree certSigmaS1Tbl st_623 0 F [T,T] t446 = true := rfl
private def t434 : ShortTree := SN (some h435) t436 t446
private theorem t434_ok : checkShortTree certSigmaS1Tbl st_623 0 F [T] t434 = true := checkShortTree_node_of h435_ok t436_ok t446_ok
private def t432 : ShortTree := SN none t433 t434
private theorem t432_ok : checkShortTree certSigmaS1Tbl st_623 0 F [] t432 = true := checkShortTree_node_of rfl t433_ok t434_ok
private theorem st_623_ok : ∃ st mv, certSigmaS1Tbl.get 623 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_623) (mv := MF 0 F (LS (SW 1149 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t432) rfl (checkSigmaMove_freeze_of rfl rfl t432_ok)

private def sl2 : List SigmaMove := [
  (MF 0 F (LS (SW 1154 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PR 0 1) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1155 1 2 0 0 [0,3,2,4,1,6,7,5]))) (PR 0 1) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 1) (PR 0 1)) PF))) (PR 0 1)) (PR 1 1))))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS1Tbl 624 sl2 = true := rfl

private def st_625 : SState := (SS [(SF [0,0] [[T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,2] [[T,F]] [F] [])] 0)
private def t448 : ShortTree := (SN (some (DF 1)) (PR 1 1) (PR 0 1))
private theorem t448_ok : checkShortTree certSigmaS1Tbl st_625 0 F [F] t448 = true := rfl
private def h450 : HereWit := (DF 0)
private theorem h450_ok : checkHereWit certSigmaS1Tbl st_625 0 [T] h450 = true := rfl
private def h452 : HereWit := (HS (SW 1157 1 2 0 0 [0,2,3,4,1,6,5,7]))
private theorem h452_ok : checkHereWit certSigmaS1Tbl st_625 0 [F,T] h452 = true := rfl
private def h454 : HereWit := (DF 0)
private theorem h454_ok : checkHereWit certSigmaS1Tbl st_625 0 [F,F,T] h454 = true := rfl
private def t455 : ShortTree := PF
private theorem t455_ok : checkShortTree certSigmaS1Tbl st_625 0 F [F,F,F,T] t455 = true := rfl
private def h457 : HereWit := (DF 0)
private theorem h457_ok : checkHereWit certSigmaS1Tbl st_625 0 [T,F,F,T] h457 = true := rfl
private def t458 : ShortTree := (SN (some (HS (SW 1158 1 2 0 0 [0,2,3,4,1,6,5,7]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 1) (SL (DF 0)))) PF) PF))) PF)
private theorem t458_ok : checkShortTree certSigmaS1Tbl st_625 0 F [F,T,F,F,T] t458 = true := rfl
private def t459 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 1) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (PR 1 1))) PF) PF)) PF)
private theorem t459_ok : checkShortTree certSigmaS1Tbl st_625 0 F [T,T,F,F,T] t459 = true := rfl
private def t456 : ShortTree := SN (some h457) t458 t459
private theorem t456_ok : checkShortTree certSigmaS1Tbl st_625 0 F [T,F,F,T] t456 = true := checkShortTree_node_of h457_ok t458_ok t459_ok
private def t453 : ShortTree := SN (some h454) t455 t456
private theorem t453_ok : checkShortTree certSigmaS1Tbl st_625 0 F [F,F,T] t453 = true := checkShortTree_node_of h454_ok t455_ok t456_ok
private def t460 : ShortTree := (PR 1 1)
private theorem t460_ok : checkShortTree certSigmaS1Tbl st_625 0 F [T,F,T] t460 = true := rfl
private def t451 : ShortTree := SN (some h452) t453 t460
private theorem t451_ok : checkShortTree certSigmaS1Tbl st_625 0 F [F,T] t451 = true := checkShortTree_node_of h452_ok t453_ok t460_ok
private def t461 : ShortTree := (PR 0 1)
private theorem t461_ok : checkShortTree certSigmaS1Tbl st_625 0 F [T,T] t461 = true := rfl
private def t449 : ShortTree := SN (some h450) t451 t461
private theorem t449_ok : checkShortTree certSigmaS1Tbl st_625 0 F [T] t449 = true := checkShortTree_node_of h450_ok t451_ok t461_ok
private def t447 : ShortTree := SN none t448 t449
private theorem t447_ok : checkShortTree certSigmaS1Tbl st_625 0 F [] t447 = true := checkShortTree_node_of rfl t448_ok t449_ok
private theorem st_625_ok : ∃ st mv, certSigmaS1Tbl.get 625 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_625) (mv := MF 0 F (LS (SW 1156 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t447) rfl (checkSigmaMove_freeze_of rfl rfl t447_ok)

private def sl3 : List SigmaMove := [
  (MF 2 F (LS (SW 1159 2 0 1 0 [8,6,7,2,0,1,5,3,4])) (SN none (SN (some (HS (SW 1160 0 1 0 0 [6,0,2,1,7,3,4,5]))) (PR 2 2) (SN (some (DF 8)) (SN (some (DF 2)) (SN (some (HS (SW 1161 0 1 0 0 [6,0,2,1,7,3,4,5]))) PF (SN (some (DF 8)) (PR 2 2) (SN (some (DF 2)) (SN (some (DF 2)) (PR 8 1) (PR 2 2)) PF))) PF) (PR 8 1))) (PR 8 1)))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS1Tbl 626 sl3 = true := rfl

private def sl4 : List SigmaMove := [
  (MF 1 F (LS (SW 1162 1 0 2 0 [4,3,5,1,0,2,7,6,8])) (SN none (SN (some (HS (SW 1163 0 2 0 0 [3,0,1,2,4,5,6,7]))) (PR 1 2) (SN (some (DF 4)) (SN (some (DF 1)) (SN (some (HS (SW 1164 0 2 0 0 [3,0,1,2,4,5,6,7]))) PF (SN (some (DF 4)) (PR 1 2) (SN (some (DF 1)) (SN (some (DF 1)) (PR 4 1) (PR 1 2)) PF))) PF) (PR 4 1))) (PR 4 1)))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS1Tbl 627 sl4 = true := rfl

private def st_628 : SState := (SS [(SF [0,0] [[T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2,0,2] [[T],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[T,T]] [T] [])] 0)
private def h464 : HereWit := (HS (SW 1166 1 2 0 0 [0,2,3,4,1,6,5,7]))
private theorem h464_ok : checkHereWit certSigmaS1Tbl st_628 0 [F] h464 = true := rfl
private def h466 : HereWit := (HS (SW 1167 1 2 0 0 [0,2,3,4,1,6,5,7]))
private theorem h466_ok : checkHereWit certSigmaS1Tbl st_628 0 [F,F] h466 = true := rfl
private def t467 : ShortTree := PF
private theorem t467_ok : checkShortTree certSigmaS1Tbl st_628 0 T [F,F,F] t467 = true := rfl
private def h469 : HereWit := (DF 0)
private theorem h469_ok : checkHereWit certSigmaS1Tbl st_628 0 [F,F,T] h469 = true := rfl
private def h471 : HereWit := (HS (SW 1168 1 2 0 0 [0,2,3,4,1,6,5,7]))
private theorem h471_ok : checkHereWit certSigmaS1Tbl st_628 0 [F,F,T,F] h471 = true := rfl
private def t472 : ShortTree := (SN (some (HS (SW 1169 1 2 0 0 [0,2,3,4,1,6,5,7]))) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF) PF)))
private theorem t472_ok : checkShortTree certSigmaS1Tbl st_628 0 T [F,F,T,F,F] t472 = true := rfl
private def t473 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 1) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) PF))
private theorem t473_ok : checkShortTree certSigmaS1Tbl st_628 0 T [F,F,T,F,T] t473 = true := rfl
private def t470 : ShortTree := SN (some h471) t472 t473
private theorem t470_ok : checkShortTree certSigmaS1Tbl st_628 0 T [F,F,T,F] t470 = true := checkShortTree_node_of h471_ok t472_ok t473_ok
private def t474 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF)
private theorem t474_ok : checkShortTree certSigmaS1Tbl st_628 0 T [F,F,T,T] t474 = true := rfl
private def t468 : ShortTree := SN (some h469) t470 t474
private theorem t468_ok : checkShortTree certSigmaS1Tbl st_628 0 T [F,F,T] t468 = true := checkShortTree_node_of h469_ok t470_ok t474_ok
private def t465 : ShortTree := SN (some h466) t467 t468
private theorem t465_ok : checkShortTree certSigmaS1Tbl st_628 0 T [F,F] t465 = true := checkShortTree_node_of h466_ok t467_ok t468_ok
private def t475 : ShortTree := (PL 0 1)
private theorem t475_ok : checkShortTree certSigmaS1Tbl st_628 0 T [F,T] t475 = true := rfl
private def t463 : ShortTree := SN (some h464) t465 t475
private theorem t463_ok : checkShortTree certSigmaS1Tbl st_628 0 T [F] t463 = true := checkShortTree_node_of h464_ok t465_ok t475_ok
private def t476 : ShortTree := (PL 0 1)
private theorem t476_ok : checkShortTree certSigmaS1Tbl st_628 0 T [T] t476 = true := rfl
private def t462 : ShortTree := SN none t463 t476
private theorem t462_ok : checkShortTree certSigmaS1Tbl st_628 0 T [] t462 = true := checkShortTree_node_of rfl t463_ok t476_ok
private theorem st_628_ok : ∃ st mv, certSigmaS1Tbl.get 628 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_628) (mv := MF 0 T (LS (SW 1165 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t462) rfl (checkSigmaMove_freeze_of rfl rfl t462_ok)

private def st_629 : SState := (SS [(SF [0,0] [[F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,F]] [] [F])] 0)
private def t478 : ShortTree := (PR 0 1)
private theorem t478_ok : checkShortTree certSigmaS1Tbl st_629 0 F [F] t478 = true := rfl
private def h480 : HereWit := (HS (SW 1171 1 2 0 0 [0,3,2,4,1,6,7,5]))
private theorem h480_ok : checkHereWit certSigmaS1Tbl st_629 0 [T] h480 = true := rfl
private def h482 : HereWit := (DF 0)
private theorem h482_ok : checkHereWit certSigmaS1Tbl st_629 0 [F,T] h482 = true := rfl
private def t483 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 1) (SN (some (HS (SW 1172 1 2 0 0 [0,3,2,4,1,6,7,5]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1173 1 2 0 0 [0,3,2,4,1,6,7,5]))) (SL (DF 0)) PF)) PF))) (PR 0 1)) PF)))
private theorem t483_ok : checkShortTree certSigmaS1Tbl st_629 0 F [F,F,T] t483 = true := rfl
private def t484 : ShortTree := (PR 0 0)
private theorem t484_ok : checkShortTree certSigmaS1Tbl st_629 0 F [T,F,T] t484 = true := rfl
private def t481 : ShortTree := SN (some h482) t483 t484
private theorem t481_ok : checkShortTree certSigmaS1Tbl st_629 0 F [F,T] t481 = true := checkShortTree_node_of h482_ok t483_ok t484_ok
private def h486 : HereWit := (HS (SW 1174 1 2 0 0 [0,3,2,4,1,6,7,5]))
private theorem h486_ok : checkHereWit certSigmaS1Tbl st_629 0 [T,T] h486 = true := rfl
private def h488 : HereWit := (DF 0)
private theorem h488_ok : checkHereWit certSigmaS1Tbl st_629 0 [F,T,T] h488 = true := rfl
private def h490 : HereWit := (DF 0)
private theorem h490_ok : checkHereWit certSigmaS1Tbl st_629 0 [F,F,T,T] h490 = true := rfl
private def t491 : ShortTree := PF
private theorem t491_ok : checkShortTree certSigmaS1Tbl st_629 0 F [F,F,F,T,T] t491 = true := rfl
private def h493 : HereWit := (HS (SW 1175 1 2 0 0 [0,3,2,4,1,6,7,5]))
private theorem h493_ok : checkHereWit certSigmaS1Tbl st_629 0 [T,F,F,T,T] h493 = true := rfl
private def t494 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF)
private theorem t494_ok : checkShortTree certSigmaS1Tbl st_629 0 F [F,T,F,F,T,T] t494 = true := rfl
private def t495 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1176 1 2 0 0 [0,3,2,4,1,6,7,5]))) (SL (DF 0)) (SL (DF 0)))) PF) PF)) PF)
private theorem t495_ok : checkShortTree certSigmaS1Tbl st_629 0 F [T,T,F,F,T,T] t495 = true := rfl
private def t492 : ShortTree := SN (some h493) t494 t495
private theorem t492_ok : checkShortTree certSigmaS1Tbl st_629 0 F [T,F,F,T,T] t492 = true := checkShortTree_node_of h493_ok t494_ok t495_ok
private def t489 : ShortTree := SN (some h490) t491 t492
private theorem t489_ok : checkShortTree certSigmaS1Tbl st_629 0 F [F,F,T,T] t489 = true := checkShortTree_node_of h490_ok t491_ok t492_ok
private def t496 : ShortTree := (SN (some (HS (SW 1177 1 2 0 0 [0,3,2,4,1,6,7,5]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF))) PF) PF)
private theorem t496_ok : checkShortTree certSigmaS1Tbl st_629 0 F [T,F,T,T] t496 = true := rfl
private def t487 : ShortTree := SN (some h488) t489 t496
private theorem t487_ok : checkShortTree certSigmaS1Tbl st_629 0 F [F,T,T] t487 = true := checkShortTree_node_of h488_ok t489_ok t496_ok
private def t497 : ShortTree := PF
private theorem t497_ok : checkShortTree certSigmaS1Tbl st_629 0 F [T,T,T] t497 = true := rfl
private def t485 : ShortTree := SN (some h486) t487 t497
private theorem t485_ok : checkShortTree certSigmaS1Tbl st_629 0 F [T,T] t485 = true := checkShortTree_node_of h486_ok t487_ok t497_ok
private def t479 : ShortTree := SN (some h480) t481 t485
private theorem t479_ok : checkShortTree certSigmaS1Tbl st_629 0 F [T] t479 = true := checkShortTree_node_of h480_ok t481_ok t485_ok
private def t477 : ShortTree := SN none t478 t479
private theorem t477_ok : checkShortTree certSigmaS1Tbl st_629 0 F [] t477 = true := checkShortTree_node_of rfl t478_ok t479_ok
private theorem st_629_ok : ∃ st mv, certSigmaS1Tbl.get 629 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_629) (mv := MF 0 F (LS (SW 1170 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t477) rfl (checkSigmaMove_freeze_of rfl rfl t477_ok)

private def st_630 : SState := (SS [(SF [0,0] [[F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F]] [] [T])] 0)
private def t499 : ShortTree := (PL 0 1)
private theorem t499_ok : checkShortTree certSigmaS1Tbl st_630 0 T [F] t499 = true := rfl
private def h501 : HereWit := (HS (SW 1179 1 2 0 0 [0,3,2,4,1,6,7,5]))
private theorem h501_ok : checkHereWit certSigmaS1Tbl st_630 0 [T] h501 = true := rfl
private def h503 : HereWit := (DF 0)
private theorem h503_ok : checkHereWit certSigmaS1Tbl st_630 0 [T,F] h503 = true := rfl
private def h505 : HereWit := (DF 0)
private theorem h505_ok : checkHereWit certSigmaS1Tbl st_630 0 [T,F,F] h505 = true := rfl
private def t506 : ShortTree := PF
private theorem t506_ok : checkShortTree certSigmaS1Tbl st_630 0 T [T,F,F,F] t506 = true := rfl
private def h508 : HereWit := (DF 0)
private theorem h508_ok : checkHereWit certSigmaS1Tbl st_630 0 [T,F,F,T] h508 = true := rfl
private def t509 : ShortTree := (SN (some (DF 0)) (PL 0 1) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 2 2) (SN (some (HS (SW 1180 1 2 0 0 [0,3,2,4,1,6,7,5]))) (SL (DF 0)) PF))) PF) PF)))
private theorem t509_ok : checkShortTree certSigmaS1Tbl st_630 0 T [T,F,F,T,F] t509 = true := rfl
private def t510 : ShortTree := (SN (some (HS (SW 1181 1 2 0 0 [0,3,2,4,1,6,7,5]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 1))) PF) PF)) PF) PF)
private theorem t510_ok : checkShortTree certSigmaS1Tbl st_630 0 T [T,F,F,T,T] t510 = true := rfl
private def t507 : ShortTree := SN (some h508) t509 t510
private theorem t507_ok : checkShortTree certSigmaS1Tbl st_630 0 T [T,F,F,T] t507 = true := checkShortTree_node_of h508_ok t509_ok t510_ok
private def t504 : ShortTree := SN (some h505) t506 t507
private theorem t504_ok : checkShortTree certSigmaS1Tbl st_630 0 T [T,F,F] t504 = true := checkShortTree_node_of h505_ok t506_ok t507_ok
private def t511 : ShortTree := (PL 2 2)
private theorem t511_ok : checkShortTree certSigmaS1Tbl st_630 0 T [T,F,T] t511 = true := rfl
private def t502 : ShortTree := SN (some h503) t504 t511
private theorem t502_ok : checkShortTree certSigmaS1Tbl st_630 0 T [T,F] t502 = true := checkShortTree_node_of h503_ok t504_ok t511_ok
private def t512 : ShortTree := (PL 2 2)
private theorem t512_ok : checkShortTree certSigmaS1Tbl st_630 0 T [T,T] t512 = true := rfl
private def t500 : ShortTree := SN (some h501) t502 t512
private theorem t500_ok : checkShortTree certSigmaS1Tbl st_630 0 T [T] t500 = true := checkShortTree_node_of h501_ok t502_ok t512_ok
private def t498 : ShortTree := SN none t499 t500
private theorem t498_ok : checkShortTree certSigmaS1Tbl st_630 0 T [] t498 = true := checkShortTree_node_of rfl t499_ok t500_ok
private theorem st_630_ok : ∃ st mv, certSigmaS1Tbl.get 630 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_630) (mv := MF 0 T (LS (SW 1178 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t498) rfl (checkSigmaMove_freeze_of rfl rfl t498_ok)

private def sl5 : List SigmaMove := [
  (MF 1 T (LS (SW 1182 1 0 2 0 [4,3,5,1,0,2,7,6,8])) (SN none (SN (some (HS (SW 1183 0 2 0 0 [3,0,1,2,4,5,7,6]))) (PL 1 1) (SN (some (HS (SW 1184 0 2 0 0 [3,0,1,2,4,5,7,6]))) (PL 5 2) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1185 0 2 0 0 [3,0,1,2,4,5,7,6]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (PL 5 2) (PL 1 1)) (PL 1 1))) PF) PF))) (SN (some (DF 4)) (PL 4 1) (PL 5 2))))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS1Tbl 631 sl5 = true := rfl

private def sl6 : List SigmaMove := [
  (MF 0 T (LS (SW 1186 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (HS (SW 1187 1 2 0 0 [0,3,2,4,1,6,7,5]))) (PL 0 1) (SN (some (HS (SW 1188 1 2 0 0 [0,3,2,4,1,6,7,5]))) (PL 1 2) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1189 1 2 0 0 [0,3,2,4,1,6,7,5]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 1 2) (PL 0 1)) (PL 0 1))) PF) PF))) (SN (some (DF 0)) (PL 0 1) (PL 1 2))))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS1Tbl 632 sl6 = true := rfl

private def st_633 : SState := (SS [(SF [0,0] [[T,F,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,F,F]] [] [T])] 0)
private def t514 : ShortTree := (PL 0 1)
private theorem t514_ok : checkShortTree certSigmaS1Tbl st_633 0 T [F] t514 = true := rfl
private def h516 : HereWit := (DF 1)
private theorem h516_ok : checkHereWit certSigmaS1Tbl st_633 0 [T] h516 = true := rfl
private def h518 : HereWit := (DF 0)
private theorem h518_ok : checkHereWit certSigmaS1Tbl st_633 0 [T,F] h518 = true := rfl
private def h520 : HereWit := (DF 0)
private theorem h520_ok : checkHereWit certSigmaS1Tbl st_633 0 [T,F,F] h520 = true := rfl
private def t521 : ShortTree := PF
private theorem t521_ok : checkShortTree certSigmaS1Tbl st_633 0 T [T,F,F,F] t521 = true := rfl
private def h523 : HereWit := (HS (SW 1191 1 2 0 0 [0,3,2,4,1,6,7,5]))
private theorem h523_ok : checkHereWit certSigmaS1Tbl st_633 0 [T,F,F,T] h523 = true := rfl
private def t524 : ShortTree := (SN (some (DF 0)) (PL 0 1) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1192 1 2 0 0 [0,3,2,4,1,6,7,5]))) (PL 1 2) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t524_ok : checkShortTree certSigmaS1Tbl st_633 0 T [T,F,F,T,F] t524 = true := rfl
private def t525 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 1))) PF) PF)) PF) PF)
private theorem t525_ok : checkShortTree certSigmaS1Tbl st_633 0 T [T,F,F,T,T] t525 = true := rfl
private def t522 : ShortTree := SN (some h523) t524 t525
private theorem t522_ok : checkShortTree certSigmaS1Tbl st_633 0 T [T,F,F,T] t522 = true := checkShortTree_node_of h523_ok t524_ok t525_ok
private def t519 : ShortTree := SN (some h520) t521 t522
private theorem t519_ok : checkShortTree certSigmaS1Tbl st_633 0 T [T,F,F] t519 = true := checkShortTree_node_of h520_ok t521_ok t522_ok
private def t526 : ShortTree := (PL 1 2)
private theorem t526_ok : checkShortTree certSigmaS1Tbl st_633 0 T [T,F,T] t526 = true := rfl
private def t517 : ShortTree := SN (some h518) t519 t526
private theorem t517_ok : checkShortTree certSigmaS1Tbl st_633 0 T [T,F] t517 = true := checkShortTree_node_of h518_ok t519_ok t526_ok
private def t527 : ShortTree := (PL 1 2)
private theorem t527_ok : checkShortTree certSigmaS1Tbl st_633 0 T [T,T] t527 = true := rfl
private def t515 : ShortTree := SN (some h516) t517 t527
private theorem t515_ok : checkShortTree certSigmaS1Tbl st_633 0 T [T] t515 = true := checkShortTree_node_of h516_ok t517_ok t527_ok
private def t513 : ShortTree := SN none t514 t515
private theorem t513_ok : checkShortTree certSigmaS1Tbl st_633 0 T [] t513 = true := checkShortTree_node_of rfl t514_ok t515_ok
private theorem st_633_ok : ∃ st mv, certSigmaS1Tbl.get 633 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_633) (mv := MF 0 T (LS (SW 1190 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t513) rfl (checkSigmaMove_freeze_of rfl rfl t513_ok)

private def st_634 : SState := (SS [(SF [0,0] [[F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,2] [[F,T]] [] [F])] 0)
private def t529 : ShortTree := (SN (some (DF 1)) (PL 1 2) (SN (some (DF 0)) (PL 0 1) (SN (some (DF 0)) (SN (some (HS (SW 1194 1 2 0 0 [0,2,3,4,1,6,5,7]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 1) (PL 1 2)) (PL 1 2))) PF) PF)))
private theorem t529_ok : checkShortTree certSigmaS1Tbl st_634 0 T [F] t529 = true := rfl
private def h531 : HereWit := (HS (SW 1195 1 2 0 0 [0,3,2,4,1,6,7,5]))
private theorem h531_ok : checkHereWit certSigmaS1Tbl st_634 0 [T] h531 = true := rfl
private def h533 : HereWit := (HS (SW 1196 1 2 0 0 [0,3,2,4,1,6,7,5]))
private theorem h533_ok : checkHereWit certSigmaS1Tbl st_634 0 [T,F] h533 = true := rfl
private def h535 : HereWit := (DF 0)
private theorem h535_ok : checkHereWit certSigmaS1Tbl st_634 0 [T,F,F] h535 = true := rfl
private def t536 : ShortTree := PF
private theorem t536_ok : checkShortTree certSigmaS1Tbl st_634 0 T [T,F,F,F] t536 = true := rfl
private def h538 : HereWit := (HS (SW 1197 1 2 0 0 [0,3,2,4,1,6,7,5]))
private theorem h538_ok : checkHereWit certSigmaS1Tbl st_634 0 [T,F,F,T] h538 = true := rfl
private def t539 : ShortTree := (SN (some (DF 1)) (PL 1 2) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 1) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t539_ok : checkShortTree certSigmaS1Tbl st_634 0 T [T,F,F,T,F] t539 = true := rfl
private def t540 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 1 2))) PF) PF)) PF) PF)
private theorem t540_ok : checkShortTree certSigmaS1Tbl st_634 0 T [T,F,F,T,T] t540 = true := rfl
private def t537 : ShortTree := SN (some h538) t539 t540
private theorem t537_ok : checkShortTree certSigmaS1Tbl st_634 0 T [T,F,F,T] t537 = true := checkShortTree_node_of h538_ok t539_ok t540_ok
private def t534 : ShortTree := SN (some h535) t536 t537
private theorem t534_ok : checkShortTree certSigmaS1Tbl st_634 0 T [T,F,F] t534 = true := checkShortTree_node_of h535_ok t536_ok t537_ok
private def t541 : ShortTree := (PL 0 1)
private theorem t541_ok : checkShortTree certSigmaS1Tbl st_634 0 T [T,F,T] t541 = true := rfl
private def t532 : ShortTree := SN (some h533) t534 t541
private theorem t532_ok : checkShortTree certSigmaS1Tbl st_634 0 T [T,F] t532 = true := checkShortTree_node_of h533_ok t534_ok t541_ok
private def t542 : ShortTree := (PL 0 1)
private theorem t542_ok : checkShortTree certSigmaS1Tbl st_634 0 T [T,T] t542 = true := rfl
private def t530 : ShortTree := SN (some h531) t532 t542
private theorem t530_ok : checkShortTree certSigmaS1Tbl st_634 0 T [T] t530 = true := checkShortTree_node_of h531_ok t532_ok t542_ok
private def t528 : ShortTree := SN none t529 t530
private theorem t528_ok : checkShortTree certSigmaS1Tbl st_634 0 T [] t528 = true := checkShortTree_node_of rfl t529_ok t530_ok
private theorem st_634_ok : ∃ st mv, certSigmaS1Tbl.get 634 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_634) (mv := MF 0 T (LS (SW 1193 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t528) rfl (checkSigmaMove_freeze_of rfl rfl t528_ok)

private def sl7 : List SigmaMove := [
  (MF 2 T (LS (SW 1198 2 0 1 0 [8,6,7,2,0,1,5,3,4])) (SN none (SN (some (DF 8)) (PL 2 1) (PL 8 1)) (PL 8 1))),
  (MF 1 T (LS (SW 1199 1 0 2 0 [4,3,5,1,0,2,7,6,8])) (SN none (SN (some (DF 4)) (PL 1 1) (PL 4 1)) (PL 4 1)))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS1Tbl 635 sl7 = true := rfl

private def st_637 : SState := (SS [(SF [0,0] [[T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[T]] [] [T]),(SF [2,2] [[T,T]] [] [T])] 0)
private def h545 : HereWit := (DF 0)
private theorem h545_ok : checkHereWit certSigmaS1Tbl st_637 0 [F] h545 = true := rfl
private def h547 : HereWit := (HS (SW 1201 1 2 0 0 [0,2,3,4,1,6,5,7]))
private theorem h547_ok : checkHereWit certSigmaS1Tbl st_637 0 [F,F] h547 = true := rfl
private def t548 : ShortTree := PF
private theorem t548_ok : checkShortTree certSigmaS1Tbl st_637 0 T [F,F,F] t548 = true := rfl
private def h550 : HereWit := (DF 0)
private theorem h550_ok : checkHereWit certSigmaS1Tbl st_637 0 [F,F,T] h550 = true := rfl
private def h552 : HereWit := (HS (SW 1202 1 2 0 0 [0,2,3,4,1,6,5,7]))
private theorem h552_ok : checkHereWit certSigmaS1Tbl st_637 0 [F,F,T,F] h552 = true := rfl
private def t553 : ShortTree := (SN (some (HS (SW 1203 1 2 0 0 [0,2,3,4,1,6,5,7]))) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF) PF)))
private theorem t553_ok : checkShortTree certSigmaS1Tbl st_637 0 T [F,F,T,F,F] t553 = true := rfl
private def t554 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 1) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) PF))
private theorem t554_ok : checkShortTree certSigmaS1Tbl st_637 0 T [F,F,T,F,T] t554 = true := rfl
private def t551 : ShortTree := SN (some h552) t553 t554
private theorem t551_ok : checkShortTree certSigmaS1Tbl st_637 0 T [F,F,T,F] t551 = true := checkShortTree_node_of h552_ok t553_ok t554_ok
private def t555 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF)
private theorem t555_ok : checkShortTree certSigmaS1Tbl st_637 0 T [F,F,T,T] t555 = true := rfl
private def t549 : ShortTree := SN (some h550) t551 t555
private theorem t549_ok : checkShortTree certSigmaS1Tbl st_637 0 T [F,F,T] t549 = true := checkShortTree_node_of h550_ok t551_ok t555_ok
private def t546 : ShortTree := SN (some h547) t548 t549
private theorem t546_ok : checkShortTree certSigmaS1Tbl st_637 0 T [F,F] t546 = true := checkShortTree_node_of h547_ok t548_ok t549_ok
private def t556 : ShortTree := (PL 0 1)
private theorem t556_ok : checkShortTree certSigmaS1Tbl st_637 0 T [F,T] t556 = true := rfl
private def t544 : ShortTree := SN (some h545) t546 t556
private theorem t544_ok : checkShortTree certSigmaS1Tbl st_637 0 T [F] t544 = true := checkShortTree_node_of h545_ok t546_ok t556_ok
private def t557 : ShortTree := (PL 0 1)
private theorem t557_ok : checkShortTree certSigmaS1Tbl st_637 0 T [T] t557 = true := rfl
private def t543 : ShortTree := SN none t544 t557
private theorem t543_ok : checkShortTree certSigmaS1Tbl st_637 0 T [] t543 = true := checkShortTree_node_of rfl t544_ok t557_ok
private theorem st_637_ok : ∃ st mv, certSigmaS1Tbl.get 637 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_637) (mv := MF 0 T (LS (SW 1200 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t543) rfl (checkSigmaMove_freeze_of rfl rfl t543_ok)

private def st_638 : SState := (SS [(SF [0] [] [T,T] [T,T]),(SF [0,0] [[T,T]] [T] [T]),(SF [0,1,0] [[T],[T]] [T] [T]),(SF [0,2,0] [[T],[T]] [T] [T]),(SF [1] [] [T,T] [T,T]),(SF [1,0,1] [[T],[T]] [T] [T]),(SF [1,1] [[T,T]] [T] [T]),(SF [1,2,1] [[T],[T]] [T] [T]),(SF [2] [] [T,T] [T,T])] 0)
private def h560 : HereWit := (DF 0)
private theorem h560_ok : checkHereWit certSigmaS1Tbl st_638 0 [F] h560 = true := rfl
private def h562 : HereWit := (HS (SW 1205 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h562_ok : checkHereWit certSigmaS1Tbl st_638 0 [F,F] h562 = true := rfl
private def t563 : ShortTree := PF
private theorem t563_ok : checkShortTree certSigmaS1Tbl st_638 0 T [F,F,F] t563 = true := rfl
private def h565 : HereWit := (DF 0)
private theorem h565_ok : checkHereWit certSigmaS1Tbl st_638 0 [F,F,T] h565 = true := rfl
private def h567 : HereWit := (HS (SW 1206 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h567_ok : checkHereWit certSigmaS1Tbl st_638 0 [F,F,T,F] h567 = true := rfl
private def t568 : ShortTree := (SN (some (HS (SW 1207 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SL (DF 0))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF) PF)))
private theorem t568_ok : checkShortTree certSigmaS1Tbl st_638 0 T [F,F,T,F,F] t568 = true := rfl
private def t569 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) PF))
private theorem t569_ok : checkShortTree certSigmaS1Tbl st_638 0 T [F,F,T,F,T] t569 = true := rfl
private def t566 : ShortTree := SN (some h567) t568 t569
private theorem t566_ok : checkShortTree certSigmaS1Tbl st_638 0 T [F,F,T,F] t566 = true := checkShortTree_node_of h567_ok t568_ok t569_ok
private def t570 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 1)) PF (SL (DF 0))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF)
private theorem t570_ok : checkShortTree certSigmaS1Tbl st_638 0 T [F,F,T,T] t570 = true := rfl
private def t564 : ShortTree := SN (some h565) t566 t570
private theorem t564_ok : checkShortTree certSigmaS1Tbl st_638 0 T [F,F,T] t564 = true := checkShortTree_node_of h565_ok t566_ok t570_ok
private def t561 : ShortTree := SN (some h562) t563 t564
private theorem t561_ok : checkShortTree certSigmaS1Tbl st_638 0 T [F,F] t561 = true := checkShortTree_node_of h562_ok t563_ok t564_ok
private def t571 : ShortTree := (PL 0 0)
private theorem t571_ok : checkShortTree certSigmaS1Tbl st_638 0 T [F,T] t571 = true := rfl
private def t559 : ShortTree := SN (some h560) t561 t571
private theorem t559_ok : checkShortTree certSigmaS1Tbl st_638 0 T [F] t559 = true := checkShortTree_node_of h560_ok t561_ok t571_ok
private def t572 : ShortTree := (PL 0 0)
private theorem t572_ok : checkShortTree certSigmaS1Tbl st_638 0 T [T] t572 = true := rfl
private def t558 : ShortTree := SN none t559 t572
private theorem t558_ok : checkShortTree certSigmaS1Tbl st_638 0 T [] t558 = true := checkShortTree_node_of rfl t559_ok t572_ok
private theorem st_638_ok : ∃ st mv, certSigmaS1Tbl.get 638 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_638) (mv := MF 0 T (LS (SW 1204 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t558) rfl (checkSigmaMove_freeze_of rfl rfl t558_ok)

private def st_639 : SState := (SS [(SF [0] [] [F] [F]),(SF [0,0] [[F]] [] []),(SF [0,0] [[T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F] [F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F]] [] []),(SF [1,1] [[T]] [] [])] 0)
private def lst_639 : SState := ⟨st_639.frags, setBit4 st_639.lmask 0⟩
private def d573_tl : List DesubTree := [(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DG 1 0)]),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0)]
private theorem d573_tl_ok : checkDesubChildren certSigmaS1Tbl lst_639 A0 0 F 2 d573_tl = true := rfl
private def d574 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DG 2 0)])
private theorem d574_ok : checkDesubTree certSigmaS1Tbl lst_639 (A0.setP 0 1) d574 = true := rfl
private def d573_l1 : List DesubTree := d574 :: d573_tl
private theorem d573_l1_ok : checkDesubChildren certSigmaS1Tbl lst_639 A0 0 F 1 d573_l1 = true := checkDesubChildren_cons_of d574_ok d573_tl_ok
private def d575 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])
private theorem d575_ok : checkDesubTree certSigmaS1Tbl lst_639 (A0.setP 0 0) d575 = true := rfl
private def d573_l0 : List DesubTree := d575 :: d573_l1
private theorem d573_l0_ok : checkDesubChildren certSigmaS1Tbl lst_639 A0 0 F 0 d573_l0 = true := checkDesubChildren_cons_of d575_ok d573_l1_ok
private def d573 : DesubTree := BP 0 d573_l0
private theorem d573_ok : checkDesubTree certSigmaS1Tbl lst_639 A0 d573 = true := checkDesubTree_branchP_of rfl d573_l0_ok
private def t577 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 2)) (PL 2 1) (SN (some (DF 2)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 2)) (SN (some (DF 1)) (PL 2 1) (PL 0 0)) (PL 0 0))) PF) PF)))
private theorem t577_ok : checkShortTree certSigmaS1Tbl st_639 0 T [F] t577 = true := rfl
private def h579 : HereWit := (DF 2)
private theorem h579_ok : checkHereWit certSigmaS1Tbl st_639 0 [T] h579 = true := rfl
private def h581 : HereWit := (HS (SW 1208 1 0 0 0 [1,0,3,4,2]))
private theorem h581_ok : checkHereWit certSigmaS1Tbl st_639 0 [T,F] h581 = true := rfl
private def h583 : HereWit := (DF 0)
private theorem h583_ok : checkHereWit certSigmaS1Tbl st_639 0 [T,F,F] h583 = true := rfl
private def t584 : ShortTree := PF
private theorem t584_ok : checkShortTree certSigmaS1Tbl st_639 0 T [T,F,F,F] t584 = true := rfl
private def h586 : HereWit := (DF 1)
private theorem h586_ok : checkHereWit certSigmaS1Tbl st_639 0 [T,F,F,T] h586 = true := rfl
private def t587 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PL 2 1) (SN (some (DF 1)) (SL (DF 2)) PF))) PF) PF)))
private theorem t587_ok : checkShortTree certSigmaS1Tbl st_639 0 T [T,F,F,T,F] t587 = true := rfl
private def t588 : ShortTree := (SN (some (DF 1)) (SN (some (DF 2)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF)
private theorem t588_ok : checkShortTree certSigmaS1Tbl st_639 0 T [T,F,F,T,T] t588 = true := rfl
private def t585 : ShortTree := SN (some h586) t587 t588
private theorem t585_ok : checkShortTree certSigmaS1Tbl st_639 0 T [T,F,F,T] t585 = true := checkShortTree_node_of h586_ok t587_ok t588_ok
private def t582 : ShortTree := SN (some h583) t584 t585
private theorem t582_ok : checkShortTree certSigmaS1Tbl st_639 0 T [T,F,F] t582 = true := checkShortTree_node_of h583_ok t584_ok t585_ok
private def t589 : ShortTree := (PL 2 1)
private theorem t589_ok : checkShortTree certSigmaS1Tbl st_639 0 T [T,F,T] t589 = true := rfl
private def t580 : ShortTree := SN (some h581) t582 t589
private theorem t580_ok : checkShortTree certSigmaS1Tbl st_639 0 T [T,F] t580 = true := checkShortTree_node_of h581_ok t582_ok t589_ok
private def t590 : ShortTree := (PL 2 1)
private theorem t590_ok : checkShortTree certSigmaS1Tbl st_639 0 T [T,T] t590 = true := rfl
private def t578 : ShortTree := SN (some h579) t580 t590
private theorem t578_ok : checkShortTree certSigmaS1Tbl st_639 0 T [T] t578 = true := checkShortTree_node_of h579_ok t580_ok t590_ok
private def t576 : ShortTree := SN none t577 t578
private theorem t576_ok : checkShortTree certSigmaS1Tbl st_639 0 T [] t576 = true := checkShortTree_node_of rfl t577_ok t578_ok
private theorem st_639_ok : ∃ st mv, certSigmaS1Tbl.get 639 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_639) (mv := MF 0 T (LD d573) t576) rfl (checkSigmaMove_freeze_of rfl d573_ok t576_ok)

private def st_640 : SState := (SS [(SF [0] [] [F,F] [F,F]),(SF [0,0] [[F,F]] [] []),(SF [0,0] [[T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [F,F] [F,F]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F]] [] []),(SF [1,1] [[T]] [] [])] 0)
private def t591 : ShortTree := (SN none (PR 0 0) (SN (some (DF 2)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 2)) (SN (some (DF 0)) (PR 2 1) (PR 0 0)) PF))) (PR 0 0)) (PR 2 1)))
private theorem t591_ok : checkShortTree certSigmaS1Tbl st_640 0 F [] t591 = true := rfl
private theorem st_640_ok : ∃ st mv, certSigmaS1Tbl.get 640 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_640) (mv := MF 0 F (LD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 2 0),(DL 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 0),(DR 0)])) t591) rfl (checkSigmaMove_freeze_of rfl rfl t591_ok)

private def st_641 : SState := (SS [(SF [0] [] [T] [T]),(SF [0,0] [[F]] [] []),(SF [0,0] [[T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T] [T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F]] [] []),(SF [1,1] [[T]] [] [])] 0)
private def lst_641 : SState := ⟨st_641.frags, setBit4 st_641.lmask 0⟩
private def d592_tl : List DesubTree := [(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d592_tl_ok : checkDesubChildren certSigmaS1Tbl lst_641 A0 0 T 2 d592_tl = true := rfl
private def d593 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d593_ok : checkDesubTree certSigmaS1Tbl lst_641 (A0.setS 0 1) d593 = true := rfl
private def d592_l1 : List DesubTree := d593 :: d592_tl
private theorem d592_l1_ok : checkDesubChildren certSigmaS1Tbl lst_641 A0 0 T 1 d592_l1 = true := checkDesubChildren_cons_of d593_ok d592_tl_ok
private def d594 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d594_ok : checkDesubTree certSigmaS1Tbl lst_641 (A0.setS 0 0) d594 = true := rfl
private def d592_l0 : List DesubTree := d594 :: d592_l1
private theorem d592_l0_ok : checkDesubChildren certSigmaS1Tbl lst_641 A0 0 T 0 d592_l0 = true := checkDesubChildren_cons_of d594_ok d592_l1_ok
private def d592 : DesubTree := BS 0 d592_l0
private theorem d592_ok : checkDesubTree certSigmaS1Tbl lst_641 A0 d592 = true := checkDesubTree_branchS_of rfl d592_l0_ok
private def t596 : ShortTree := (SN (some (DF 1)) (PL 1 1) (SN (some (DF 2)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 2)) (SN (some (DF 1)) (PL 0 0) (PL 1 1)) (PL 1 1))) PF) PF)))
private theorem t596_ok : checkShortTree certSigmaS1Tbl st_641 0 T [F] t596 = true := rfl
private def h598 : HereWit := (DF 0)
private theorem h598_ok : checkHereWit certSigmaS1Tbl st_641 0 [T] h598 = true := rfl
private def h600 : HereWit := (DF 0)
private theorem h600_ok : checkHereWit certSigmaS1Tbl st_641 0 [T,F] h600 = true := rfl
private def h602 : HereWit := (DF 1)
private theorem h602_ok : checkHereWit certSigmaS1Tbl st_641 0 [T,F,F] h602 = true := rfl
private def t603 : ShortTree := PF
private theorem t603_ok : checkShortTree certSigmaS1Tbl st_641 0 T [T,F,F,F] t603 = true := rfl
private def h605 : HereWit := (DF 1)
private theorem h605_ok : checkHereWit certSigmaS1Tbl st_641 0 [T,F,F,T] h605 = true := rfl
private def t606 : ShortTree := (SN (some (DF 1)) (PL 1 1) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 1)) (PL 0 0) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t606_ok : checkShortTree certSigmaS1Tbl st_641 0 T [T,F,F,T,F] t606 = true := rfl
private def t607 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 1)) (SL (DF 1)) (PL 1 1))) PF) PF)) PF) PF)
private theorem t607_ok : checkShortTree certSigmaS1Tbl st_641 0 T [T,F,F,T,T] t607 = true := rfl
private def t604 : ShortTree := SN (some h605) t606 t607
private theorem t604_ok : checkShortTree certSigmaS1Tbl st_641 0 T [T,F,F,T] t604 = true := checkShortTree_node_of h605_ok t606_ok t607_ok
private def t601 : ShortTree := SN (some h602) t603 t604
private theorem t601_ok : checkShortTree certSigmaS1Tbl st_641 0 T [T,F,F] t601 = true := checkShortTree_node_of h602_ok t603_ok t604_ok
private def t608 : ShortTree := (PL 0 0)
private theorem t608_ok : checkShortTree certSigmaS1Tbl st_641 0 T [T,F,T] t608 = true := rfl
private def t599 : ShortTree := SN (some h600) t601 t608
private theorem t599_ok : checkShortTree certSigmaS1Tbl st_641 0 T [T,F] t599 = true := checkShortTree_node_of h600_ok t601_ok t608_ok
private def t609 : ShortTree := (PL 0 0)
private theorem t609_ok : checkShortTree certSigmaS1Tbl st_641 0 T [T,T] t609 = true := rfl
private def t597 : ShortTree := SN (some h598) t599 t609
private theorem t597_ok : checkShortTree certSigmaS1Tbl st_641 0 T [T] t597 = true := checkShortTree_node_of h598_ok t599_ok t609_ok
private def t595 : ShortTree := SN none t596 t597
private theorem t595_ok : checkShortTree certSigmaS1Tbl st_641 0 T [] t595 = true := checkShortTree_node_of rfl t596_ok t597_ok
private theorem st_641_ok : ∃ st mv, certSigmaS1Tbl.get 641 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_641) (mv := MF 0 T (LD d592) t595) rfl (checkSigmaMove_freeze_of rfl d592_ok t595_ok)

private def st_642 : SState := (SS [(SF [0] [] [T] [T]),(SF [0,0] [[F,F]] [] []),(SF [0,0] [[T]] [] []),(SF [0,1,0] [[],[]] [] []),(SF [1] [] [T] [T]),(SF [1,0,1] [[],[]] [] []),(SF [1,1] [[F,F]] [] []),(SF [1,1] [[T]] [] [])] 0)
private def lst_642 : SState := ⟨st_642.frags, setBit4 st_642.lmask 0⟩
private def d610_tl : List DesubTree := [(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d610_tl_ok : checkDesubChildren certSigmaS1Tbl lst_642 A0 0 T 2 d610_tl = true := rfl
private def d611 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d611_ok : checkDesubTree certSigmaS1Tbl lst_642 (A0.setS 0 1) d611 = true := rfl
private def d610_l1 : List DesubTree := d611 :: d610_tl
private theorem d610_l1_ok : checkDesubChildren certSigmaS1Tbl lst_642 A0 0 T 1 d610_l1 = true := checkDesubChildren_cons_of d611_ok d610_tl_ok
private def d612 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)])
private theorem d612_ok : checkDesubTree certSigmaS1Tbl lst_642 (A0.setS 0 0) d612 = true := rfl
private def d610_l0 : List DesubTree := d612 :: d610_l1
private theorem d610_l0_ok : checkDesubChildren certSigmaS1Tbl lst_642 A0 0 T 0 d610_l0 = true := checkDesubChildren_cons_of d612_ok d610_l1_ok
private def d610 : DesubTree := BS 0 d610_l0
private theorem d610_ok : checkDesubTree certSigmaS1Tbl lst_642 A0 d610 = true := checkDesubTree_branchS_of rfl d610_l0_ok
private def t613 : ShortTree := (SN none (PR 1 1) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 1)) PF (SN (some (DF 1)) (PR 1 1) (SN (some (DF 0)) (SN (some (DF 1)) (PR 0 0) (PR 1 1)) PF))) (PR 1 1)) (PR 0 0)))
private theorem t613_ok : checkShortTree certSigmaS1Tbl st_642 0 F [] t613 = true := rfl
private theorem st_642_ok : ∃ st mv, certSigmaS1Tbl.get 642 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_642) (mv := MF 0 F (LD d610) t613) rfl (checkSigmaMove_freeze_of rfl d610_ok t613_ok)

private def st_643 : SState := (SS [(SF [0] [] [F,F] [F]),(SF [0,0] [[F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F] [F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F] [F])] 0)
private def t615 : ShortTree := (PR 1 1)
private theorem t615_ok : checkShortTree certSigmaS1Tbl st_643 0 F [F] t615 = true := rfl
private def h617 : HereWit := (HS (SW 1210 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h617_ok : checkHereWit certSigmaS1Tbl st_643 0 [T] h617 = true := rfl
private def h619 : HereWit := (DF 0)
private theorem h619_ok : checkHereWit certSigmaS1Tbl st_643 0 [F,T] h619 = true := rfl
private def t620 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 1 1) (SN (some (HS (SW 1211 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 1)))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1212 1 2 0 0 [2,0,4,3,5,6,1]))) (SL (DF 0)) PF)) PF))) (PR 1 1)) PF)))
private theorem t620_ok : checkShortTree certSigmaS1Tbl st_643 0 F [F,F,T] t620 = true := rfl
private def t621 : ShortTree := (PR 0 0)
private theorem t621_ok : checkShortTree certSigmaS1Tbl st_643 0 F [T,F,T] t621 = true := rfl
private def t618 : ShortTree := SN (some h619) t620 t621
private theorem t618_ok : checkShortTree certSigmaS1Tbl st_643 0 F [F,T] t618 = true := checkShortTree_node_of h619_ok t620_ok t621_ok
private def h623 : HereWit := (HS (SW 1213 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h623_ok : checkHereWit certSigmaS1Tbl st_643 0 [T,T] h623 = true := rfl
private def h625 : HereWit := (DF 0)
private theorem h625_ok : checkHereWit certSigmaS1Tbl st_643 0 [F,T,T] h625 = true := rfl
private def h627 : HereWit := (DF 0)
private theorem h627_ok : checkHereWit certSigmaS1Tbl st_643 0 [F,F,T,T] h627 = true := rfl
private def t628 : ShortTree := PF
private theorem t628_ok : checkShortTree certSigmaS1Tbl st_643 0 F [F,F,F,T,T] t628 = true := rfl
private def t629 : ShortTree := (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SL (DF 0)) (SL (DF 0)))) PF) PF)) PF))
private theorem t629_ok : checkShortTree certSigmaS1Tbl st_643 0 F [T,F,F,T,T] t629 = true := rfl
private def t626 : ShortTree := SN (some h627) t628 t629
private theorem t626_ok : checkShortTree certSigmaS1Tbl st_643 0 F [F,F,T,T] t626 = true := checkShortTree_node_of h627_ok t628_ok t629_ok
private def t630 : ShortTree := (SN (some (HS (SW 1214 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 1)) (SL (DF 0)) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF))) PF) PF)
private theorem t630_ok : checkShortTree certSigmaS1Tbl st_643 0 F [T,F,T,T] t630 = true := rfl
private def t624 : ShortTree := SN (some h625) t626 t630
private theorem t624_ok : checkShortTree certSigmaS1Tbl st_643 0 F [F,T,T] t624 = true := checkShortTree_node_of h625_ok t626_ok t630_ok
private def t631 : ShortTree := PF
private theorem t631_ok : checkShortTree certSigmaS1Tbl st_643 0 F [T,T,T] t631 = true := rfl
private def t622 : ShortTree := SN (some h623) t624 t631
private theorem t622_ok : checkShortTree certSigmaS1Tbl st_643 0 F [T,T] t622 = true := checkShortTree_node_of h623_ok t624_ok t631_ok
private def t616 : ShortTree := SN (some h617) t618 t622
private theorem t616_ok : checkShortTree certSigmaS1Tbl st_643 0 F [T] t616 = true := checkShortTree_node_of h617_ok t618_ok t622_ok
private def t614 : ShortTree := SN none t615 t616
private theorem t614_ok : checkShortTree certSigmaS1Tbl st_643 0 F [] t614 = true := checkShortTree_node_of rfl t615_ok t616_ok
private theorem st_643_ok : ∃ st mv, certSigmaS1Tbl.get 643 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_643) (mv := MF 0 F (LS (SW 1209 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t614) rfl (checkSigmaMove_freeze_of rfl rfl t614_ok)

private def sl8 : List SigmaMove := [
  (MF 0 F (LS (SW 1215 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PR 1 1) (SN (some (HS (SW 1216 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 1 1) (SN (some (HS (SW 1217 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (PR 3 1) (PR 1 1)) PF))) (PR 0 0)) (PR 3 1))))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS1Tbl 644 sl8 = true := rfl

private def sl9 : List SigmaMove := [
  (MF 0 F (LS (SW 1218 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PR 1 1) (SN (some (HS (SW 1219 1 2 0 0 [2,0,3,1,5,6,4]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 1 1) (SN (some (HS (SW 1220 1 2 0 0 [2,0,3,1,5,6,4]))) (SN (some (DF 0)) (PR 3 1) (PR 1 1)) PF))) (PR 0 0)) (PR 3 1))))
]
private theorem sl9_ok : checkSigmaMoveSlice certSigmaS1Tbl 645 sl9 = true := rfl

private def sl10 : List SigmaMove := [
  (MF 0 F (LS (SW 1221 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PR 1 1) (SN (some (HS (SW 1222 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 1 1) (SN (some (HS (SW 1223 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (PR 2 1) (PR 1 1)) PF))) (PR 0 0)) (PR 2 1))))
]
private theorem sl10_ok : checkSigmaMoveSlice certSigmaS1Tbl 646 sl10 = true := rfl

private def st_647 : SState := (SS [(SF [0] [] [F,F] [F]),(SF [1] [] [F,T] [F]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [F,T] [F]),(SF [2,0,2] [[F],[T]] [T] []),(SF [2,1,2] [[T],[T]] [T] []),(SF [2,2] [[F,T]] [T] [])] 0)
private def t633 : ShortTree := (SN (some (HS (SW 1225 0 2 0 0 [0,1,3,2,4,6,5]))) (PR 1 0) (SN (some (DF 4)) (SN (some (DF 1)) (SN (some (DF 1)) PF (SN (some (HS (SW 1226 0 2 0 0 [0,1,3,2,4,6,5]))) (PR 1 0) (SN (some (DF 1)) (SN (some (DF 1)) (PR 4 1) (PR 1 0)) PF))) PF) (PR 4 1)))
private theorem t633_ok : checkShortTree certSigmaS1Tbl st_647 1 F [F] t633 = true := rfl
private def h635 : HereWit := (DF 3)
private theorem h635_ok : checkHereWit certSigmaS1Tbl st_647 1 [T] h635 = true := rfl
private def h637 : HereWit := (DF 1)
private theorem h637_ok : checkHereWit certSigmaS1Tbl st_647 1 [F,T] h637 = true := rfl
private def h639 : HereWit := (DF 3)
private theorem h639_ok : checkHereWit certSigmaS1Tbl st_647 1 [F,F,T] h639 = true := rfl
private def t640 : ShortTree := PF
private theorem t640_ok : checkShortTree certSigmaS1Tbl st_647 1 F [F,F,F,T] t640 = true := rfl
private def h642 : HereWit := (HS (SW 1227 0 2 0 0 [0,1,3,2,4,6,5]))
private theorem h642_ok : checkHereWit certSigmaS1Tbl st_647 1 [T,F,F,T] h642 = true := rfl
private def t643 : ShortTree := (SN (some (DF 1)) (SN (some (DF 1)) PF (SN (some (DF 3)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 3)) PF (SN (some (HS (SW 1228 0 2 0 0 [0,1,3,2,4,6,5]))) (PR 4 1) (SL (DF 1)))) PF) PF))) PF)
private theorem t643_ok : checkShortTree certSigmaS1Tbl st_647 1 F [F,T,F,F,T] t643 = true := rfl
private def t644 : ShortTree := (SN (some (DF 1)) (SN (some (DF 3)) (PR 3 1) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 3)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SL (DF 1)) PF) (PR 1 0))) PF) PF)) PF)
private theorem t644_ok : checkShortTree certSigmaS1Tbl st_647 1 F [T,T,F,F,T] t644 = true := rfl
private def t641 : ShortTree := SN (some h642) t643 t644
private theorem t641_ok : checkShortTree certSigmaS1Tbl st_647 1 F [T,F,F,T] t641 = true := checkShortTree_node_of h642_ok t643_ok t644_ok
private def t638 : ShortTree := SN (some h639) t640 t641
private theorem t638_ok : checkShortTree certSigmaS1Tbl st_647 1 F [F,F,T] t638 = true := checkShortTree_node_of h639_ok t640_ok t641_ok
private def t645 : ShortTree := (PR 1 0)
private theorem t645_ok : checkShortTree certSigmaS1Tbl st_647 1 F [T,F,T] t645 = true := rfl
private def t636 : ShortTree := SN (some h637) t638 t645
private theorem t636_ok : checkShortTree certSigmaS1Tbl st_647 1 F [F,T] t636 = true := checkShortTree_node_of h637_ok t638_ok t645_ok
private def t646 : ShortTree := (PR 3 1)
private theorem t646_ok : checkShortTree certSigmaS1Tbl st_647 1 F [T,T] t646 = true := rfl
private def t634 : ShortTree := SN (some h635) t636 t646
private theorem t634_ok : checkShortTree certSigmaS1Tbl st_647 1 F [T] t634 = true := checkShortTree_node_of h635_ok t636_ok t646_ok
private def t632 : ShortTree := SN none t633 t634
private theorem t632_ok : checkShortTree certSigmaS1Tbl st_647 1 F [] t632 = true := checkShortTree_node_of rfl t633_ok t634_ok
private theorem st_647_ok : ∃ st mv, certSigmaS1Tbl.get 647 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_647) (mv := MF 1 F (LS (SW 1224 1 0 2 0 [1,3,2,4,0,5,7,6,8])) t632) rfl (checkSigmaMove_freeze_of rfl rfl t632_ok)

private def st_648 : SState := (SS [(SF [0] [] [F,T] [F]),(SF [0,0] [[F,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [F,T] [F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [F,T] [F])] 0)
private def t648 : ShortTree := (SN (some (HS (SW 1230 1 2 0 0 [2,0,4,3,5,6,1]))) (PR 0 0) (SN (some (DF 2)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1231 1 2 0 0 [2,0,4,3,5,6,1]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 2 1) (PR 0 0)) PF))) PF) (PR 2 1)))
private theorem t648_ok : checkShortTree certSigmaS1Tbl st_648 0 F [F] t648 = true := rfl
private def h650 : HereWit := (DF 1)
private theorem h650_ok : checkHereWit certSigmaS1Tbl st_648 0 [T] h650 = true := rfl
private def h652 : HereWit := (DF 0)
private theorem h652_ok : checkHereWit certSigmaS1Tbl st_648 0 [F,T] h652 = true := rfl
private def h654 : HereWit := (DF 1)
private theorem h654_ok : checkHereWit certSigmaS1Tbl st_648 0 [F,F,T] h654 = true := rfl
private def t655 : ShortTree := PF
private theorem t655_ok : checkShortTree certSigmaS1Tbl st_648 0 F [F,F,F,T] t655 = true := rfl
private def h657 : HereWit := (HS (SW 1232 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h657_ok : checkHereWit certSigmaS1Tbl st_648 0 [T,F,F,T] h657 = true := rfl
private def t658 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (HS (SW 1233 1 2 0 0 [2,0,4,3,5,6,1]))) (PR 2 1) (SL (DF 0)))) PF) PF))) PF)
private theorem t658_ok : checkShortTree certSigmaS1Tbl st_648 0 F [F,T,F,F,T] t658 = true := rfl
private def t659 : ShortTree := (SN (some (DF 0)) (SN (some (DF 1)) (PR 1 1) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (PR 0 0))) PF) PF)) PF)
private theorem t659_ok : checkShortTree certSigmaS1Tbl st_648 0 F [T,T,F,F,T] t659 = true := rfl
private def t656 : ShortTree := SN (some h657) t658 t659
private theorem t656_ok : checkShortTree certSigmaS1Tbl st_648 0 F [T,F,F,T] t656 = true := checkShortTree_node_of h657_ok t658_ok t659_ok
private def t653 : ShortTree := SN (some h654) t655 t656
private theorem t653_ok : checkShortTree certSigmaS1Tbl st_648 0 F [F,F,T] t653 = true := checkShortTree_node_of h654_ok t655_ok t656_ok
private def t660 : ShortTree := (PR 0 0)
private theorem t660_ok : checkShortTree certSigmaS1Tbl st_648 0 F [T,F,T] t660 = true := rfl
private def t651 : ShortTree := SN (some h652) t653 t660
private theorem t651_ok : checkShortTree certSigmaS1Tbl st_648 0 F [F,T] t651 = true := checkShortTree_node_of h652_ok t653_ok t660_ok
private def t661 : ShortTree := (PR 1 1)
private theorem t661_ok : checkShortTree certSigmaS1Tbl st_648 0 F [T,T] t661 = true := rfl
private def t649 : ShortTree := SN (some h650) t651 t661
private theorem t649_ok : checkShortTree certSigmaS1Tbl st_648 0 F [T] t649 = true := checkShortTree_node_of h650_ok t651_ok t661_ok
private def t647 : ShortTree := SN none t648 t649
private theorem t647_ok : checkShortTree certSigmaS1Tbl st_648 0 F [] t647 = true := checkShortTree_node_of rfl t648_ok t649_ok
private theorem st_648_ok : ∃ st mv, certSigmaS1Tbl.get 648 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_648) (mv := MF 0 F (LS (SW 1229 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t647) rfl (checkSigmaMove_freeze_of rfl rfl t647_ok)

private def st_649 : SState := (SS [(SF [0] [] [F,F] [F]),(SF [0,0] [[F,F]] [F] []),(SF [0,0] [[T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F] [F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F]] [F] []),(SF [1,1] [[T,F]] [F] [])] 0)
private def t662 : ShortTree := (SN none (PL 0 0) (SN (some (DF 2)) (PL 2 1) (SN (some (DF 2)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 2)) (SN (some (DF 1)) (PL 2 1) (PL 0 0)) (PL 0 0))) PF) PF)))
private theorem t662_ok : checkShortTree certSigmaS1Tbl st_649 0 T [] t662 = true := rfl
private theorem st_649_ok : ∃ st mv, certSigmaS1Tbl.get 649 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_649) (mv := MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)])])) t662) rfl (checkSigmaMove_freeze_of rfl rfl t662_ok)

private def st_650 : SState := (SS [(SF [0] [] [F,F] [F]),(SF [0,0] [[F,F]] [F] []),(SF [0,0] [[T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [F,T] [F]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T]] [T] []),(SF [1,1] [[T,T]] [T] [])] 0)
private def t663 : ShortTree := (SN none (PL 0 0) (SN (some (DF 2)) (PL 2 1) (SN (some (DF 2)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 2)) (SN (some (DF 1)) (PL 2 1) (PL 0 0)) (PL 0 0))) PF) PF)))
private theorem t663_ok : checkShortTree certSigmaS1Tbl st_650 0 T [] t663 = true := rfl
private theorem st_650_ok : ∃ st mv, certSigmaS1Tbl.get 650 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_650) (mv := MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 2 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 2 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)])])) t663) rfl (checkSigmaMove_freeze_of rfl rfl t663_ok)

private def st_651 : SState := (SS [(SF [0] [] [F,T] [F]),(SF [0,0] [[F,T]] [T] []),(SF [0,0] [[T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [F,T] [F]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T]] [T] []),(SF [1,1] [[T,T]] [T] [])] 0)
private def lst_651 : SState := ⟨st_651.frags, setBit4 st_651.lmask 0⟩
private def d664_tl : List DesubTree := [(DL 0),(DL 0),(DL 0),(BP 0 [(DG 1 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(BP 0 [(DG 1 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0)]),(DL 0),(DL 0),(DL 0)]
private theorem d664_tl_ok : checkDesubChildren certSigmaS1Tbl lst_651 A0 0 T 1 d664_tl = true := rfl
private def d665 : DesubTree := (BP 0 [(DG 1 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0),(DG 2 0),(DR 0)])
private theorem d665_ok : checkDesubTree certSigmaS1Tbl lst_651 (A0.setS 0 0) d665 = true := rfl
private def d664_l0 : List DesubTree := d665 :: d664_tl
private theorem d664_l0_ok : checkDesubChildren certSigmaS1Tbl lst_651 A0 0 T 0 d664_l0 = true := checkDesubChildren_cons_of d665_ok d664_tl_ok
private def d664 : DesubTree := BS 0 d664_l0
private theorem d664_ok : checkDesubTree certSigmaS1Tbl lst_651 A0 d664 = true := checkDesubTree_branchS_of rfl d664_l0_ok
private def t666 : ShortTree := (SN none (SN (some (HS (SW 1234 1 0 0 0 [1,0,3,2,4]))) (PR 0 0) (SN (some (DF 2)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 2)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 2 1) (PR 0 0)) PF))) PF) (PR 2 1))) (PR 2 1))
private theorem t666_ok : checkShortTree certSigmaS1Tbl st_651 0 F [] t666 = true := rfl
private theorem st_651_ok : ∃ st mv, certSigmaS1Tbl.get 651 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_651) (mv := MF 0 F (LD d664) t666) rfl (checkSigmaMove_freeze_of rfl d664_ok t666_ok)

private def sl11 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (SN (some (DF 3)) (PL 1 0) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 3)) (SN (some (DF 2)) (PL 1 0) (PL 0 0)) (PL 0 0))) PF) PF))))
]
private theorem sl11_ok : checkSigmaMoveSlice certSigmaS1Tbl 652 sl11 = true := rfl

private def sl12 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (SN (some (DF 3)) (PL 1 0) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 3)) (SN (some (DF 2)) (PL 1 0) (PL 0 0)) (PL 0 0))) PF) PF))))
]
private theorem sl12_ok : checkSigmaMoveSlice certSigmaS1Tbl 653 sl12 = true := rfl

private def st_654 : SState := (SS [(SF [0] [] [F,F] [F]),(SF [0] [] [T,F] [T]),(SF [1] [] [F,T] [F]),(SF [1] [] [T,T] [T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T]] [T] []),(SF [1,1] [[T,T]] [T] [])] 0)
private def t667 : ShortTree := (SN none (SN (some (DF 3)) (PR 2 0) (SN (some (DF 3)) (SN (some (DF 2)) (SN (some (DF 2)) PF (SN (some (DF 3)) (PR 2 0) (SN (some (DF 2)) (SN (some (DF 2)) (PR 3 0) (PR 2 0)) PF))) PF) (PR 3 0))) (PR 6 1))
private theorem t667_ok : checkShortTree certSigmaS1Tbl st_654 1 F [] t667 = true := rfl
private theorem st_654_ok : ∃ st mv, certSigmaS1Tbl.get 654 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_654) (mv := MF 1 F (LD (BS 1 [(BP 1 [(DR 3),(DR 3),(DR 2),(DG 5 0),(DR 2),(DR 2),(DR 3),(DR 3),(DR 2)]),(DL 2),(DL 2),(DL 2),(DL 3),(DL 2),(DL 3),(DL 3),(DL 2),(DL 2),(DL 2)])) t667) rfl (checkSigmaMove_freeze_of rfl rfl t667_ok)

private def st_655 : SState := (SS [(SF [0] [] [F,T] [F]),(SF [0] [] [T,T] [T]),(SF [0,0] [[F,T]] [T] []),(SF [0,0] [[T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [F,T] [F]),(SF [1] [] [T,T] [T])] 0)
private def t668 : ShortTree := (SN none (SN (some (DF 1)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) PF) (PR 1 0))) (PR 3 1))
private theorem t668_ok : checkShortTree certSigmaS1Tbl st_655 0 F [] t668 = true := rfl
private theorem st_655_ok : ∃ st mv, certSigmaS1Tbl.get 655 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_655) (mv := MF 0 F (LD (BS 0 [(BP 0 [(DR 1),(DR 1),(DR 0),(DG 2 0),(DR 0),(DR 0),(DR 1),(DR 1),(DR 0)]),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) t668) rfl (checkSigmaMove_freeze_of rfl rfl t668_ok)

private def sl13 : List SigmaMove := [
  (MF 0 F (LS (SW 1235 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PR 0 0) (SN (some (DF 2)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1236 1 2 0 0 [2,0,4,3,5,6,1]))) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 2 1) (PR 0 0)) PF))) (PR 0 0)) (PR 2 1))))
]
private theorem sl13_ok : checkSigmaMoveSlice certSigmaS1Tbl 656 sl13 = true := rfl

private def sl14 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(BS 0 [(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 2 0),(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 2 1))),
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 3 1)))
]
private theorem sl14_ok : checkSigmaMoveSlice certSigmaS1Tbl 657 sl14 = true := rfl

private def st_659 : SState := (SS [(SF [0] [] [T,F] [T]),(SF [0,0] [[T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [T,F] [T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [T,F] [T])] 0)
private def t670 : ShortTree := (SN (some (DF 2)) (PR 2 1) (PR 1 1))
private theorem t670_ok : checkShortTree certSigmaS1Tbl st_659 0 F [F] t670 = true := rfl
private def h672 : HereWit := (DF 1)
private theorem h672_ok : checkHereWit certSigmaS1Tbl st_659 0 [T] h672 = true := rfl
private def h674 : HereWit := (HS (SW 1238 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h674_ok : checkHereWit certSigmaS1Tbl st_659 0 [F,T] h674 = true := rfl
private def h676 : HereWit := (DF 0)
private theorem h676_ok : checkHereWit certSigmaS1Tbl st_659 0 [F,F,T] h676 = true := rfl
private def t677 : ShortTree := PF
private theorem t677_ok : checkShortTree certSigmaS1Tbl st_659 0 F [F,F,F,T] t677 = true := rfl
private def h679 : HereWit := (DF 0)
private theorem h679_ok : checkHereWit certSigmaS1Tbl st_659 0 [T,F,F,T] h679 = true := rfl
private def t680 : ShortTree := (SN (some (HS (SW 1239 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 1)))) PF) PF))) PF)
private theorem t680_ok : checkShortTree certSigmaS1Tbl st_659 0 F [F,T,F,F,T] t680 = true := rfl
private def t681 : ShortTree := (SN (some (DF 1)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SL (DF 0)) PF) (PR 2 1))) PF) PF)) PF)
private theorem t681_ok : checkShortTree certSigmaS1Tbl st_659 0 F [T,T,F,F,T] t681 = true := rfl
private def t678 : ShortTree := SN (some h679) t680 t681
private theorem t678_ok : checkShortTree certSigmaS1Tbl st_659 0 F [T,F,F,T] t678 = true := checkShortTree_node_of h679_ok t680_ok t681_ok
private def t675 : ShortTree := SN (some h676) t677 t678
private theorem t675_ok : checkShortTree certSigmaS1Tbl st_659 0 F [F,F,T] t675 = true := checkShortTree_node_of h676_ok t677_ok t678_ok
private def t682 : ShortTree := (PR 2 1)
private theorem t682_ok : checkShortTree certSigmaS1Tbl st_659 0 F [T,F,T] t682 = true := rfl
private def t673 : ShortTree := SN (some h674) t675 t682
private theorem t673_ok : checkShortTree certSigmaS1Tbl st_659 0 F [F,T] t673 = true := checkShortTree_node_of h674_ok t675_ok t682_ok
private def t683 : ShortTree := (PR 0 0)
private theorem t683_ok : checkShortTree certSigmaS1Tbl st_659 0 F [T,T] t683 = true := rfl
private def t671 : ShortTree := SN (some h672) t673 t683
private theorem t671_ok : checkShortTree certSigmaS1Tbl st_659 0 F [T] t671 = true := checkShortTree_node_of h672_ok t673_ok t683_ok
private def t669 : ShortTree := SN none t670 t671
private theorem t669_ok : checkShortTree certSigmaS1Tbl st_659 0 F [] t669 = true := checkShortTree_node_of rfl t670_ok t671_ok
private theorem st_659_ok : ∃ st mv, certSigmaS1Tbl.get 659 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_659) (mv := MF 0 F (LS (SW 1237 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t669) rfl (checkSigmaMove_freeze_of rfl rfl t669_ok)

private def st_660 : SState := (SS [(SF [0] [] [T,F] [T]),(SF [0,0] [[T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[T],[F]] [F] []),(SF [1] [] [T,F] [T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[T,F]] [F] []),(SF [1,2,1] [[T],[F]] [F] []),(SF [2] [] [T,T] [T])] 0)
private def t685 : ShortTree := (SN (some (DF 2)) (PR 2 1) (PR 1 1))
private theorem t685_ok : checkShortTree certSigmaS1Tbl st_660 0 F [F] t685 = true := rfl
private def h687 : HereWit := (DF 1)
private theorem h687_ok : checkHereWit certSigmaS1Tbl st_660 0 [T] h687 = true := rfl
private def h689 : HereWit := (HS (SW 1241 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h689_ok : checkHereWit certSigmaS1Tbl st_660 0 [F,T] h689 = true := rfl
private def h691 : HereWit := (DF 0)
private theorem h691_ok : checkHereWit certSigmaS1Tbl st_660 0 [F,F,T] h691 = true := rfl
private def t692 : ShortTree := PF
private theorem t692_ok : checkShortTree certSigmaS1Tbl st_660 0 F [F,F,F,T] t692 = true := rfl
private def h694 : HereWit := (DF 0)
private theorem h694_ok : checkHereWit certSigmaS1Tbl st_660 0 [T,F,F,T] h694 = true := rfl
private def t695 : ShortTree := (SN (some (HS (SW 1242 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 1)))) PF) PF))) PF)
private theorem t695_ok : checkShortTree certSigmaS1Tbl st_660 0 F [F,T,F,F,T] t695 = true := rfl
private def t696 : ShortTree := (SN (some (DF 1)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SL (DF 0)) PF) (PR 2 1))) PF) PF)) PF)
private theorem t696_ok : checkShortTree certSigmaS1Tbl st_660 0 F [T,T,F,F,T] t696 = true := rfl
private def t693 : ShortTree := SN (some h694) t695 t696
private theorem t693_ok : checkShortTree certSigmaS1Tbl st_660 0 F [T,F,F,T] t693 = true := checkShortTree_node_of h694_ok t695_ok t696_ok
private def t690 : ShortTree := SN (some h691) t692 t693
private theorem t690_ok : checkShortTree certSigmaS1Tbl st_660 0 F [F,F,T] t690 = true := checkShortTree_node_of h691_ok t692_ok t693_ok
private def t697 : ShortTree := (PR 2 1)
private theorem t697_ok : checkShortTree certSigmaS1Tbl st_660 0 F [T,F,T] t697 = true := rfl
private def t688 : ShortTree := SN (some h689) t690 t697
private theorem t688_ok : checkShortTree certSigmaS1Tbl st_660 0 F [F,T] t688 = true := checkShortTree_node_of h689_ok t690_ok t697_ok
private def t698 : ShortTree := (PR 0 0)
private theorem t698_ok : checkShortTree certSigmaS1Tbl st_660 0 F [T,T] t698 = true := rfl
private def t686 : ShortTree := SN (some h687) t688 t698
private theorem t686_ok : checkShortTree certSigmaS1Tbl st_660 0 F [T] t686 = true := checkShortTree_node_of h687_ok t688_ok t698_ok
private def t684 : ShortTree := SN none t685 t686
private theorem t684_ok : checkShortTree certSigmaS1Tbl st_660 0 F [] t684 = true := checkShortTree_node_of rfl t685_ok t686_ok
private theorem st_660_ok : ∃ st mv, certSigmaS1Tbl.get 660 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_660) (mv := MF 0 F (LS (SW 1240 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t684) rfl (checkSigmaMove_freeze_of rfl rfl t684_ok)

private def sl15 : List SigmaMove := [
  (MF 2 F (LS (SW 1243 2 0 1 0 [5,8,6,7,0,3,1,2,4])) (SN none (SN (some (DF 5)) (PR 3 2) (SN (some (DF 5)) (SN (some (DF 3)) (SN (some (HS (SW 1244 0 1 0 0 [0,5,1,3,2,4,6]))) PF (SN (some (DF 5)) (PR 3 2) (SN (some (DF 3)) (SN (some (DF 3)) (PR 5 0) (PR 3 2)) PF))) PF) (PR 5 0))) (PR 8 1)))
]
private theorem sl15_ok : checkSigmaMoveSlice certSigmaS1Tbl 661 sl15 = true := rfl

private def sl16 : List SigmaMove := [
  (MF 1 F (LS (SW 1245 1 0 2 0 [4,6,5,7,0,2,1,3,8])) (SN none (SN (some (DF 4)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 2)) (SN (some (HS (SW 1246 0 2 0 0 [0,4,1,2,3,5,6]))) PF (SN (some (DF 4)) (PR 2 2) (SN (some (DF 2)) (SN (some (DF 2)) (PR 4 0) (PR 2 2)) PF))) PF) (PR 4 0))) (PR 6 1)))
]
private theorem sl16_ok : checkSigmaMoveSlice certSigmaS1Tbl 662 sl16 = true := rfl

private def sl17 : List SigmaMove := [
  (MF 1 F (LS (SW 1247 1 0 2 0 [1,3,2,4,0,5,7,6,8])) (SN none (SN (some (DF 1)) (PR 2 1) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1248 0 2 0 0 [0,1,2,3,4,5,6]))) PF (SN (some (DF 1)) (PR 2 1) (SN (some (DF 1)) (SN (some (DF 1)) (PR 1 0) (PR 2 1)) PF))) PF) (PR 1 0))) (PR 3 1)))
]
private theorem sl17_ok : checkSigmaMoveSlice certSigmaS1Tbl 663 sl17 = true := rfl

private def st_664 : SState := (SS [(SF [0] [] [T,T] [T]),(SF [0,0] [[T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [0,2,0] [[T],[T]] [T] []),(SF [1] [] [T,T] [T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[T,T]] [T] []),(SF [1,2,1] [[T],[T]] [T] []),(SF [2] [] [T,T] [T])] 0)
private def h701 : HereWit := (DF 0)
private theorem h701_ok : checkHereWit certSigmaS1Tbl st_664 0 [F] h701 = true := rfl
private def h703 : HereWit := (HS (SW 1250 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h703_ok : checkHereWit certSigmaS1Tbl st_664 0 [F,F] h703 = true := rfl
private def t704 : ShortTree := PF
private theorem t704_ok : checkShortTree certSigmaS1Tbl st_664 0 T [F,F,F] t704 = true := rfl
private def h706 : HereWit := (DF 1)
private theorem h706_ok : checkHereWit certSigmaS1Tbl st_664 0 [F,F,T] h706 = true := rfl
private def h708 : HereWit := (HS (SW 1251 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h708_ok : checkHereWit certSigmaS1Tbl st_664 0 [F,F,T,F] h708 = true := rfl
private def t709 : ShortTree := (SN (some (HS (SW 1252 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 1)) (SN (some (DF 1)) PF (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SL (DF 1))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 1)) PF) PF)) PF) PF)))
private theorem t709_ok : checkShortTree certSigmaS1Tbl st_664 0 T [F,F,T,F,F] t709 = true := rfl
private def t710 : ShortTree := (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 1)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 1)) PF) PF))) PF) PF))
private theorem t710_ok : checkShortTree certSigmaS1Tbl st_664 0 T [F,F,T,F,T] t710 = true := rfl
private def t707 : ShortTree := SN (some h708) t709 t710
private theorem t707_ok : checkShortTree certSigmaS1Tbl st_664 0 T [F,F,T,F] t707 = true := checkShortTree_node_of h708_ok t709_ok t710_ok
private def t711 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 1)) (SN (some (DF 1)) PF (SL (DF 1))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF)
private theorem t711_ok : checkShortTree certSigmaS1Tbl st_664 0 T [F,F,T,T] t711 = true := rfl
private def t705 : ShortTree := SN (some h706) t707 t711
private theorem t705_ok : checkShortTree certSigmaS1Tbl st_664 0 T [F,F,T] t705 = true := checkShortTree_node_of h706_ok t707_ok t711_ok
private def t702 : ShortTree := SN (some h703) t704 t705
private theorem t702_ok : checkShortTree certSigmaS1Tbl st_664 0 T [F,F] t702 = true := checkShortTree_node_of h703_ok t704_ok t705_ok
private def t712 : ShortTree := (PL 0 0)
private theorem t712_ok : checkShortTree certSigmaS1Tbl st_664 0 T [F,T] t712 = true := rfl
private def t700 : ShortTree := SN (some h701) t702 t712
private theorem t700_ok : checkShortTree certSigmaS1Tbl st_664 0 T [F] t700 = true := checkShortTree_node_of h701_ok t702_ok t712_ok
private def t713 : ShortTree := (PL 0 0)
private theorem t713_ok : checkShortTree certSigmaS1Tbl st_664 0 T [T] t713 = true := rfl
private def t699 : ShortTree := SN none t700 t713
private theorem t699_ok : checkShortTree certSigmaS1Tbl st_664 0 T [] t699 = true := checkShortTree_node_of rfl t700_ok t713_ok
private theorem st_664_ok : ∃ st mv, certSigmaS1Tbl.get 664 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_664) (mv := MF 0 T (LS (SW 1249 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t699) rfl (checkSigmaMove_freeze_of rfl rfl t699_ok)

private def st_665 : SState := (SS [(SF [0] [] [T,F] [T]),(SF [0,0] [[F,F]] [F] []),(SF [0,0] [[T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [T,F] [T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F]] [F] []),(SF [1,1] [[T,F]] [F] [])] 0)
private def lst_665 : SState := ⟨st_665.frags, setBit4 st_665.lmask 0⟩
private def d714_tl : List DesubTree := [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0)]
private theorem d714_tl_ok : checkDesubChildren certSigmaS1Tbl lst_665 A0 0 T 2 d714_tl = true := rfl
private def d715 : DesubTree := (DL 0)
private theorem d715_ok : checkDesubTree certSigmaS1Tbl lst_665 (A0.setS 0 1) d715 = true := rfl
private def d714_l1 : List DesubTree := d715 :: d714_tl
private theorem d714_l1_ok : checkDesubChildren certSigmaS1Tbl lst_665 A0 0 T 1 d714_l1 = true := checkDesubChildren_cons_of d715_ok d714_tl_ok
private def d716 : DesubTree := (DL 0)
private theorem d716_ok : checkDesubTree certSigmaS1Tbl lst_665 (A0.setS 0 0) d716 = true := rfl
private def d714_l0 : List DesubTree := d716 :: d714_l1
private theorem d714_l0_ok : checkDesubChildren certSigmaS1Tbl lst_665 A0 0 T 0 d714_l0 = true := checkDesubChildren_cons_of d716_ok d714_l1_ok
private def d714 : DesubTree := BS 0 d714_l0
private theorem d714_ok : checkDesubTree certSigmaS1Tbl lst_665 A0 d714 = true := checkDesubTree_branchS_of rfl d714_l0_ok
private def t717 : ShortTree := (SN none (PL 1 1) (SN (some (DF 2)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 2)) (SN (some (DF 1)) (PL 0 0) (PL 1 1)) (PL 1 1))) PF) PF)))
private theorem t717_ok : checkShortTree certSigmaS1Tbl st_665 0 T [] t717 = true := rfl
private theorem st_665_ok : ∃ st mv, certSigmaS1Tbl.get 665 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_665) (mv := MF 0 T (LD d714) t717) rfl (checkSigmaMove_freeze_of rfl d714_ok t717_ok)

private def st_666 : SState := (SS [(SF [0] [] [T,F] [T]),(SF [0,0] [[F,F]] [F] []),(SF [0,0] [[T,F]] [F] []),(SF [0,1,0] [[T],[F]] [F] []),(SF [1] [] [T,T] [T]),(SF [1,0,1] [[F],[T]] [T] []),(SF [1,1] [[F,T]] [T] []),(SF [1,1] [[T,T]] [T] [])] 0)
private def lst_666 : SState := ⟨st_666.frags, setBit4 st_666.lmask 0⟩
private def d718_tl : List DesubTree := [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0)]
private theorem d718_tl_ok : checkDesubChildren certSigmaS1Tbl lst_666 A0 0 T 2 d718_tl = true := rfl
private def d719 : DesubTree := (DL 0)
private theorem d719_ok : checkDesubTree certSigmaS1Tbl lst_666 (A0.setS 0 1) d719 = true := rfl
private def d718_l1 : List DesubTree := d719 :: d718_tl
private theorem d718_l1_ok : checkDesubChildren certSigmaS1Tbl lst_666 A0 0 T 1 d718_l1 = true := checkDesubChildren_cons_of d719_ok d718_tl_ok
private def d720 : DesubTree := (DL 0)
private theorem d720_ok : checkDesubTree certSigmaS1Tbl lst_666 (A0.setS 0 0) d720 = true := rfl
private def d718_l0 : List DesubTree := d720 :: d718_l1
private theorem d718_l0_ok : checkDesubChildren certSigmaS1Tbl lst_666 A0 0 T 0 d718_l0 = true := checkDesubChildren_cons_of d720_ok d718_l1_ok
private def d718 : DesubTree := BS 0 d718_l0
private theorem d718_ok : checkDesubTree certSigmaS1Tbl lst_666 A0 d718 = true := checkDesubTree_branchS_of rfl d718_l0_ok
private def t721 : ShortTree := (SN none (PL 1 1) (SN (some (DF 2)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 2)) (SN (some (DF 1)) (PL 0 0) (PL 1 1)) (PL 1 1))) PF) PF)))
private theorem t721_ok : checkShortTree certSigmaS1Tbl st_666 0 T [] t721 = true := rfl
private theorem st_666_ok : ∃ st mv, certSigmaS1Tbl.get 666 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_666) (mv := MF 0 T (LD d718) t721) rfl (checkSigmaMove_freeze_of rfl d718_ok t721_ok)

private def st_667 : SState := (SS [(SF [0] [] [T,T] [T]),(SF [0,0] [[F,T]] [T] []),(SF [0,0] [[T,T]] [T] []),(SF [0,1,0] [[T],[T]] [T] []),(SF [1] [] [T,T] [T]),(SF [1,0,1] [[T],[T]] [T] []),(SF [1,1] [[F,T]] [T] []),(SF [1,1] [[T,T]] [T] [])] 0)
private def t722 : ShortTree := (SN none (SN (some (DF 0)) (PR 1 1) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PR 1 1) (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (PR 1 1)) PF))) PF) (PR 0 0))) (PR 2 1))
private theorem t722_ok : checkShortTree certSigmaS1Tbl st_667 0 F [] t722 = true := rfl
private theorem st_667_ok : ∃ st mv, certSigmaS1Tbl.get 667 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_667) (mv := MF 0 F (LD (BS 0 [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t722) rfl (checkSigmaMove_freeze_of rfl rfl t722_ok)

private def sl18 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DG 1 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PR 1 1) (PR 2 1)))
]
private theorem sl18_ok : checkSigmaMoveSlice certSigmaS1Tbl 668 sl18 = true := rfl

private def st_669 : SState := (SS [(SF [0] [] [F] [F,F]),(SF [0,0] [[F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F] [F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F] [F,F])] 0)
private def t724 : ShortTree := (PR 0 0)
private theorem t724_ok : checkShortTree certSigmaS1Tbl st_669 0 F [F] t724 = true := rfl
private def h726 : HereWit := (HS (SW 1254 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h726_ok : checkHereWit certSigmaS1Tbl st_669 0 [T] h726 = true := rfl
private def h728 : HereWit := (DF 1)
private theorem h728_ok : checkHereWit certSigmaS1Tbl st_669 0 [F,T] h728 = true := rfl
private def t729 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (HS (SW 1255 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 1)))) PF) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (HS (SW 1256 1 2 0 0 [2,0,4,3,5,6,1]))) (SL (DF 1)) PF)) PF))) (PR 0 0)) PF)))
private theorem t729_ok : checkShortTree certSigmaS1Tbl st_669 0 F [F,F,T] t729 = true := rfl
private def t730 : ShortTree := (PR 0 0)
private theorem t730_ok : checkShortTree certSigmaS1Tbl st_669 0 F [T,F,T] t730 = true := rfl
private def t727 : ShortTree := SN (some h728) t729 t730
private theorem t727_ok : checkShortTree certSigmaS1Tbl st_669 0 F [F,T] t727 = true := checkShortTree_node_of h728_ok t729_ok t730_ok
private def h732 : HereWit := (HS (SW 1257 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h732_ok : checkHereWit certSigmaS1Tbl st_669 0 [T,T] h732 = true := rfl
private def h734 : HereWit := (DF 1)
private theorem h734_ok : checkHereWit certSigmaS1Tbl st_669 0 [F,T,T] h734 = true := rfl
private def h736 : HereWit := (DF 0)
private theorem h736_ok : checkHereWit certSigmaS1Tbl st_669 0 [F,F,T,T] h736 = true := rfl
private def t737 : ShortTree := PF
private theorem t737_ok : checkShortTree certSigmaS1Tbl st_669 0 F [F,F,F,T,T] t737 = true := rfl
private def h739 : HereWit := (HS (SW 1258 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h739_ok : checkHereWit certSigmaS1Tbl st_669 0 [T,F,F,T,T] h739 = true := rfl
private def t740 : ShortTree := (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF)
private theorem t740_ok : checkShortTree certSigmaS1Tbl st_669 0 F [F,T,F,F,T,T] t740 = true := rfl
private def t741 : ShortTree := (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (HS (SW 1259 1 2 0 0 [2,0,4,3,5,6,1]))) (SL (DF 1)) (SL (DF 1)))) PF) PF)) PF)
private theorem t741_ok : checkShortTree certSigmaS1Tbl st_669 0 F [T,T,F,F,T,T] t741 = true := rfl
private def t738 : ShortTree := SN (some h739) t740 t741
private theorem t738_ok : checkShortTree certSigmaS1Tbl st_669 0 F [T,F,F,T,T] t738 = true := checkShortTree_node_of h739_ok t740_ok t741_ok
private def t735 : ShortTree := SN (some h736) t737 t738
private theorem t735_ok : checkShortTree certSigmaS1Tbl st_669 0 F [F,F,T,T] t735 = true := checkShortTree_node_of h736_ok t737_ok t738_ok
private def t742 : ShortTree := (SN (some (HS (SW 1260 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 1)) (SL (DF 1)) PF))) PF) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 1)) (SL (DF 0)) PF) PF)) PF))) PF) PF)
private theorem t742_ok : checkShortTree certSigmaS1Tbl st_669 0 F [T,F,T,T] t742 = true := rfl
private def t733 : ShortTree := SN (some h734) t735 t742
private theorem t733_ok : checkShortTree certSigmaS1Tbl st_669 0 F [F,T,T] t733 = true := checkShortTree_node_of h734_ok t735_ok t742_ok
private def t743 : ShortTree := PF
private theorem t743_ok : checkShortTree certSigmaS1Tbl st_669 0 F [T,T,T] t743 = true := rfl
private def t731 : ShortTree := SN (some h732) t733 t743
private theorem t731_ok : checkShortTree certSigmaS1Tbl st_669 0 F [T,T] t731 = true := checkShortTree_node_of h732_ok t733_ok t743_ok
private def t725 : ShortTree := SN (some h726) t727 t731
private theorem t725_ok : checkShortTree certSigmaS1Tbl st_669 0 F [T] t725 = true := checkShortTree_node_of h726_ok t727_ok t731_ok
private def t723 : ShortTree := SN none t724 t725
private theorem t723_ok : checkShortTree certSigmaS1Tbl st_669 0 F [] t723 = true := checkShortTree_node_of rfl t724_ok t725_ok
private theorem st_669_ok : ∃ st mv, certSigmaS1Tbl.get 669 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_669) (mv := MF 0 F (LS (SW 1253 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t723) rfl (checkSigmaMove_freeze_of rfl rfl t723_ok)

private def st_670 : SState := (SS [(SF [0] [] [F] [F,F]),(SF [0,0] [[F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [F] [F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [F] [T,F])] 0)
private def t745 : ShortTree := (PL 1 1)
private theorem t745_ok : checkShortTree certSigmaS1Tbl st_670 0 T [F] t745 = true := rfl
private def h747 : HereWit := (HS (SW 1262 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h747_ok : checkHereWit certSigmaS1Tbl st_670 0 [T] h747 = true := rfl
private def h749 : HereWit := (DF 0)
private theorem h749_ok : checkHereWit certSigmaS1Tbl st_670 0 [T,F] h749 = true := rfl
private def h751 : HereWit := (DF 0)
private theorem h751_ok : checkHereWit certSigmaS1Tbl st_670 0 [T,F,F] h751 = true := rfl
private def t752 : ShortTree := PF
private theorem t752_ok : checkShortTree certSigmaS1Tbl st_670 0 T [T,F,F,F] t752 = true := rfl
private def h754 : HereWit := (DF 0)
private theorem h754_ok : checkHereWit certSigmaS1Tbl st_670 0 [T,F,F,T] h754 = true := rfl
private def t755 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 3 2) (SN (some (HS (SW 1263 1 2 0 0 [2,0,4,3,5,6,1]))) (SL (DF 0)) PF))) PF) PF)))
private theorem t755_ok : checkShortTree certSigmaS1Tbl st_670 0 T [T,F,F,T,F] t755 = true := rfl
private def t756 : ShortTree := (SN (some (HS (SW 1264 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF)
private theorem t756_ok : checkShortTree certSigmaS1Tbl st_670 0 T [T,F,F,T,T] t756 = true := rfl
private def t753 : ShortTree := SN (some h754) t755 t756
private theorem t753_ok : checkShortTree certSigmaS1Tbl st_670 0 T [T,F,F,T] t753 = true := checkShortTree_node_of h754_ok t755_ok t756_ok
private def t750 : ShortTree := SN (some h751) t752 t753
private theorem t750_ok : checkShortTree certSigmaS1Tbl st_670 0 T [T,F,F] t750 = true := checkShortTree_node_of h751_ok t752_ok t753_ok
private def t757 : ShortTree := (PL 3 2)
private theorem t757_ok : checkShortTree certSigmaS1Tbl st_670 0 T [T,F,T] t757 = true := rfl
private def t748 : ShortTree := SN (some h749) t750 t757
private theorem t748_ok : checkShortTree certSigmaS1Tbl st_670 0 T [T,F] t748 = true := checkShortTree_node_of h749_ok t750_ok t757_ok
private def t758 : ShortTree := (PL 3 2)
private theorem t758_ok : checkShortTree certSigmaS1Tbl st_670 0 T [T,T] t758 = true := rfl
private def t746 : ShortTree := SN (some h747) t748 t758
private theorem t746_ok : checkShortTree certSigmaS1Tbl st_670 0 T [T] t746 = true := checkShortTree_node_of h747_ok t748_ok t758_ok
private def t744 : ShortTree := SN none t745 t746
private theorem t744_ok : checkShortTree certSigmaS1Tbl st_670 0 T [] t744 = true := checkShortTree_node_of rfl t745_ok t746_ok
private theorem st_670_ok : ∃ st mv, certSigmaS1Tbl.get 670 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_670) (mv := MF 0 T (LS (SW 1261 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t744) rfl (checkSigmaMove_freeze_of rfl rfl t744_ok)

private def st_671 : SState := (SS [(SF [0] [] [F] [F,F]),(SF [0,0] [[F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [F] [F,F]),(SF [2] [] [F] [T,F]),(SF [2,0,2] [[T],[F]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F]] [] [T])] 0)
private def t760 : ShortTree := (PL 1 1)
private theorem t760_ok : checkShortTree certSigmaS1Tbl st_671 0 T [F] t760 = true := rfl
private def h762 : HereWit := (HS (SW 1266 1 2 0 0 [2,0,3,1,5,6,4]))
private theorem h762_ok : checkHereWit certSigmaS1Tbl st_671 0 [T] h762 = true := rfl
private def h764 : HereWit := (DF 0)
private theorem h764_ok : checkHereWit certSigmaS1Tbl st_671 0 [T,F] h764 = true := rfl
private def h766 : HereWit := (DF 0)
private theorem h766_ok : checkHereWit certSigmaS1Tbl st_671 0 [T,F,F] h766 = true := rfl
private def t767 : ShortTree := PF
private theorem t767_ok : checkShortTree certSigmaS1Tbl st_671 0 T [T,F,F,F] t767 = true := rfl
private def h769 : HereWit := (DF 0)
private theorem h769_ok : checkHereWit certSigmaS1Tbl st_671 0 [T,F,F,T] h769 = true := rfl
private def t770 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 3 2) (SN (some (HS (SW 1267 1 2 0 0 [2,0,3,1,5,6,4]))) (SL (DF 0)) PF))) PF) PF)))
private theorem t770_ok : checkShortTree certSigmaS1Tbl st_671 0 T [T,F,F,T,F] t770 = true := rfl
private def t771 : ShortTree := (SN (some (HS (SW 1268 1 2 0 0 [2,0,3,1,5,6,4]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF)
private theorem t771_ok : checkShortTree certSigmaS1Tbl st_671 0 T [T,F,F,T,T] t771 = true := rfl
private def t768 : ShortTree := SN (some h769) t770 t771
private theorem t768_ok : checkShortTree certSigmaS1Tbl st_671 0 T [T,F,F,T] t768 = true := checkShortTree_node_of h769_ok t770_ok t771_ok
private def t765 : ShortTree := SN (some h766) t767 t768
private theorem t765_ok : checkShortTree certSigmaS1Tbl st_671 0 T [T,F,F] t765 = true := checkShortTree_node_of h766_ok t767_ok t768_ok
private def t772 : ShortTree := (PL 3 2)
private theorem t772_ok : checkShortTree certSigmaS1Tbl st_671 0 T [T,F,T] t772 = true := rfl
private def t763 : ShortTree := SN (some h764) t765 t772
private theorem t763_ok : checkShortTree certSigmaS1Tbl st_671 0 T [T,F] t763 = true := checkShortTree_node_of h764_ok t765_ok t772_ok
private def t773 : ShortTree := (PL 3 2)
private theorem t773_ok : checkShortTree certSigmaS1Tbl st_671 0 T [T,T] t773 = true := rfl
private def t761 : ShortTree := SN (some h762) t763 t773
private theorem t761_ok : checkShortTree certSigmaS1Tbl st_671 0 T [T] t761 = true := checkShortTree_node_of h762_ok t763_ok t773_ok
private def t759 : ShortTree := SN none t760 t761
private theorem t759_ok : checkShortTree certSigmaS1Tbl st_671 0 T [] t759 = true := checkShortTree_node_of rfl t760_ok t761_ok
private theorem st_671_ok : ∃ st mv, certSigmaS1Tbl.get 671 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_671) (mv := MF 0 T (LS (SW 1265 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t759) rfl (checkSigmaMove_freeze_of rfl rfl t759_ok)

private def sl19 : List SigmaMove := [
  (MF 1 T (LS (SW 1269 1 0 2 0 [4,6,5,7,0,2,1,3,8])) (SN none (SN (some (HS (SW 1270 0 2 0 0 [0,4,1,2,3,6,5]))) (PL 2 1) (SN (some (HS (SW 1271 0 2 0 0 [0,4,1,2,3,6,5]))) (PL 7 2) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1272 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 2)) (SN (some (DF 2)) (PL 7 2) (PL 2 1)) (PL 2 1))) PF) PF))) (SN (some (DF 6)) (PL 6 1) (PL 7 2))))
]
private theorem sl19_ok : checkSigmaMoveSlice certSigmaS1Tbl 672 sl19 = true := rfl

private def sl20 : List SigmaMove := [
  (MF 1 T (LS (SW 1273 1 0 2 0 [1,3,2,4,0,5,7,6,8])) (SN none (SN (some (HS (SW 1274 0 2 0 0 [0,1,3,2,4,6,5]))) (PL 1 0) (SN (some (HS (SW 1275 0 2 0 0 [0,1,3,2,4,6,5]))) (PL 4 2) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (HS (SW 1276 0 2 0 0 [0,1,3,2,4,6,5]))) PF (SN (some (DF 1)) (SN (some (DF 1)) (PL 4 2) (PL 1 0)) (PL 1 0))) PF) PF))) (SN (some (DF 3)) (PL 3 1) (PL 4 2))))
]
private theorem sl20_ok : checkSigmaMoveSlice certSigmaS1Tbl 673 sl20 = true := rfl

private def sl21 : List SigmaMove := [
  (MF 0 T (LS (SW 1277 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (HS (SW 1278 1 2 0 0 [2,0,4,3,5,6,1]))) (PL 0 0) (SN (some (HS (SW 1279 1 2 0 0 [2,0,4,3,5,6,1]))) (PL 2 2) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (HS (SW 1280 1 2 0 0 [2,0,4,3,5,6,1]))) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 2 2) (PL 0 0)) (PL 0 0))) PF) PF))) (SN (some (DF 1)) (PL 1 1) (PL 2 2))))
]
private theorem sl21_ok : checkSigmaMoveSlice certSigmaS1Tbl 674 sl21 = true := rfl

private def st_675 : SState := (SS [(SF [0] [] [F] [F,F]),(SF [0,0] [[F,F]] [] [F]),(SF [0,0] [[F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F] [F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F]] [] [F]),(SF [1,1] [[F,T]] [] [F])] 0)
private def t774 : ShortTree := (SN none (PR 0 0) (SN (some (HS (SW 1281 1 0 0 0 [1,0,3,4,2]))) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 2)) (SN (some (DF 1)) (PR 2 1) (PR 0 0)) PF))) (PR 0 0)) (PR 2 1)))
private theorem t774_ok : checkShortTree certSigmaS1Tbl st_675 0 F [] t774 = true := rfl
private theorem st_675_ok : ∃ st mv, certSigmaS1Tbl.get 675 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_675) (mv := MF 0 F (LD (BP 0 [(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 2 0),(DG 1 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0)])) t774) rfl (checkSigmaMove_freeze_of rfl rfl t774_ok)

private def st_676 : SState := (SS [(SF [0] [] [F] [F,F]),(SF [0,0] [[F,F]] [] [F]),(SF [0,0] [[F,T]] [] [F]),(SF [0,1,0] [[F],[T]] [] [F]),(SF [1] [] [F] [T,F]),(SF [1,0,1] [[T],[F]] [] [T]),(SF [1,1] [[T,F]] [] [T]),(SF [1,1] [[T,T]] [] [T])] 0)
private def lst_676 : SState := ⟨st_676.frags, setBit4 st_676.lmask 1⟩
private def d775_tl : List DesubTree := [(BS 1 [(DL 4),(DL 4),(DG 7 0),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DG 6 0)]),(DR 4),(BS 1 [(DL 4),(DL 4),(DG 6 0),(DG 7 0),(DL 4),(DG 7 0),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DG 6 0)]),(DR 4),(DR 4),(BS 1 [(DL 4),(DL 4),(DG 6 0),(DG 7 0),(DL 4),(DG 7 0),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DG 6 0)])]
private theorem d775_tl_ok : checkDesubChildren certSigmaS1Tbl lst_676 A0 1 F 3 d775_tl = true := rfl
private def d776 : DesubTree := (BS 1 [(DL 4),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DG 6 0),(DG 7 0),(DG 6 0)])
private theorem d776_ok : checkDesubTree certSigmaS1Tbl lst_676 (A0.setP 1 2) d776 = true := rfl
private def d775_l2 : List DesubTree := d776 :: d775_tl
private theorem d775_l2_ok : checkDesubChildren certSigmaS1Tbl lst_676 A0 1 F 2 d775_l2 = true := checkDesubChildren_cons_of d776_ok d775_tl_ok
private def d777 : DesubTree := (DR 4)
private theorem d777_ok : checkDesubTree certSigmaS1Tbl lst_676 (A0.setP 1 1) d777 = true := rfl
private def d775_l1 : List DesubTree := d777 :: d775_l2
private theorem d775_l1_ok : checkDesubChildren certSigmaS1Tbl lst_676 A0 1 F 1 d775_l1 = true := checkDesubChildren_cons_of d777_ok d775_l2_ok
private def d778 : DesubTree := (DR 4)
private theorem d778_ok : checkDesubTree certSigmaS1Tbl lst_676 (A0.setP 1 0) d778 = true := rfl
private def d775_l0 : List DesubTree := d778 :: d775_l1
private theorem d775_l0_ok : checkDesubChildren certSigmaS1Tbl lst_676 A0 1 F 0 d775_l0 = true := checkDesubChildren_cons_of d778_ok d775_l1_ok
private def d775 : DesubTree := BP 1 d775_l0
private theorem d775_ok : checkDesubTree certSigmaS1Tbl lst_676 A0 d775 = true := checkDesubTree_branchP_of rfl d775_l0_ok
private def t779 : ShortTree := (SN none (SN (some (DF 7)) (PL 3 1) (PL 7 1)) (PL 7 1))
private theorem t779_ok : checkShortTree certSigmaS1Tbl st_676 1 T [] t779 = true := rfl
private theorem st_676_ok : ∃ st mv, certSigmaS1Tbl.get 676 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_676) (mv := MF 1 T (LD d775) t779) rfl (checkSigmaMove_freeze_of rfl d775_ok t779_ok)

private def st_677 : SState := (SS [(SF [0] [] [F] [T,F]),(SF [0,0] [[T,F]] [] [T]),(SF [0,0] [[T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [1] [] [F] [T,F]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F]] [] [T]),(SF [1,1] [[T,T]] [] [T])] 0)
private def lst_677 : SState := ⟨st_677.frags, setBit4 st_677.lmask 0⟩
private def d780_tl : List DesubTree := [(BS 0 [(DL 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)]),(DR 0),(DR 0),(BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 2 0),(DL 0),(DG 2 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DG 1 0)])]
private theorem d780_tl_ok : checkDesubChildren certSigmaS1Tbl lst_677 A0 0 F 3 d780_tl = true := rfl
private def d781 : DesubTree := (BS 0 [(DL 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DG 1 0),(DG 2 0),(DG 1 0)])
private theorem d781_ok : checkDesubTree certSigmaS1Tbl lst_677 (A0.setP 0 2) d781 = true := rfl
private def d780_l2 : List DesubTree := d781 :: d780_tl
private theorem d780_l2_ok : checkDesubChildren certSigmaS1Tbl lst_677 A0 0 F 2 d780_l2 = true := checkDesubChildren_cons_of d781_ok d780_tl_ok
private def d782 : DesubTree := (DR 0)
private theorem d782_ok : checkDesubTree certSigmaS1Tbl lst_677 (A0.setP 0 1) d782 = true := rfl
private def d780_l1 : List DesubTree := d782 :: d780_l2
private theorem d780_l1_ok : checkDesubChildren certSigmaS1Tbl lst_677 A0 0 F 1 d780_l1 = true := checkDesubChildren_cons_of d782_ok d780_l2_ok
private def d783 : DesubTree := (DR 0)
private theorem d783_ok : checkDesubTree certSigmaS1Tbl lst_677 (A0.setP 0 0) d783 = true := rfl
private def d780_l0 : List DesubTree := d783 :: d780_l1
private theorem d780_l0_ok : checkDesubChildren certSigmaS1Tbl lst_677 A0 0 F 0 d780_l0 = true := checkDesubChildren_cons_of d783_ok d780_l1_ok
private def d780 : DesubTree := BP 0 d780_l0
private theorem d780_ok : checkDesubTree certSigmaS1Tbl lst_677 A0 d780 = true := checkDesubTree_branchP_of rfl d780_l0_ok
private def t784 : ShortTree := (SN none (SN (some (DF 2)) (PL 0 0) (PL 2 1)) (PL 2 1))
private theorem t784_ok : checkShortTree certSigmaS1Tbl st_677 0 T [] t784 = true := rfl
private theorem st_677_ok : ∃ st mv, certSigmaS1Tbl.get 677 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_677) (mv := MF 0 T (LD d780) t784) rfl (checkSigmaMove_freeze_of rfl d780_ok t784_ok)

private def sl22 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 2)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0))))
]
private theorem sl22_ok : checkSigmaMoveSlice certSigmaS1Tbl 678 sl22 = true := rfl

private def sl23 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 1)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 2)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0)))),
  (MF 1 T (LD (BS 1 [(DL 2),(DL 2),(DL 3),(DL 3),(DL 2),(DL 3),(BP 1 [(DR 2),(DR 2),(DG 5 0),(DR 3),(DR 2),(DR 3),(DR 2),(DR 2),(DR 3)]),(DL 2),(DL 3),(DL 3),(DL 3)])) (SN none (SN (some (DF 6)) (PL 2 0) (PL 6 1)) (PL 6 1)))
]
private theorem sl23_ok : checkSigmaMoveSlice certSigmaS1Tbl 679 sl23 = true := rfl

private def sl24 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)]),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (SN (some (DF 3)) (PL 0 0) (PL 3 1)) (PL 3 1)))
]
private theorem sl24_ok : checkSigmaMoveSlice certSigmaS1Tbl 681 sl24 = true := rfl

private def st_682 : SState := (SS [(SF [0] [] [T,F,F] [T,F,F]),(SF [0,0] [[T,F,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F] [T,F,F]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F] [T,F,F])] 0)
private def t786 : ShortTree := (PL 0 0)
private theorem t786_ok : checkShortTree certSigmaS1Tbl st_682 0 T [F] t786 = true := rfl
private def h788 : HereWit := (DF 2)
private theorem h788_ok : checkHereWit certSigmaS1Tbl st_682 0 [T] h788 = true := rfl
private def h790 : HereWit := (DF 0)
private theorem h790_ok : checkHereWit certSigmaS1Tbl st_682 0 [T,F] h790 = true := rfl
private def h792 : HereWit := (DF 0)
private theorem h792_ok : checkHereWit certSigmaS1Tbl st_682 0 [T,F,F] h792 = true := rfl
private def t793 : ShortTree := PF
private theorem t793_ok : checkShortTree certSigmaS1Tbl st_682 0 T [T,F,F,F] t793 = true := rfl
private def h795 : HereWit := (HS (SW 1283 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h795_ok : checkHereWit certSigmaS1Tbl st_682 0 [T,F,F,T] h795 = true := rfl
private def t796 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1284 1 2 0 0 [2,0,4,3,5,6,1]))) (PL 2 2) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t796_ok : checkShortTree certSigmaS1Tbl st_682 0 T [T,F,F,T,F] t796 = true := rfl
private def t797 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF)
private theorem t797_ok : checkShortTree certSigmaS1Tbl st_682 0 T [T,F,F,T,T] t797 = true := rfl
private def t794 : ShortTree := SN (some h795) t796 t797
private theorem t794_ok : checkShortTree certSigmaS1Tbl st_682 0 T [T,F,F,T] t794 = true := checkShortTree_node_of h795_ok t796_ok t797_ok
private def t791 : ShortTree := SN (some h792) t793 t794
private theorem t791_ok : checkShortTree certSigmaS1Tbl st_682 0 T [T,F,F] t791 = true := checkShortTree_node_of h792_ok t793_ok t794_ok
private def t798 : ShortTree := (PL 2 2)
private theorem t798_ok : checkShortTree certSigmaS1Tbl st_682 0 T [T,F,T] t798 = true := rfl
private def t789 : ShortTree := SN (some h790) t791 t798
private theorem t789_ok : checkShortTree certSigmaS1Tbl st_682 0 T [T,F] t789 = true := checkShortTree_node_of h790_ok t791_ok t798_ok
private def t799 : ShortTree := (PL 2 2)
private theorem t799_ok : checkShortTree certSigmaS1Tbl st_682 0 T [T,T] t799 = true := rfl
private def t787 : ShortTree := SN (some h788) t789 t799
private theorem t787_ok : checkShortTree certSigmaS1Tbl st_682 0 T [T] t787 = true := checkShortTree_node_of h788_ok t789_ok t799_ok
private def t785 : ShortTree := SN none t786 t787
private theorem t785_ok : checkShortTree certSigmaS1Tbl st_682 0 T [] t785 = true := checkShortTree_node_of rfl t786_ok t787_ok
private theorem st_682_ok : ∃ st mv, certSigmaS1Tbl.get 682 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_682) (mv := MF 0 T (LS (SW 1282 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t785) rfl (checkSigmaMove_freeze_of rfl rfl t785_ok)

private def sl25 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)]),(DL 0),(BP 0 [(DR 0),(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 2 0),(DR 0),(DR 0),(DG 2 0)])])) (SN none (PL 0 0) (PL 2 1))),
  (MF 0 T (LD (BP 0 [(DR 0),(DR 0),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PL 1 0) (PL 3 1)))
]
private theorem sl25_ok : checkSigmaMoveSlice certSigmaS1Tbl 683 sl25 = true := rfl

private def st_685 : SState := (SS [(SF [0] [] [T] [F,T]),(SF [0,0] [[F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T] [F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T] [F,T])] 0)
private def t801 : ShortTree := (SN (some (DF 2)) (PL 2 2) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (HS (SW 1286 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 2 2)) (PL 2 2))) PF) PF)))
private theorem t801_ok : checkShortTree certSigmaS1Tbl st_685 0 T [F] t801 = true := rfl
private def h803 : HereWit := (DF 0)
private theorem h803_ok : checkHereWit certSigmaS1Tbl st_685 0 [T] h803 = true := rfl
private def h805 : HereWit := (HS (SW 1287 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h805_ok : checkHereWit certSigmaS1Tbl st_685 0 [T,F] h805 = true := rfl
private def h807 : HereWit := (DF 0)
private theorem h807_ok : checkHereWit certSigmaS1Tbl st_685 0 [T,F,F] h807 = true := rfl
private def t808 : ShortTree := PF
private theorem t808_ok : checkShortTree certSigmaS1Tbl st_685 0 T [T,F,F,F] t808 = true := rfl
private def h810 : HereWit := (HS (SW 1288 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h810_ok : checkHereWit certSigmaS1Tbl st_685 0 [T,F,F,T] h810 = true := rfl
private def t811 : ShortTree := (SN (some (DF 2)) (PL 2 2) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (DF 1)) PF))) PF) PF)))
private theorem t811_ok : checkShortTree certSigmaS1Tbl st_685 0 T [T,F,F,T,F] t811 = true := rfl
private def t812 : ShortTree := (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SL (DF 0)) (PL 2 2))) PF) PF)) PF) PF)
private theorem t812_ok : checkShortTree certSigmaS1Tbl st_685 0 T [T,F,F,T,T] t812 = true := rfl
private def t809 : ShortTree := SN (some h810) t811 t812
private theorem t809_ok : checkShortTree certSigmaS1Tbl st_685 0 T [T,F,F,T] t809 = true := checkShortTree_node_of h810_ok t811_ok t812_ok
private def t806 : ShortTree := SN (some h807) t808 t809
private theorem t806_ok : checkShortTree certSigmaS1Tbl st_685 0 T [T,F,F] t806 = true := checkShortTree_node_of h807_ok t808_ok t809_ok
private def t813 : ShortTree := (PL 0 0)
private theorem t813_ok : checkShortTree certSigmaS1Tbl st_685 0 T [T,F,T] t813 = true := rfl
private def t804 : ShortTree := SN (some h805) t806 t813
private theorem t804_ok : checkShortTree certSigmaS1Tbl st_685 0 T [T,F] t804 = true := checkShortTree_node_of h805_ok t806_ok t813_ok
private def t814 : ShortTree := (PL 0 0)
private theorem t814_ok : checkShortTree certSigmaS1Tbl st_685 0 T [T,T] t814 = true := rfl
private def t802 : ShortTree := SN (some h803) t804 t814
private theorem t802_ok : checkShortTree certSigmaS1Tbl st_685 0 T [T] t802 = true := checkShortTree_node_of h803_ok t804_ok t814_ok
private def t800 : ShortTree := SN none t801 t802
private theorem t800_ok : checkShortTree certSigmaS1Tbl st_685 0 T [] t800 = true := checkShortTree_node_of rfl t801_ok t802_ok
private theorem st_685_ok : ∃ st mv, certSigmaS1Tbl.get 685 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_685) (mv := MF 0 T (LS (SW 1285 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t800) rfl (checkSigmaMove_freeze_of rfl rfl t800_ok)

private def st_686 : SState := (SS [(SF [0] [] [T] [F,T]),(SF [0,0] [[F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T] [F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T] [T,T])] 0)
private def t816 : ShortTree := (SN (some (DF 2)) (PL 2 2) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (HS (SW 1290 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 2 2)) (PL 2 2))) PF) PF)))
private theorem t816_ok : checkShortTree certSigmaS1Tbl st_686 0 T [F] t816 = true := rfl
private def h818 : HereWit := (DF 0)
private theorem h818_ok : checkHereWit certSigmaS1Tbl st_686 0 [T] h818 = true := rfl
private def h820 : HereWit := (HS (SW 1291 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h820_ok : checkHereWit certSigmaS1Tbl st_686 0 [T,F] h820 = true := rfl
private def h822 : HereWit := (DF 0)
private theorem h822_ok : checkHereWit certSigmaS1Tbl st_686 0 [T,F,F] h822 = true := rfl
private def t823 : ShortTree := PF
private theorem t823_ok : checkShortTree certSigmaS1Tbl st_686 0 T [T,F,F,F] t823 = true := rfl
private def h825 : HereWit := (HS (SW 1292 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h825_ok : checkHereWit certSigmaS1Tbl st_686 0 [T,F,F,T] h825 = true := rfl
private def t826 : ShortTree := (SN (some (DF 2)) (PL 2 2) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SL (DF 1)) PF))) PF) PF)))
private theorem t826_ok : checkShortTree certSigmaS1Tbl st_686 0 T [T,F,F,T,F] t826 = true := rfl
private def t827 : ShortTree := (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SL (DF 0)) (PL 2 2))) PF) PF)) PF) PF)
private theorem t827_ok : checkShortTree certSigmaS1Tbl st_686 0 T [T,F,F,T,T] t827 = true := rfl
private def t824 : ShortTree := SN (some h825) t826 t827
private theorem t824_ok : checkShortTree certSigmaS1Tbl st_686 0 T [T,F,F,T] t824 = true := checkShortTree_node_of h825_ok t826_ok t827_ok
private def t821 : ShortTree := SN (some h822) t823 t824
private theorem t821_ok : checkShortTree certSigmaS1Tbl st_686 0 T [T,F,F] t821 = true := checkShortTree_node_of h822_ok t823_ok t824_ok
private def t828 : ShortTree := (PL 0 0)
private theorem t828_ok : checkShortTree certSigmaS1Tbl st_686 0 T [T,F,T] t828 = true := rfl
private def t819 : ShortTree := SN (some h820) t821 t828
private theorem t819_ok : checkShortTree certSigmaS1Tbl st_686 0 T [T,F] t819 = true := checkShortTree_node_of h820_ok t821_ok t828_ok
private def t829 : ShortTree := (PL 0 0)
private theorem t829_ok : checkShortTree certSigmaS1Tbl st_686 0 T [T,T] t829 = true := rfl
private def t817 : ShortTree := SN (some h818) t819 t829
private theorem t817_ok : checkShortTree certSigmaS1Tbl st_686 0 T [T] t817 = true := checkShortTree_node_of h818_ok t819_ok t829_ok
private def t815 : ShortTree := SN none t816 t817
private theorem t815_ok : checkShortTree certSigmaS1Tbl st_686 0 T [] t815 = true := checkShortTree_node_of rfl t816_ok t817_ok
private theorem st_686_ok : ∃ st mv, certSigmaS1Tbl.get 686 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_686) (mv := MF 0 T (LS (SW 1289 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t815) rfl (checkSigmaMove_freeze_of rfl rfl t815_ok)

private def sl26 : List SigmaMove := [
  (MF 2 T (LS (SW 1293 2 0 1 0 [5,8,6,7,0,3,1,2,4])) (SN none (SN (some (DF 8)) (PL 3 1) (PL 8 1)) (PL 8 1))),
  (MF 1 T (LS (SW 1294 1 0 2 0 [4,6,5,7,0,2,1,3,8])) (SN none (SN (some (DF 6)) (PL 2 1) (PL 6 1)) (PL 6 1))),
  (MF 1 T (LS (SW 1295 1 0 2 0 [1,3,2,4,0,5,7,6,8])) (SN none (SN (some (DF 3)) (PL 2 2) (PL 3 1)) (PL 3 1)))
]
private theorem sl26_ok : checkSigmaMoveSlice certSigmaS1Tbl 687 sl26 = true := rfl

private def st_690 : SState := (SS [(SF [0] [] [T] [T,T]),(SF [0,0] [[T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T] [T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T] [T,T])] 0)
private def h832 : HereWit := (DF 1)
private theorem h832_ok : checkHereWit certSigmaS1Tbl st_690 0 [F] h832 = true := rfl
private def h834 : HereWit := (HS (SW 1297 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h834_ok : checkHereWit certSigmaS1Tbl st_690 0 [F,F] h834 = true := rfl
private def t835 : ShortTree := PF
private theorem t835_ok : checkShortTree certSigmaS1Tbl st_690 0 T [F,F,F] t835 = true := rfl
private def h837 : HereWit := (DF 0)
private theorem h837_ok : checkHereWit certSigmaS1Tbl st_690 0 [F,F,T] h837 = true := rfl
private def h839 : HereWit := (HS (SW 1298 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h839_ok : checkHereWit certSigmaS1Tbl st_690 0 [F,F,T,F] h839 = true := rfl
private def t840 : ShortTree := (SN (some (HS (SW 1299 1 2 0 0 [0,2,3,4,5,1,6]))) PF (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SL (DF 0))) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF)) PF) PF)))
private theorem t840_ok : checkShortTree certSigmaS1Tbl st_690 0 T [F,F,T,F,F] t840 = true := rfl
private def t841 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PL 1 1) (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) PF))
private theorem t841_ok : checkShortTree certSigmaS1Tbl st_690 0 T [F,F,T,F,T] t841 = true := rfl
private def t838 : ShortTree := SN (some h839) t840 t841
private theorem t838_ok : checkShortTree certSigmaS1Tbl st_690 0 T [F,F,T,F] t838 = true := checkShortTree_node_of h839_ok t840_ok t841_ok
private def t842 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (SN (some (DF 1)) PF (SL (DF 0))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)) PF) PF)
private theorem t842_ok : checkShortTree certSigmaS1Tbl st_690 0 T [F,F,T,T] t842 = true := rfl
private def t836 : ShortTree := SN (some h837) t838 t842
private theorem t836_ok : checkShortTree certSigmaS1Tbl st_690 0 T [F,F,T] t836 = true := checkShortTree_node_of h837_ok t838_ok t842_ok
private def t833 : ShortTree := SN (some h834) t835 t836
private theorem t833_ok : checkShortTree certSigmaS1Tbl st_690 0 T [F,F] t833 = true := checkShortTree_node_of h834_ok t835_ok t836_ok
private def t843 : ShortTree := (PL 1 1)
private theorem t843_ok : checkShortTree certSigmaS1Tbl st_690 0 T [F,T] t843 = true := rfl
private def t831 : ShortTree := SN (some h832) t833 t843
private theorem t831_ok : checkShortTree certSigmaS1Tbl st_690 0 T [F] t831 = true := checkShortTree_node_of h832_ok t833_ok t843_ok
private def t844 : ShortTree := (PL 1 1)
private theorem t844_ok : checkShortTree certSigmaS1Tbl st_690 0 T [T] t844 = true := rfl
private def t830 : ShortTree := SN none t831 t844
private theorem t830_ok : checkShortTree certSigmaS1Tbl st_690 0 T [] t830 = true := checkShortTree_node_of rfl t831_ok t844_ok
private theorem st_690_ok : ∃ st mv, certSigmaS1Tbl.get 690 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_690) (mv := MF 0 T (LS (SW 1296 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t830) rfl (checkSigmaMove_freeze_of rfl rfl t830_ok)

private def st_691 : SState := (SS [(SF [0] [] [T] [F,T]),(SF [0,0] [[F,F]] [] [F]),(SF [0,0] [[F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T] [F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F]] [] [F]),(SF [1,1] [[F,T]] [] [F])] 0)
private def t845 : ShortTree := (SN none (PR 1 1) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 1)) (PR 1 1) (SN (some (DF 0)) (SN (some (DF 1)) (PR 0 0) (PR 1 1)) PF))) (PR 0 0)) (PR 0 0)))
private theorem t845_ok : checkShortTree certSigmaS1Tbl st_691 0 F [] t845 = true := rfl
private theorem st_691_ok : ∃ st mv, certSigmaS1Tbl.get 691 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_691) (mv := MF 0 F (LD (BP 0 [(DR 0),(BS 0 [(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(BS 0 [(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0)])) t845) rfl (checkSigmaMove_freeze_of rfl rfl t845_ok)

private def sl27 : List SigmaMove := [
  (MF 1 T (LD (BP 1 [(DR 4),(DR 4),(BS 1 [(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DL 4)]),(DR 4),(BS 1 [(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0),(DG 6 0),(DL 4),(DL 4),(DL 4)]),(DR 4),(DR 4),(DR 4),(DR 4)])) (SN none (SN (some (DF 7)) (PL 3 1) (PL 7 1)) (PL 7 1)))
]
private theorem sl27_ok : checkSigmaMoveSlice certSigmaS1Tbl 692 sl27 = true := rfl

private def sl28 : List SigmaMove := [
  (MF 0 T (LD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (SN (some (DF 2)) (PL 1 1) (PL 2 1)) (PL 2 1)))
]
private theorem sl28_ok : checkSigmaMoveSlice certSigmaS1Tbl 693 sl28 = true := rfl

private def sl29 : List SigmaMove := [
  (MF 0 T (LD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PL 1 1) (PL 2 1)))
]
private theorem sl29_ok : checkSigmaMoveSlice certSigmaS1Tbl 694 sl29 = true := rfl

private def st_695 : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,3,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,3,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,3,2] [[F],[F]] [F] [])] 1)
private def h848 : HereWit := (DF 0)
private theorem h848_ok : checkHereWit certSigmaS1Tbl st_695 1 [F] h848 = true := rfl
private def t849 : ShortTree := (PR 0 2)
private theorem t849_ok : checkShortTree certSigmaS1Tbl st_695 1 F [F,F] t849 = true := rfl
private def h851 : HereWit := (HS (SW 696 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h851_ok : checkHereWit certSigmaS1Tbl st_695 1 [T,F] h851 = true := rfl
private def h853 : HereWit := (HS (SW 697 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h853_ok : checkHereWit certSigmaS1Tbl st_695 1 [F,T,F] h853 = true := rfl
private def h855 : HereWit := (DF 0)
private theorem h855_ok : checkHereWit certSigmaS1Tbl st_695 1 [F,F,T,F] h855 = true := rfl
private def t856 : ShortTree := PF
private theorem t856_ok : checkShortTree certSigmaS1Tbl st_695 1 F [F,F,F,T,F] t856 = true := rfl
private def h858 : HereWit := (DF 0)
private theorem h858_ok : checkHereWit certSigmaS1Tbl st_695 1 [T,F,F,T,F] h858 = true := rfl
private def t859 : ShortTree := (PR 0 2)
private theorem t859_ok : checkShortTree certSigmaS1Tbl st_695 1 F [F,T,F,F,T,F] t859 = true := rfl
private def t860 : ShortTree := (SN (some (HS (SW 698 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 699 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (DF 0)) PF (SN (some (HS (SW 700 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 701 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (DF 0)) PF (SL (DF 0))) PF) (SN (some (HS (SW 702 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (DF 0)) PF (SL (HS (SW 703 0 2 3 0 [3,0,1,2,4,6,7,8,5])))) PF))) (PR 0 2)) PF)
private theorem t860_ok : checkShortTree certSigmaS1Tbl st_695 1 F [T,T,F,F,T,F] t860 = true := rfl
private def t857 : ShortTree := SN (some h858) t859 t860
private theorem t857_ok : checkShortTree certSigmaS1Tbl st_695 1 F [T,F,F,T,F] t857 = true := checkShortTree_node_of h858_ok t859_ok t860_ok
private def t854 : ShortTree := SN (some h855) t856 t857
private theorem t854_ok : checkShortTree certSigmaS1Tbl st_695 1 F [F,F,T,F] t854 = true := checkShortTree_node_of h855_ok t856_ok t857_ok
private def t861 : ShortTree := PF
private theorem t861_ok : checkShortTree certSigmaS1Tbl st_695 1 F [T,F,T,F] t861 = true := rfl
private def t852 : ShortTree := SN (some h853) t854 t861
private theorem t852_ok : checkShortTree certSigmaS1Tbl st_695 1 F [F,T,F] t852 = true := checkShortTree_node_of h853_ok t854_ok t861_ok
private def h863 : HereWit := (HS (SW 704 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h863_ok : checkHereWit certSigmaS1Tbl st_695 1 [T,T,F] h863 = true := rfl
private def h865 : HereWit := (HS (SW 705 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h865_ok : checkHereWit certSigmaS1Tbl st_695 1 [F,T,T,F] h865 = true := rfl
private def h867 : HereWit := (DF 0)
private theorem h867_ok : checkHereWit certSigmaS1Tbl st_695 1 [F,F,T,T,F] h867 = true := rfl
private def t868 : ShortTree := PF
private theorem t868_ok : checkShortTree certSigmaS1Tbl st_695 1 F [F,F,F,T,T,F] t868 = true := rfl
private def h870 : HereWit := (HS (SW 706 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h870_ok : checkHereWit certSigmaS1Tbl st_695 1 [T,F,F,T,T,F] h870 = true := rfl
private def t871 : ShortTree := (SN (some (HS (SW 707 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 708 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 709 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SL (DF 0)) PF) PF))) PF)
private theorem t871_ok : checkShortTree certSigmaS1Tbl st_695 1 F [F,T,F,F,T,T,F] t871 = true := rfl
private def t872 : ShortTree := (SN (some (HS (SW 710 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (DF 0)) PF (SN (some (HS (SW 711 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 712 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (DF 0)) PF (SL (HS (SW 713 0 2 3 0 [3,0,1,2,4,6,7,8,5])))) PF) PF)) PF)
private theorem t872_ok : checkShortTree certSigmaS1Tbl st_695 1 F [T,T,F,F,T,T,F] t872 = true := rfl
private def t869 : ShortTree := SN (some h870) t871 t872
private theorem t869_ok : checkShortTree certSigmaS1Tbl st_695 1 F [T,F,F,T,T,F] t869 = true := checkShortTree_node_of h870_ok t871_ok t872_ok
private def t866 : ShortTree := SN (some h867) t868 t869
private theorem t866_ok : checkShortTree certSigmaS1Tbl st_695 1 F [F,F,T,T,F] t866 = true := checkShortTree_node_of h867_ok t868_ok t869_ok
private def h874 : HereWit := (HS (SW 714 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h874_ok : checkHereWit certSigmaS1Tbl st_695 1 [T,F,T,T,F] h874 = true := rfl
private def h876 : HereWit := (HS (SW 715 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h876_ok : checkHereWit certSigmaS1Tbl st_695 1 [F,T,F,T,T,F] h876 = true := rfl
private def t877 : ShortTree := (SN (some (DF 0)) PF (SN (some (HS (SW 716 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 717 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (HS (SW 718 0 2 3 0 [3,0,1,2,4,6,7,8,5]))))) PF) (SN (some (HS (SW 719 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (DF 0)) PF (SN (some (HS (SW 720 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SL (HS (SW 721 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF)) PF)))
private theorem t877_ok : checkShortTree certSigmaS1Tbl st_695 1 F [F,F,T,F,T,T,F] t877 = true := rfl
private def t878 : ShortTree := PF
private theorem t878_ok : checkShortTree certSigmaS1Tbl st_695 1 F [T,F,T,F,T,T,F] t878 = true := rfl
private def t875 : ShortTree := SN (some h876) t877 t878
private theorem t875_ok : checkShortTree certSigmaS1Tbl st_695 1 F [F,T,F,T,T,F] t875 = true := checkShortTree_node_of h876_ok t877_ok t878_ok
private def t879 : ShortTree := PF
private theorem t879_ok : checkShortTree certSigmaS1Tbl st_695 1 F [T,T,F,T,T,F] t879 = true := rfl
private def t873 : ShortTree := SN (some h874) t875 t879
private theorem t873_ok : checkShortTree certSigmaS1Tbl st_695 1 F [T,F,T,T,F] t873 = true := checkShortTree_node_of h874_ok t875_ok t879_ok
private def t864 : ShortTree := SN (some h865) t866 t873
private theorem t864_ok : checkShortTree certSigmaS1Tbl st_695 1 F [F,T,T,F] t864 = true := checkShortTree_node_of h865_ok t866_ok t873_ok
private def t880 : ShortTree := PF
private theorem t880_ok : checkShortTree certSigmaS1Tbl st_695 1 F [T,T,T,F] t880 = true := rfl
private def t862 : ShortTree := SN (some h863) t864 t880
private theorem t862_ok : checkShortTree certSigmaS1Tbl st_695 1 F [T,T,F] t862 = true := checkShortTree_node_of h863_ok t864_ok t880_ok
private def t850 : ShortTree := SN (some h851) t852 t862
private theorem t850_ok : checkShortTree certSigmaS1Tbl st_695 1 F [T,F] t850 = true := checkShortTree_node_of h851_ok t852_ok t862_ok
private def t847 : ShortTree := SN (some h848) t849 t850
private theorem t847_ok : checkShortTree certSigmaS1Tbl st_695 1 F [F] t847 = true := checkShortTree_node_of h848_ok t849_ok t850_ok
private def h882 : HereWit := (HS (SW 722 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h882_ok : checkHereWit certSigmaS1Tbl st_695 1 [T] h882 = true := rfl
private def h884 : HereWit := (HS (SW 723 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h884_ok : checkHereWit certSigmaS1Tbl st_695 1 [F,T] h884 = true := rfl
private def h886 : HereWit := (DF 0)
private theorem h886_ok : checkHereWit certSigmaS1Tbl st_695 1 [F,F,T] h886 = true := rfl
private def t887 : ShortTree := PF
private theorem t887_ok : checkShortTree certSigmaS1Tbl st_695 1 F [F,F,F,T] t887 = true := rfl
private def h889 : HereWit := (HS (SW 724 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h889_ok : checkHereWit certSigmaS1Tbl st_695 1 [T,F,F,T] h889 = true := rfl
private def t890 : ShortTree := (SN (some (HS (SW 725 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 726 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 727 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (DF 0)) PF (SN (some (HS (SW 728 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SL (HS (SW 729 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SL (HS (SW 730 0 2 3 0 [3,0,1,2,4,6,7,8,5]))))) PF) PF))) PF)
private theorem t890_ok : checkShortTree certSigmaS1Tbl st_695 1 F [F,T,F,F,T] t890 = true := rfl
private def h892 : HereWit := (HS (SW 731 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h892_ok : checkHereWit certSigmaS1Tbl st_695 1 [T,T,F,F,T] h892 = true := rfl
private def h894 : HereWit := (HS (SW 732 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h894_ok : checkHereWit certSigmaS1Tbl st_695 1 [F,T,T,F,F,T] h894 = true := rfl
private def t895 : ShortTree := (SN (some (DF 0)) PF (SN (some (HS (SW 733 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 734 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (HS (SW 735 0 2 3 0 [3,0,1,2,4,6,7,8,5]))))) PF) (SN (some (HS (SW 736 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (DF 0)) PF (SN (some (HS (SW 737 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SL (HS (SW 738 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF)) PF)))
private theorem t895_ok : checkShortTree certSigmaS1Tbl st_695 1 F [F,F,T,T,F,F,T] t895 = true := rfl
private def t896 : ShortTree := (SN (some (HS (SW 739 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 740 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (DF 0)) PF (SN (some (HS (SW 741 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 742 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SL (DF 0)) PF) (PR 0 2))) PF) PF)
private theorem t896_ok : checkShortTree certSigmaS1Tbl st_695 1 F [T,F,T,T,F,F,T] t896 = true := rfl
private def t893 : ShortTree := SN (some h894) t895 t896
private theorem t893_ok : checkShortTree certSigmaS1Tbl st_695 1 F [F,T,T,F,F,T] t893 = true := checkShortTree_node_of h894_ok t895_ok t896_ok
private def t897 : ShortTree := PF
private theorem t897_ok : checkShortTree certSigmaS1Tbl st_695 1 F [T,T,T,F,F,T] t897 = true := rfl
private def t891 : ShortTree := SN (some h892) t893 t897
private theorem t891_ok : checkShortTree certSigmaS1Tbl st_695 1 F [T,T,F,F,T] t891 = true := checkShortTree_node_of h892_ok t893_ok t897_ok
private def t888 : ShortTree := SN (some h889) t890 t891
private theorem t888_ok : checkShortTree certSigmaS1Tbl st_695 1 F [T,F,F,T] t888 = true := checkShortTree_node_of h889_ok t890_ok t891_ok
private def t885 : ShortTree := SN (some h886) t887 t888
private theorem t885_ok : checkShortTree certSigmaS1Tbl st_695 1 F [F,F,T] t885 = true := checkShortTree_node_of h886_ok t887_ok t888_ok
private def t898 : ShortTree := (PR 0 2)
private theorem t898_ok : checkShortTree certSigmaS1Tbl st_695 1 F [T,F,T] t898 = true := rfl
private def t883 : ShortTree := SN (some h884) t885 t898
private theorem t883_ok : checkShortTree certSigmaS1Tbl st_695 1 F [F,T] t883 = true := checkShortTree_node_of h884_ok t885_ok t898_ok
private def h900 : HereWit := (HS (SW 743 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h900_ok : checkHereWit certSigmaS1Tbl st_695 1 [T,T] h900 = true := rfl
private def h902 : HereWit := (HS (SW 744 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h902_ok : checkHereWit certSigmaS1Tbl st_695 1 [F,T,T] h902 = true := rfl
private def h904 : HereWit := (DF 0)
private theorem h904_ok : checkHereWit certSigmaS1Tbl st_695 1 [F,F,T,T] h904 = true := rfl
private def t905 : ShortTree := PF
private theorem t905_ok : checkShortTree certSigmaS1Tbl st_695 1 F [F,F,F,T,T] t905 = true := rfl
private def h907 : HereWit := (HS (SW 745 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h907_ok : checkHereWit certSigmaS1Tbl st_695 1 [T,F,F,T,T] h907 = true := rfl
private def t908 : ShortTree := (SN (some (HS (SW 746 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 747 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 748 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF)
private theorem t908_ok : checkShortTree certSigmaS1Tbl st_695 1 F [F,T,F,F,T,T] t908 = true := rfl
private def t909 : ShortTree := (SN (some (HS (SW 749 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (DF 0)) PF (SN (some (HS (SW 750 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 751 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (DF 0)) PF (SN (some (HS (SW 752 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SL (HS (SW 753 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SL (HS (SW 754 0 2 3 0 [3,0,1,2,4,6,7,8,5]))))) PF) PF)) PF)
private theorem t909_ok : checkShortTree certSigmaS1Tbl st_695 1 F [T,T,F,F,T,T] t909 = true := rfl
private def t906 : ShortTree := SN (some h907) t908 t909
private theorem t906_ok : checkShortTree certSigmaS1Tbl st_695 1 F [T,F,F,T,T] t906 = true := checkShortTree_node_of h907_ok t908_ok t909_ok
private def t903 : ShortTree := SN (some h904) t905 t906
private theorem t903_ok : checkShortTree certSigmaS1Tbl st_695 1 F [F,F,T,T] t903 = true := checkShortTree_node_of h904_ok t905_ok t906_ok
private def h911 : HereWit := (HS (SW 755 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h911_ok : checkHereWit certSigmaS1Tbl st_695 1 [T,F,T,T] h911 = true := rfl
private def h913 : HereWit := (HS (SW 756 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h913_ok : checkHereWit certSigmaS1Tbl st_695 1 [F,T,F,T,T] h913 = true := rfl
private def h915 : HereWit := (DF 0)
private theorem h915_ok : checkHereWit certSigmaS1Tbl st_695 1 [F,F,T,F,T,T] h915 = true := rfl
private def t916 : ShortTree := PF
private theorem t916_ok : checkShortTree certSigmaS1Tbl st_695 1 F [F,F,F,T,F,T,T] t916 = true := rfl
private def h918 : HereWit := (HS (SW 757 0 2 3 0 [3,0,1,2,4,6,7,8,5]))
private theorem h918_ok : checkHereWit certSigmaS1Tbl st_695 1 [T,F,F,T,F,T,T] h918 = true := rfl
private def t919 : ShortTree := (SN (some (HS (SW 758 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 759 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SL (HS (SW 760 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) PF))) PF)
private theorem t919_ok : checkShortTree certSigmaS1Tbl st_695 1 F [F,T,F,F,T,F,T,T] t919 = true := rfl
private def t920 : ShortTree := (SN (some (HS (SW 761 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (DF 0)) PF (SN (some (HS (SW 762 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SN (some (HS (SW 763 0 2 3 0 [3,0,1,2,4,6,7,8,5]))) (SL (DF 0)) PF) PF)) PF)
private theorem t920_ok : checkShortTree certSigmaS1Tbl st_695 1 F [T,T,F,F,T,F,T,T] t920 = true := rfl
private def t917 : ShortTree := SN (some h918) t919 t920
private theorem t917_ok : checkShortTree certSigmaS1Tbl st_695 1 F [T,F,F,T,F,T,T] t917 = true := checkShortTree_node_of h918_ok t919_ok t920_ok
private def t914 : ShortTree := SN (some h915) t916 t917
private theorem t914_ok : checkShortTree certSigmaS1Tbl st_695 1 F [F,F,T,F,T,T] t914 = true := checkShortTree_node_of h915_ok t916_ok t917_ok
private def t921 : ShortTree := PF
private theorem t921_ok : checkShortTree certSigmaS1Tbl st_695 1 F [T,F,T,F,T,T] t921 = true := rfl
private def t912 : ShortTree := SN (some h913) t914 t921
private theorem t912_ok : checkShortTree certSigmaS1Tbl st_695 1 F [F,T,F,T,T] t912 = true := checkShortTree_node_of h913_ok t914_ok t921_ok
private def t922 : ShortTree := PF
private theorem t922_ok : checkShortTree certSigmaS1Tbl st_695 1 F [T,T,F,T,T] t922 = true := rfl
private def t910 : ShortTree := SN (some h911) t912 t922
private theorem t910_ok : checkShortTree certSigmaS1Tbl st_695 1 F [T,F,T,T] t910 = true := checkShortTree_node_of h911_ok t912_ok t922_ok
private def t901 : ShortTree := SN (some h902) t903 t910
private theorem t901_ok : checkShortTree certSigmaS1Tbl st_695 1 F [F,T,T] t901 = true := checkShortTree_node_of h902_ok t903_ok t910_ok
private def t923 : ShortTree := PF
private theorem t923_ok : checkShortTree certSigmaS1Tbl st_695 1 F [T,T,T] t923 = true := rfl
private def t899 : ShortTree := SN (some h900) t901 t923
private theorem t899_ok : checkShortTree certSigmaS1Tbl st_695 1 F [T,T] t899 = true := checkShortTree_node_of h900_ok t901_ok t923_ok
private def t881 : ShortTree := SN (some h882) t883 t899
private theorem t881_ok : checkShortTree certSigmaS1Tbl st_695 1 F [T] t881 = true := checkShortTree_node_of h882_ok t883_ok t899_ok
private def t846 : ShortTree := SN none t847 t881
private theorem t846_ok : checkShortTree certSigmaS1Tbl st_695 1 F [] t846 = true := checkShortTree_node_of rfl t847_ok t881_ok
private theorem st_695_ok : ∃ st mv, certSigmaS1Tbl.get 695 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_695) (mv := MF 1 F (LS (SW 1300 0 1 2 3 [0,1,2,3,4,5,6,7,8])) t846) rfl (checkSigmaMove_freeze_of rfl rfl t846_ok)

private def st_696 : SState := (SS [(SF [0] [] [F,T,F,F] [F,T,F]),(SF [0,0] [[F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,F] [F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,F] [F,T,F])] 0)
private def h926 : HereWit := (DF 0)
private theorem h926_ok : checkHereWit certSigmaS1Tbl st_696 0 [F] h926 = true := rfl
private def t927 : ShortTree := (PR 0 0)
private theorem t927_ok : checkShortTree certSigmaS1Tbl st_696 0 F [F,F] t927 = true := rfl
private def h929 : HereWit := (DF 0)
private theorem h929_ok : checkHereWit certSigmaS1Tbl st_696 0 [T,F] h929 = true := rfl
private def t930 : ShortTree := (PR 1 1)
private theorem t930_ok : checkShortTree certSigmaS1Tbl st_696 0 F [F,T,F] t930 = true := rfl
private def h932 : HereWit := (HS (SW 1302 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h932_ok : checkHereWit certSigmaS1Tbl st_696 0 [T,T,F] h932 = true := rfl
private def t933 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1303 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF)) PF))) (PR 1 1))
private theorem t933_ok : checkShortTree certSigmaS1Tbl st_696 0 F [F,T,T,F] t933 = true := rfl
private def t934 : ShortTree := PF
private theorem t934_ok : checkShortTree certSigmaS1Tbl st_696 0 F [T,T,T,F] t934 = true := rfl
private def t931 : ShortTree := SN (some h932) t933 t934
private theorem t931_ok : checkShortTree certSigmaS1Tbl st_696 0 F [T,T,F] t931 = true := checkShortTree_node_of h932_ok t933_ok t934_ok
private def t928 : ShortTree := SN (some h929) t930 t931
private theorem t928_ok : checkShortTree certSigmaS1Tbl st_696 0 F [T,F] t928 = true := checkShortTree_node_of h929_ok t930_ok t931_ok
private def t925 : ShortTree := SN (some h926) t927 t928
private theorem t925_ok : checkShortTree certSigmaS1Tbl st_696 0 F [F] t925 = true := checkShortTree_node_of h926_ok t927_ok t928_ok
private def t935 : ShortTree := (PR 0 0)
private theorem t935_ok : checkShortTree certSigmaS1Tbl st_696 0 F [T] t935 = true := rfl
private def t924 : ShortTree := SN none t925 t935
private theorem t924_ok : checkShortTree certSigmaS1Tbl st_696 0 F [] t924 = true := checkShortTree_node_of rfl t925_ok t935_ok
private theorem st_696_ok : ∃ st mv, certSigmaS1Tbl.get 696 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_696) (mv := MF 0 F (LS (SW 1301 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t924) rfl (checkSigmaMove_freeze_of rfl rfl t924_ok)

private def st_697 : SState := (SS [(SF [0] [] [F,F,T,F,F] [F,F,T,F]),(SF [0,0] [[F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,F] [F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,F] [F,F,T,F])] 0)
private def t937 : ShortTree := (PR 0 0)
private theorem t937_ok : checkShortTree certSigmaS1Tbl st_697 0 F [F] t937 = true := rfl
private def h939 : HereWit := (DF 0)
private theorem h939_ok : checkHereWit certSigmaS1Tbl st_697 0 [T] h939 = true := rfl
private def t940 : ShortTree := (PR 1 1)
private theorem t940_ok : checkShortTree certSigmaS1Tbl st_697 0 F [F,T] t940 = true := rfl
private def h942 : HereWit := (HS (SW 1305 1 2 0 0 [2,0,4,3,5,6,1]))
private theorem h942_ok : checkHereWit certSigmaS1Tbl st_697 0 [T,T] h942 = true := rfl
private def h944 : HereWit := (DF 0)
private theorem h944_ok : checkHereWit certSigmaS1Tbl st_697 0 [F,T,T] h944 = true := rfl
private def h946 : HereWit := (DF 0)
private theorem h946_ok : checkHereWit certSigmaS1Tbl st_697 0 [F,F,T,T] h946 = true := rfl
private def t947 : ShortTree := PF
private theorem t947_ok : checkShortTree certSigmaS1Tbl st_697 0 F [F,F,F,T,T] t947 = true := rfl
private def h949 : HereWit := (DF 0)
private theorem h949_ok : checkHereWit certSigmaS1Tbl st_697 0 [T,F,F,T,T] h949 = true := rfl
private def t950 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) PF)
private theorem t950_ok : checkShortTree certSigmaS1Tbl st_697 0 F [F,T,F,F,T,T] t950 = true := rfl
private def t951 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1306 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) (SL (DF 0)))) PF) PF)) PF)
private theorem t951_ok : checkShortTree certSigmaS1Tbl st_697 0 F [T,T,F,F,T,T] t951 = true := rfl
private def t948 : ShortTree := SN (some h949) t950 t951
private theorem t948_ok : checkShortTree certSigmaS1Tbl st_697 0 F [T,F,F,T,T] t948 = true := checkShortTree_node_of h949_ok t950_ok t951_ok
private def t945 : ShortTree := SN (some h946) t947 t948
private theorem t945_ok : checkShortTree certSigmaS1Tbl st_697 0 F [F,F,T,T] t945 = true := checkShortTree_node_of h946_ok t947_ok t948_ok
private def t952 : ShortTree := (PR 1 1)
private theorem t952_ok : checkShortTree certSigmaS1Tbl st_697 0 F [T,F,T,T] t952 = true := rfl
private def t943 : ShortTree := SN (some h944) t945 t952
private theorem t943_ok : checkShortTree certSigmaS1Tbl st_697 0 F [F,T,T] t943 = true := checkShortTree_node_of h944_ok t945_ok t952_ok
private def t953 : ShortTree := PF
private theorem t953_ok : checkShortTree certSigmaS1Tbl st_697 0 F [T,T,T] t953 = true := rfl
private def t941 : ShortTree := SN (some h942) t943 t953
private theorem t941_ok : checkShortTree certSigmaS1Tbl st_697 0 F [T,T] t941 = true := checkShortTree_node_of h942_ok t943_ok t953_ok
private def t938 : ShortTree := SN (some h939) t940 t941
private theorem t938_ok : checkShortTree certSigmaS1Tbl st_697 0 F [T] t938 = true := checkShortTree_node_of h939_ok t940_ok t941_ok
private def t936 : ShortTree := SN none t937 t938
private theorem t936_ok : checkShortTree certSigmaS1Tbl st_697 0 F [] t936 = true := checkShortTree_node_of rfl t937_ok t938_ok
private theorem st_697_ok : ∃ st mv, certSigmaS1Tbl.get 697 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_697) (mv := MF 0 F (LS (SW 1304 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t936) rfl (checkSigmaMove_freeze_of rfl rfl t936_ok)

private def st_698 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F])] 0)
private def h956 : HereWit := (DF 0)
private theorem h956_ok : checkHereWit certSigmaS1Tbl st_698 0 [F] h956 = true := rfl
private def t957 : ShortTree := (PR 0 0)
private theorem t957_ok : checkShortTree certSigmaS1Tbl st_698 0 F [F,F] t957 = true := rfl
private def h959 : HereWit := (DF 0)
private theorem h959_ok : checkHereWit certSigmaS1Tbl st_698 0 [T,F] h959 = true := rfl
private def t960 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF))) (PR 0 0)) PF))) PF)
private theorem t960_ok : checkShortTree certSigmaS1Tbl st_698 0 F [F,T,F] t960 = true := rfl
private def t961 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (HS (SW 1308 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) PF) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (HS (SW 1309 1 2 0 0 [0,2,3,4,5,1,6]))) (SL (DF 0)) PF)) PF))) PF) PF)) PF)
private theorem t961_ok : checkShortTree certSigmaS1Tbl st_698 0 F [T,T,F] t961 = true := rfl
private def t958 : ShortTree := SN (some h959) t960 t961
private theorem t958_ok : checkShortTree certSigmaS1Tbl st_698 0 F [T,F] t958 = true := checkShortTree_node_of h959_ok t960_ok t961_ok
private def t955 : ShortTree := SN (some h956) t957 t958
private theorem t955_ok : checkShortTree certSigmaS1Tbl st_698 0 F [F] t955 = true := checkShortTree_node_of h956_ok t957_ok t958_ok
private def t962 : ShortTree := (PR 1 1)
private theorem t962_ok : checkShortTree certSigmaS1Tbl st_698 0 F [T] t962 = true := rfl
private def t954 : ShortTree := SN none t955 t962
private theorem t954_ok : checkShortTree certSigmaS1Tbl st_698 0 F [] t954 = true := checkShortTree_node_of rfl t955_ok t962_ok
private theorem st_698_ok : ∃ st mv, certSigmaS1Tbl.get 698 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_698) (mv := MF 0 F (LS (SW 1307 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t954) rfl (checkSigmaMove_freeze_of rfl rfl t954_ok)

private def st_699 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F] [F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F,T,F,F] [F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,T,F,F,T,F,F] [F,F,T,T,F,F,T,F])] 0)
private def t964 : ShortTree := (PL 0 0)
private theorem t964_ok : checkShortTree certSigmaS1Tbl st_699 0 T [F] t964 = true := rfl
private def h966 : HereWit := (DF 0)
private theorem h966_ok : checkHereWit certSigmaS1Tbl st_699 0 [T] h966 = true := rfl
private def h968 : HereWit := (DF 0)
private theorem h968_ok : checkHereWit certSigmaS1Tbl st_699 0 [T,F] h968 = true := rfl
private def t969 : ShortTree := (PL 0 0)
private theorem t969_ok : checkShortTree certSigmaS1Tbl st_699 0 T [T,F,F] t969 = true := rfl
private def h971 : HereWit := (DF 0)
private theorem h971_ok : checkHereWit certSigmaS1Tbl st_699 0 [T,F,T] h971 = true := rfl
private def t972 : ShortTree := PF
private theorem t972_ok : checkShortTree certSigmaS1Tbl st_699 0 T [T,F,T,F] t972 = true := rfl
private def t973 : ShortTree := (SN (some (HS (SW 1311 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (HS (SW 1312 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SL (DF 0)) PF)) PF) PF))) PF) PF)
private theorem t973_ok : checkShortTree certSigmaS1Tbl st_699 0 T [T,F,T,T] t973 = true := rfl
private def t970 : ShortTree := SN (some h971) t972 t973
private theorem t970_ok : checkShortTree certSigmaS1Tbl st_699 0 T [T,F,T] t970 = true := checkShortTree_node_of h971_ok t972_ok t973_ok
private def t967 : ShortTree := SN (some h968) t969 t970
private theorem t967_ok : checkShortTree certSigmaS1Tbl st_699 0 T [T,F] t967 = true := checkShortTree_node_of h968_ok t969_ok t970_ok
private def t974 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF))) (PL 0 0))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t974_ok : checkShortTree certSigmaS1Tbl st_699 0 T [T,T] t974 = true := rfl
private def t965 : ShortTree := SN (some h966) t967 t974
private theorem t965_ok : checkShortTree certSigmaS1Tbl st_699 0 T [T] t965 = true := checkShortTree_node_of h966_ok t967_ok t974_ok
private def t963 : ShortTree := SN none t964 t965
private theorem t963_ok : checkShortTree certSigmaS1Tbl st_699 0 T [] t963 = true := checkShortTree_node_of rfl t964_ok t965_ok
private theorem st_699_ok : ∃ st mv, certSigmaS1Tbl.get 699 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_699) (mv := MF 0 T (LS (SW 1310 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t963) rfl (checkSigmaMove_freeze_of rfl rfl t963_ok)

private def sl30 : List SigmaMove := [
  (MF 0 T (LS (SW 1313 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 0 0))) PF) PF))) (PL 0 0))))
]
private theorem sl30_ok : checkSigmaMoveSlice certSigmaS1Tbl 700 sl30 = true := rfl

private def sl31 : List SigmaMove := [
  (MF 0 T (LS (SW 1314 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) PF))) (PL 0 0))) PF) PF))) (PL 0 0))))
]
private theorem sl31_ok : checkSigmaMoveSlice certSigmaS1Tbl 701 sl31 = true := rfl

private def st_702 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F] [F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F] [F,T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F] [F,T,T,F,F,T,T,F,F,T,F])] 0)
private def t976 : ShortTree := (PR 0 0)
private theorem t976_ok : checkShortTree certSigmaS1Tbl st_702 0 F [F] t976 = true := rfl
private def h978 : HereWit := (HS (SW 1316 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h978_ok : checkHereWit certSigmaS1Tbl st_702 0 [T] h978 = true := rfl
private def h980 : HereWit := (DF 0)
private theorem h980_ok : checkHereWit certSigmaS1Tbl st_702 0 [F,T] h980 = true := rfl
private def h982 : HereWit := (DF 0)
private theorem h982_ok : checkHereWit certSigmaS1Tbl st_702 0 [F,F,T] h982 = true := rfl
private def t983 : ShortTree := PF
private theorem t983_ok : checkShortTree certSigmaS1Tbl st_702 0 F [F,F,F,T] t983 = true := rfl
private def h985 : HereWit := (DF 0)
private theorem h985_ok : checkHereWit certSigmaS1Tbl st_702 0 [T,F,F,T] h985 = true := rfl
private def t986 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SL (DF 0)))) PF) PF))) PF)
private theorem t986_ok : checkShortTree certSigmaS1Tbl st_702 0 F [F,T,F,F,T] t986 = true := rfl
private def t987 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (HS (SW 1317 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SL (DF 0)) PF) (PR 0 0))) PF) PF)) PF)
private theorem t987_ok : checkShortTree certSigmaS1Tbl st_702 0 F [T,T,F,F,T] t987 = true := rfl
private def t984 : ShortTree := SN (some h985) t986 t987
private theorem t984_ok : checkShortTree certSigmaS1Tbl st_702 0 F [T,F,F,T] t984 = true := checkShortTree_node_of h985_ok t986_ok t987_ok
private def t981 : ShortTree := SN (some h982) t983 t984
private theorem t981_ok : checkShortTree certSigmaS1Tbl st_702 0 F [F,F,T] t981 = true := checkShortTree_node_of h982_ok t983_ok t984_ok
private def t988 : ShortTree := (PR 0 0)
private theorem t988_ok : checkShortTree certSigmaS1Tbl st_702 0 F [T,F,T] t988 = true := rfl
private def t979 : ShortTree := SN (some h980) t981 t988
private theorem t979_ok : checkShortTree certSigmaS1Tbl st_702 0 F [F,T] t979 = true := checkShortTree_node_of h980_ok t981_ok t988_ok
private def t989 : ShortTree := (PR 0 0)
private theorem t989_ok : checkShortTree certSigmaS1Tbl st_702 0 F [T,T] t989 = true := rfl
private def t977 : ShortTree := SN (some h978) t979 t989
private theorem t977_ok : checkShortTree certSigmaS1Tbl st_702 0 F [T] t977 = true := checkShortTree_node_of h978_ok t979_ok t989_ok
private def t975 : ShortTree := SN none t976 t977
private theorem t975_ok : checkShortTree certSigmaS1Tbl st_702 0 F [] t975 = true := checkShortTree_node_of rfl t976_ok t977_ok
private theorem st_702_ok : ∃ st mv, certSigmaS1Tbl.get 702 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_702) (mv := MF 0 F (LS (SW 1315 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t975) rfl (checkSigmaMove_freeze_of rfl rfl t975_ok)

private def st_703 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F])] 0)
private def h992 : HereWit := (DF 0)
private theorem h992_ok : checkHereWit certSigmaS1Tbl st_703 0 [F] h992 = true := rfl
private def t993 : ShortTree := (PR 0 0)
private theorem t993_ok : checkShortTree certSigmaS1Tbl st_703 0 F [F,F] t993 = true := rfl
private def h995 : HereWit := (DF 0)
private theorem h995_ok : checkHereWit certSigmaS1Tbl st_703 0 [T,F] h995 = true := rfl
private def t996 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF))) (PR 0 0)) PF))) PF)
private theorem t996_ok : checkShortTree certSigmaS1Tbl st_703 0 F [F,T,F] t996 = true := rfl
private def t997 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (HS (SW 1319 1 2 0 0 [0,2,3,4,5,1,6]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (HS (SW 1320 1 2 0 0 [2,0,4,3,5,6,1]))))) PF) (PR 0 0))) PF) PF)) PF)
private theorem t997_ok : checkShortTree certSigmaS1Tbl st_703 0 F [T,T,F] t997 = true := rfl
private def t994 : ShortTree := SN (some h995) t996 t997
private theorem t994_ok : checkShortTree certSigmaS1Tbl st_703 0 F [T,F] t994 = true := checkShortTree_node_of h995_ok t996_ok t997_ok
private def t991 : ShortTree := SN (some h992) t993 t994
private theorem t991_ok : checkShortTree certSigmaS1Tbl st_703 0 F [F] t991 = true := checkShortTree_node_of h992_ok t993_ok t994_ok
private def t998 : ShortTree := (PR 0 0)
private theorem t998_ok : checkShortTree certSigmaS1Tbl st_703 0 F [T] t998 = true := rfl
private def t990 : ShortTree := SN none t991 t998
private theorem t990_ok : checkShortTree certSigmaS1Tbl st_703 0 F [] t990 = true := checkShortTree_node_of rfl t991_ok t998_ok
private theorem st_703_ok : ∃ st mv, certSigmaS1Tbl.get 703 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_703) (mv := MF 0 F (LS (SW 1318 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t990) rfl (checkSigmaMove_freeze_of rfl rfl t990_ok)

private def st_704 : SState := (SS [(SF [0] [] [F,T,T,F,F] [F,T,T,F]),(SF [0,0] [[F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F] [F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F] [F,T,T,F])] 0)
private def t1000 : ShortTree := (PL 0 0)
private theorem t1000_ok : checkShortTree certSigmaS1Tbl st_704 0 T [F] t1000 = true := rfl
private def h1002 : HereWit := (HS (SW 1322 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h1002_ok : checkHereWit certSigmaS1Tbl st_704 0 [T] h1002 = true := rfl
private def h1004 : HereWit := (HS (SW 1302 1 2 0 0 [0,2,3,4,5,1,6]))
private theorem h1004_ok : checkHereWit certSigmaS1Tbl st_704 0 [T,F] h1004 = true := rfl
private def h1006 : HereWit := (DF 0)
private theorem h1006_ok : checkHereWit certSigmaS1Tbl st_704 0 [T,F,F] h1006 = true := rfl
private def t1007 : ShortTree := PF
private theorem t1007_ok : checkShortTree certSigmaS1Tbl st_704 0 T [T,F,F,F] t1007 = true := rfl
private def h1009 : HereWit := (DF 1)
private theorem h1009_ok : checkHereWit certSigmaS1Tbl st_704 0 [T,F,F,T] h1009 = true := rfl
private def t1010 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) PF (SL (DF 0))) (SN (some (DF 0)) (SL (DF 0)) PF))) PF) PF)))
private theorem t1010_ok : checkShortTree certSigmaS1Tbl st_704 0 T [T,F,F,T,F] t1010 = true := rfl
private def t1011 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SL (DF 0)) (PL 0 0))) PF) PF)) PF) PF)
private theorem t1011_ok : checkShortTree certSigmaS1Tbl st_704 0 T [T,F,F,T,T] t1011 = true := rfl
private def t1008 : ShortTree := SN (some h1009) t1010 t1011
private theorem t1008_ok : checkShortTree certSigmaS1Tbl st_704 0 T [T,F,F,T] t1008 = true := checkShortTree_node_of h1009_ok t1010_ok t1011_ok
private def t1005 : ShortTree := SN (some h1006) t1007 t1008
private theorem t1005_ok : checkShortTree certSigmaS1Tbl st_704 0 T [T,F,F] t1005 = true := checkShortTree_node_of h1006_ok t1007_ok t1008_ok
private def t1012 : ShortTree := (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 1)) PF)) PF) PF))) PF) PF))
private theorem t1012_ok : checkShortTree certSigmaS1Tbl st_704 0 T [T,F,T] t1012 = true := rfl
private def t1003 : ShortTree := SN (some h1004) t1005 t1012
private theorem t1003_ok : checkShortTree certSigmaS1Tbl st_704 0 T [T,F] t1003 = true := checkShortTree_node_of h1004_ok t1005_ok t1012_ok
private def t1013 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (HS (SW 1323 1 2 0 0 [2,0,4,3,5,6,1]))) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 1)) PF))) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF) PF))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t1013_ok : checkShortTree certSigmaS1Tbl st_704 0 T [T,T] t1013 = true := rfl
private def t1001 : ShortTree := SN (some h1002) t1003 t1013
private theorem t1001_ok : checkShortTree certSigmaS1Tbl st_704 0 T [T] t1001 = true := checkShortTree_node_of h1002_ok t1003_ok t1013_ok
private def t999 : ShortTree := SN none t1000 t1001
private theorem t999_ok : checkShortTree certSigmaS1Tbl st_704 0 T [] t999 = true := checkShortTree_node_of rfl t1000_ok t1001_ok
private theorem st_704_ok : ∃ st mv, certSigmaS1Tbl.get 704 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_704) (mv := MF 0 T (LS (SW 1321 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t999) rfl (checkSigmaMove_freeze_of rfl rfl t999_ok)

theorem sigmaS1P8_ok :
    ∀ i, 606 ≤ i → i < 705 →
      ∃ st mv, certSigmaS1Tbl.get i = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 653
  · 
    by_cases h1 : i < 629
    · 
      by_cases h2 : i < 617
      · 
        by_cases h3 : i < 611
        · 
          by_cases h4 : i < 608
          · 
            by_cases h5 : i < 607
            · exact (by omega : 606 = i) ▸ st_606_ok
            · exact (by omega : 607 = i) ▸ st_607_ok
          · 
            by_cases h6 : i < 609
            · exact (by omega : 608 = i) ▸ st_608_ok
            · 
              by_cases h7 : i < 610
              · exact (by omega : 609 = i) ▸ st_609_ok
              · exact (by omega : 610 = i) ▸ st_610_ok
        · 
          by_cases h8 : i < 614
          · 
            by_cases h9 : i < 612
            · exact (by omega : 611 = i) ▸ st_611_ok
            · 
              by_cases h10 : i < 613
              · exact (by omega : 612 = i) ▸ st_612_ok
              · exact (by omega : 613 = i) ▸ st_613_ok
          · 
            by_cases h11 : i < 615
            · exact (by omega : 614 = i) ▸ st_614_ok
            · 
              by_cases h12 : i < 616
              · exact (by omega : 615 = i) ▸ st_615_ok
              · exact (by omega : 616 = i) ▸ st_616_ok
      · 
        by_cases h13 : i < 623
        · 
          by_cases h14 : i < 620
          · 
            by_cases h15 : i < 618
            · exact (by omega : 617 = i) ▸ st_617_ok
            · 
              by_cases h16 : i < 619
              · exact (by omega : 618 = i) ▸ st_618_ok
              · exact (by omega : 619 = i) ▸ st_619_ok
          · 
            by_cases h17 : i < 621
            · exact (by omega : 620 = i) ▸ st_620_ok
            · 
              by_cases h18 : i < 622
              · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 622; omega)
              · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 623; omega)
        · 
          by_cases h19 : i < 626
          · 
            by_cases h20 : i < 624
            · exact (by omega : 623 = i) ▸ st_623_ok
            · 
              by_cases h21 : i < 625
              · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 625; omega)
              · exact (by omega : 625 = i) ▸ st_625_ok
          · 
            by_cases h22 : i < 627
            · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 627; omega)
            · 
              by_cases h23 : i < 628
              · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 628; omega)
              · exact (by omega : 628 = i) ▸ st_628_ok
    · 
      by_cases h24 : i < 641
      · 
        by_cases h25 : i < 634
        · 
          by_cases h26 : i < 631
          · 
            by_cases h27 : i < 630
            · exact (by omega : 629 = i) ▸ st_629_ok
            · exact (by omega : 630 = i) ▸ st_630_ok
          · 
            by_cases h28 : i < 632
            · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 632; omega)
            · 
              by_cases h29 : i < 633
              · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 633; omega)
              · exact (by omega : 633 = i) ▸ st_633_ok
        · 
          by_cases h30 : i < 638
          · 
            by_cases h31 : i < 635
            · exact (by omega : 634 = i) ▸ st_634_ok
            · 
              by_cases h32 : i < 637
              · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 637; omega)
              · exact (by omega : 637 = i) ▸ st_637_ok
          · 
            by_cases h33 : i < 639
            · exact (by omega : 638 = i) ▸ st_638_ok
            · 
              by_cases h34 : i < 640
              · exact (by omega : 639 = i) ▸ st_639_ok
              · exact (by omega : 640 = i) ▸ st_640_ok
      · 
        by_cases h35 : i < 647
        · 
          by_cases h36 : i < 644
          · 
            by_cases h37 : i < 642
            · exact (by omega : 641 = i) ▸ st_641_ok
            · 
              by_cases h38 : i < 643
              · exact (by omega : 642 = i) ▸ st_642_ok
              · exact (by omega : 643 = i) ▸ st_643_ok
          · 
            by_cases h39 : i < 645
            · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 645; omega)
            · 
              by_cases h40 : i < 646
              · exact sigma_step_of_checkMoveSlice sl9_ok i (by omega) (by change i < 646; omega)
              · exact sigma_step_of_checkMoveSlice sl10_ok i (by omega) (by change i < 647; omega)
        · 
          by_cases h41 : i < 650
          · 
            by_cases h42 : i < 648
            · exact (by omega : 647 = i) ▸ st_647_ok
            · 
              by_cases h43 : i < 649
              · exact (by omega : 648 = i) ▸ st_648_ok
              · exact (by omega : 649 = i) ▸ st_649_ok
          · 
            by_cases h44 : i < 651
            · exact (by omega : 650 = i) ▸ st_650_ok
            · 
              by_cases h45 : i < 652
              · exact (by omega : 651 = i) ▸ st_651_ok
              · exact sigma_step_of_checkMoveSlice sl11_ok i (by omega) (by change i < 653; omega)
  · 
    by_cases h46 : i < 677
    · 
      by_cases h47 : i < 665
      · 
        by_cases h48 : i < 659
        · 
          by_cases h49 : i < 655
          · 
            by_cases h50 : i < 654
            · exact sigma_step_of_checkMoveSlice sl12_ok i (by omega) (by change i < 654; omega)
            · exact (by omega : 654 = i) ▸ st_654_ok
          · 
            by_cases h51 : i < 656
            · exact (by omega : 655 = i) ▸ st_655_ok
            · 
              by_cases h52 : i < 657
              · exact sigma_step_of_checkMoveSlice sl13_ok i (by omega) (by change i < 657; omega)
              · exact sigma_step_of_checkMoveSlice sl14_ok i (by omega) (by change i < 659; omega)
        · 
          by_cases h53 : i < 662
          · 
            by_cases h54 : i < 660
            · exact (by omega : 659 = i) ▸ st_659_ok
            · 
              by_cases h55 : i < 661
              · exact (by omega : 660 = i) ▸ st_660_ok
              · exact sigma_step_of_checkMoveSlice sl15_ok i (by omega) (by change i < 662; omega)
          · 
            by_cases h56 : i < 663
            · exact sigma_step_of_checkMoveSlice sl16_ok i (by omega) (by change i < 663; omega)
            · 
              by_cases h57 : i < 664
              · exact sigma_step_of_checkMoveSlice sl17_ok i (by omega) (by change i < 664; omega)
              · exact (by omega : 664 = i) ▸ st_664_ok
      · 
        by_cases h58 : i < 671
        · 
          by_cases h59 : i < 668
          · 
            by_cases h60 : i < 666
            · exact (by omega : 665 = i) ▸ st_665_ok
            · 
              by_cases h61 : i < 667
              · exact (by omega : 666 = i) ▸ st_666_ok
              · exact (by omega : 667 = i) ▸ st_667_ok
          · 
            by_cases h62 : i < 669
            · exact sigma_step_of_checkMoveSlice sl18_ok i (by omega) (by change i < 669; omega)
            · 
              by_cases h63 : i < 670
              · exact (by omega : 669 = i) ▸ st_669_ok
              · exact (by omega : 670 = i) ▸ st_670_ok
        · 
          by_cases h64 : i < 674
          · 
            by_cases h65 : i < 672
            · exact (by omega : 671 = i) ▸ st_671_ok
            · 
              by_cases h66 : i < 673
              · exact sigma_step_of_checkMoveSlice sl19_ok i (by omega) (by change i < 673; omega)
              · exact sigma_step_of_checkMoveSlice sl20_ok i (by omega) (by change i < 674; omega)
          · 
            by_cases h67 : i < 675
            · exact sigma_step_of_checkMoveSlice sl21_ok i (by omega) (by change i < 675; omega)
            · 
              by_cases h68 : i < 676
              · exact (by omega : 675 = i) ▸ st_675_ok
              · exact (by omega : 676 = i) ▸ st_676_ok
    · 
      by_cases h69 : i < 693
      · 
        by_cases h70 : i < 685
        · 
          by_cases h71 : i < 681
          · 
            by_cases h72 : i < 678
            · exact (by omega : 677 = i) ▸ st_677_ok
            · 
              by_cases h73 : i < 679
              · exact sigma_step_of_checkMoveSlice sl22_ok i (by omega) (by change i < 679; omega)
              · exact sigma_step_of_checkMoveSlice sl23_ok i (by omega) (by change i < 681; omega)
          · 
            by_cases h74 : i < 682
            · exact sigma_step_of_checkMoveSlice sl24_ok i (by omega) (by change i < 682; omega)
            · 
              by_cases h75 : i < 683
              · exact (by omega : 682 = i) ▸ st_682_ok
              · exact sigma_step_of_checkMoveSlice sl25_ok i (by omega) (by change i < 685; omega)
        · 
          by_cases h76 : i < 690
          · 
            by_cases h77 : i < 686
            · exact (by omega : 685 = i) ▸ st_685_ok
            · 
              by_cases h78 : i < 687
              · exact (by omega : 686 = i) ▸ st_686_ok
              · exact sigma_step_of_checkMoveSlice sl26_ok i (by omega) (by change i < 690; omega)
          · 
            by_cases h79 : i < 691
            · exact (by omega : 690 = i) ▸ st_690_ok
            · 
              by_cases h80 : i < 692
              · exact (by omega : 691 = i) ▸ st_691_ok
              · exact sigma_step_of_checkMoveSlice sl27_ok i (by omega) (by change i < 693; omega)
      · 
        by_cases h81 : i < 699
        · 
          by_cases h82 : i < 696
          · 
            by_cases h83 : i < 694
            · exact sigma_step_of_checkMoveSlice sl28_ok i (by omega) (by change i < 694; omega)
            · 
              by_cases h84 : i < 695
              · exact sigma_step_of_checkMoveSlice sl29_ok i (by omega) (by change i < 695; omega)
              · exact (by omega : 695 = i) ▸ st_695_ok
          · 
            by_cases h85 : i < 697
            · exact (by omega : 696 = i) ▸ st_696_ok
            · 
              by_cases h86 : i < 698
              · exact (by omega : 697 = i) ▸ st_697_ok
              · exact (by omega : 698 = i) ▸ st_698_ok
        · 
          by_cases h87 : i < 702
          · 
            by_cases h88 : i < 700
            · exact (by omega : 699 = i) ▸ st_699_ok
            · 
              by_cases h89 : i < 701
              · exact sigma_step_of_checkMoveSlice sl30_ok i (by omega) (by change i < 701; omega)
              · exact sigma_step_of_checkMoveSlice sl31_ok i (by omega) (by change i < 702; omega)
          · 
            by_cases h90 : i < 703
            · exact (by omega : 702 = i) ▸ st_702_ok
            · 
              by_cases h91 : i < 704
              · exact (by omega : 703 = i) ▸ st_703_ok
              · exact (by omega : 704 = i) ▸ st_704_ok

end SigmaS1P8

end XYXAvoid
