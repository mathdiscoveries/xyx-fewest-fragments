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
# Pure-Kernel `W_sigma` Verification Part 16 for `S1` (states 1603..1734)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS1P16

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

private def st_1603 : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,3,0] [[F],[F]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,3,1] [[F],[F]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,3,2] [[F],[F]] [] [F])] 3)
private def h2 : HereWit := (DF 1)
private theorem h2_ok : checkHereWit certSigmaS1Tbl st_1603 2 [F] h2 = true := rfl
private def t3 : ShortTree := (PR 1 2)
private theorem t3_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [F,F] t3 = true := rfl
private def h5 : HereWit := (HS (SW 898 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h5_ok : checkHereWit certSigmaS1Tbl st_1603 2 [T,F] h5 = true := rfl
private def h7 : HereWit := (HS (SW 899 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h7_ok : checkHereWit certSigmaS1Tbl st_1603 2 [F,T,F] h7 = true := rfl
private def h9 : HereWit := (DF 1)
private theorem h9_ok : checkHereWit certSigmaS1Tbl st_1603 2 [F,F,T,F] h9 = true := rfl
private def t10 : ShortTree := PF
private theorem t10_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [F,F,F,T,F] t10 = true := rfl
private def h12 : HereWit := (DF 1)
private theorem h12_ok : checkHereWit certSigmaS1Tbl st_1603 2 [T,F,F,T,F] h12 = true := rfl
private def t13 : ShortTree := (PR 1 2)
private theorem t13_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [F,T,F,F,T,F] t13 = true := rfl
private def t14 : ShortTree := (SN (some (HS (SW 900 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 901 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (DF 1)) PF (SN (some (HS (SW 902 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 903 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (DF 1)) PF (SL (DF 1))) PF) (SN (some (HS (SW 904 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (DF 1)) PF (SL (HS (SW 905 0 1 3 0 [6,1,0,2,7,3,4,5,8])))) PF))) (PR 1 2)) PF)
private theorem t14_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [T,T,F,F,T,F] t14 = true := rfl
private def t11 : ShortTree := SN (some h12) t13 t14
private theorem t11_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [T,F,F,T,F] t11 = true := checkShortTree_node_of h12_ok t13_ok t14_ok
private def t8 : ShortTree := SN (some h9) t10 t11
private theorem t8_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [F,F,T,F] t8 = true := checkShortTree_node_of h9_ok t10_ok t11_ok
private def t15 : ShortTree := PF
private theorem t15_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [T,F,T,F] t15 = true := rfl
private def t6 : ShortTree := SN (some h7) t8 t15
private theorem t6_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [F,T,F] t6 = true := checkShortTree_node_of h7_ok t8_ok t15_ok
private def h17 : HereWit := (HS (SW 906 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h17_ok : checkHereWit certSigmaS1Tbl st_1603 2 [T,T,F] h17 = true := rfl
private def h19 : HereWit := (HS (SW 907 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h19_ok : checkHereWit certSigmaS1Tbl st_1603 2 [F,T,T,F] h19 = true := rfl
private def h21 : HereWit := (DF 1)
private theorem h21_ok : checkHereWit certSigmaS1Tbl st_1603 2 [F,F,T,T,F] h21 = true := rfl
private def t22 : ShortTree := PF
private theorem t22_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [F,F,F,T,T,F] t22 = true := rfl
private def h24 : HereWit := (HS (SW 908 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h24_ok : checkHereWit certSigmaS1Tbl st_1603 2 [T,F,F,T,T,F] h24 = true := rfl
private def t25 : ShortTree := (SN (some (HS (SW 909 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (DF 1)) PF (SN (some (DF 1)) PF (SN (some (HS (SW 910 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 911 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SL (DF 1)) PF) PF))) PF)
private theorem t25_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [F,T,F,F,T,T,F] t25 = true := rfl
private def t26 : ShortTree := (SN (some (HS (SW 912 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (DF 1)) PF (SN (some (HS (SW 913 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 914 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (DF 1)) PF (SL (HS (SW 915 0 1 3 0 [6,1,0,2,7,3,4,5,8])))) PF) PF)) PF)
private theorem t26_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [T,T,F,F,T,T,F] t26 = true := rfl
private def t23 : ShortTree := SN (some h24) t25 t26
private theorem t23_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [T,F,F,T,T,F] t23 = true := checkShortTree_node_of h24_ok t25_ok t26_ok
private def t20 : ShortTree := SN (some h21) t22 t23
private theorem t20_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [F,F,T,T,F] t20 = true := checkShortTree_node_of h21_ok t22_ok t23_ok
private def h28 : HereWit := (HS (SW 916 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h28_ok : checkHereWit certSigmaS1Tbl st_1603 2 [T,F,T,T,F] h28 = true := rfl
private def h30 : HereWit := (HS (SW 917 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h30_ok : checkHereWit certSigmaS1Tbl st_1603 2 [F,T,F,T,T,F] h30 = true := rfl
private def t31 : ShortTree := (SN (some (DF 1)) PF (SN (some (HS (SW 918 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 919 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (DF 1)) PF (SN (some (DF 1)) PF (SL (HS (SW 920 0 1 3 0 [6,1,0,2,7,3,4,5,8]))))) PF) (SN (some (HS (SW 921 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (DF 1)) PF (SN (some (HS (SW 922 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SL (HS (SW 923 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF)) PF)))
private theorem t31_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [F,F,T,F,T,T,F] t31 = true := rfl
private def t32 : ShortTree := PF
private theorem t32_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [T,F,T,F,T,T,F] t32 = true := rfl
private def t29 : ShortTree := SN (some h30) t31 t32
private theorem t29_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [F,T,F,T,T,F] t29 = true := checkShortTree_node_of h30_ok t31_ok t32_ok
private def t33 : ShortTree := PF
private theorem t33_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [T,T,F,T,T,F] t33 = true := rfl
private def t27 : ShortTree := SN (some h28) t29 t33
private theorem t27_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [T,F,T,T,F] t27 = true := checkShortTree_node_of h28_ok t29_ok t33_ok
private def t18 : ShortTree := SN (some h19) t20 t27
private theorem t18_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [F,T,T,F] t18 = true := checkShortTree_node_of h19_ok t20_ok t27_ok
private def t34 : ShortTree := PF
private theorem t34_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [T,T,T,F] t34 = true := rfl
private def t16 : ShortTree := SN (some h17) t18 t34
private theorem t16_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [T,T,F] t16 = true := checkShortTree_node_of h17_ok t18_ok t34_ok
private def t4 : ShortTree := SN (some h5) t6 t16
private theorem t4_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [T,F] t4 = true := checkShortTree_node_of h5_ok t6_ok t16_ok
private def t1 : ShortTree := SN (some h2) t3 t4
private theorem t1_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [F] t1 = true := checkShortTree_node_of h2_ok t3_ok t4_ok
private def h36 : HereWit := (HS (SW 924 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h36_ok : checkHereWit certSigmaS1Tbl st_1603 2 [T] h36 = true := rfl
private def h38 : HereWit := (HS (SW 925 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h38_ok : checkHereWit certSigmaS1Tbl st_1603 2 [F,T] h38 = true := rfl
private def h40 : HereWit := (DF 1)
private theorem h40_ok : checkHereWit certSigmaS1Tbl st_1603 2 [F,F,T] h40 = true := rfl
private def t41 : ShortTree := PF
private theorem t41_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [F,F,F,T] t41 = true := rfl
private def h43 : HereWit := (HS (SW 926 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h43_ok : checkHereWit certSigmaS1Tbl st_1603 2 [T,F,F,T] h43 = true := rfl
private def t44 : ShortTree := (SN (some (HS (SW 927 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (DF 1)) PF (SN (some (DF 1)) PF (SN (some (HS (SW 928 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 929 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (DF 1)) PF (SN (some (HS (SW 930 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SL (HS (SW 931 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SL (HS (SW 932 0 1 3 0 [6,1,0,2,7,3,4,5,8]))))) PF) PF))) PF)
private theorem t44_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [F,T,F,F,T] t44 = true := rfl
private def h46 : HereWit := (HS (SW 933 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h46_ok : checkHereWit certSigmaS1Tbl st_1603 2 [T,T,F,F,T] h46 = true := rfl
private def h48 : HereWit := (HS (SW 934 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h48_ok : checkHereWit certSigmaS1Tbl st_1603 2 [F,T,T,F,F,T] h48 = true := rfl
private def t49 : ShortTree := (SN (some (DF 1)) PF (SN (some (HS (SW 935 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 936 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (DF 1)) PF (SN (some (DF 1)) PF (SL (HS (SW 937 0 1 3 0 [6,1,0,2,7,3,4,5,8]))))) PF) (SN (some (HS (SW 938 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (DF 1)) PF (SN (some (HS (SW 939 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SL (HS (SW 940 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF)) PF)))
private theorem t49_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [F,F,T,T,F,F,T] t49 = true := rfl
private def t50 : ShortTree := (SN (some (HS (SW 941 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 942 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (DF 1)) PF (SN (some (HS (SW 943 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 944 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SL (DF 1)) PF) (PR 1 2))) PF) PF)
private theorem t50_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [T,F,T,T,F,F,T] t50 = true := rfl
private def t47 : ShortTree := SN (some h48) t49 t50
private theorem t47_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [F,T,T,F,F,T] t47 = true := checkShortTree_node_of h48_ok t49_ok t50_ok
private def t51 : ShortTree := PF
private theorem t51_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [T,T,T,F,F,T] t51 = true := rfl
private def t45 : ShortTree := SN (some h46) t47 t51
private theorem t45_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [T,T,F,F,T] t45 = true := checkShortTree_node_of h46_ok t47_ok t51_ok
private def t42 : ShortTree := SN (some h43) t44 t45
private theorem t42_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [T,F,F,T] t42 = true := checkShortTree_node_of h43_ok t44_ok t45_ok
private def t39 : ShortTree := SN (some h40) t41 t42
private theorem t39_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [F,F,T] t39 = true := checkShortTree_node_of h40_ok t41_ok t42_ok
private def t52 : ShortTree := (PR 1 2)
private theorem t52_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [T,F,T] t52 = true := rfl
private def t37 : ShortTree := SN (some h38) t39 t52
private theorem t37_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [F,T] t37 = true := checkShortTree_node_of h38_ok t39_ok t52_ok
private def h54 : HereWit := (HS (SW 945 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h54_ok : checkHereWit certSigmaS1Tbl st_1603 2 [T,T] h54 = true := rfl
private def h56 : HereWit := (HS (SW 946 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h56_ok : checkHereWit certSigmaS1Tbl st_1603 2 [F,T,T] h56 = true := rfl
private def h58 : HereWit := (DF 1)
private theorem h58_ok : checkHereWit certSigmaS1Tbl st_1603 2 [F,F,T,T] h58 = true := rfl
private def t59 : ShortTree := PF
private theorem t59_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [F,F,F,T,T] t59 = true := rfl
private def h61 : HereWit := (HS (SW 947 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h61_ok : checkHereWit certSigmaS1Tbl st_1603 2 [T,F,F,T,T] h61 = true := rfl
private def t62 : ShortTree := (SN (some (HS (SW 948 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (DF 1)) PF (SN (some (DF 1)) PF (SN (some (HS (SW 949 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 950 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (DF 1)) PF (SL (DF 1))) PF) PF))) PF)
private theorem t62_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [F,T,F,F,T,T] t62 = true := rfl
private def t63 : ShortTree := (SN (some (HS (SW 951 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (DF 1)) PF (SN (some (HS (SW 952 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 953 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (DF 1)) PF (SN (some (HS (SW 954 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SL (HS (SW 955 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SL (HS (SW 956 0 1 3 0 [6,1,0,2,7,3,4,5,8]))))) PF) PF)) PF)
private theorem t63_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [T,T,F,F,T,T] t63 = true := rfl
private def t60 : ShortTree := SN (some h61) t62 t63
private theorem t60_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [T,F,F,T,T] t60 = true := checkShortTree_node_of h61_ok t62_ok t63_ok
private def t57 : ShortTree := SN (some h58) t59 t60
private theorem t57_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [F,F,T,T] t57 = true := checkShortTree_node_of h58_ok t59_ok t60_ok
private def h65 : HereWit := (HS (SW 957 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h65_ok : checkHereWit certSigmaS1Tbl st_1603 2 [T,F,T,T] h65 = true := rfl
private def h67 : HereWit := (HS (SW 958 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h67_ok : checkHereWit certSigmaS1Tbl st_1603 2 [F,T,F,T,T] h67 = true := rfl
private def h69 : HereWit := (DF 1)
private theorem h69_ok : checkHereWit certSigmaS1Tbl st_1603 2 [F,F,T,F,T,T] h69 = true := rfl
private def t70 : ShortTree := PF
private theorem t70_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [F,F,F,T,F,T,T] t70 = true := rfl
private def h72 : HereWit := (HS (SW 959 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h72_ok : checkHereWit certSigmaS1Tbl st_1603 2 [T,F,F,T,F,T,T] h72 = true := rfl
private def t73 : ShortTree := (SN (some (HS (SW 960 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (DF 1)) PF (SN (some (DF 1)) PF (SN (some (HS (SW 961 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SL (HS (SW 962 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF))) PF)
private theorem t73_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [F,T,F,F,T,F,T,T] t73 = true := rfl
private def t74 : ShortTree := (SN (some (HS (SW 963 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (DF 1)) PF (SN (some (HS (SW 964 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 965 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SL (DF 1)) PF) PF)) PF)
private theorem t74_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [T,T,F,F,T,F,T,T] t74 = true := rfl
private def t71 : ShortTree := SN (some h72) t73 t74
private theorem t71_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [T,F,F,T,F,T,T] t71 = true := checkShortTree_node_of h72_ok t73_ok t74_ok
private def t68 : ShortTree := SN (some h69) t70 t71
private theorem t68_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [F,F,T,F,T,T] t68 = true := checkShortTree_node_of h69_ok t70_ok t71_ok
private def t75 : ShortTree := PF
private theorem t75_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [T,F,T,F,T,T] t75 = true := rfl
private def t66 : ShortTree := SN (some h67) t68 t75
private theorem t66_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [F,T,F,T,T] t66 = true := checkShortTree_node_of h67_ok t68_ok t75_ok
private def t76 : ShortTree := PF
private theorem t76_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [T,T,F,T,T] t76 = true := rfl
private def t64 : ShortTree := SN (some h65) t66 t76
private theorem t64_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [T,F,T,T] t64 = true := checkShortTree_node_of h65_ok t66_ok t76_ok
private def t55 : ShortTree := SN (some h56) t57 t64
private theorem t55_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [F,T,T] t55 = true := checkShortTree_node_of h56_ok t57_ok t64_ok
private def t77 : ShortTree := PF
private theorem t77_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [T,T,T] t77 = true := rfl
private def t53 : ShortTree := SN (some h54) t55 t77
private theorem t53_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [T,T] t53 = true := checkShortTree_node_of h54_ok t55_ok t77_ok
private def t35 : ShortTree := SN (some h36) t37 t53
private theorem t35_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [T] t35 = true := checkShortTree_node_of h36_ok t37_ok t53_ok
private def t0 : ShortTree := SN none t1 t35
private theorem t0_ok : checkShortTree certSigmaS1Tbl st_1603 2 F [] t0 = true := checkShortTree_node_of rfl t1_ok t35_ok
private theorem st_1603_ok : ∃ st mv, certSigmaS1Tbl.get 1603 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1603) (mv := MF 2 F (LS (SW 2037 0 1 2 3 [0,1,2,3,4,5,6,7,8])) t0) rfl (checkSigmaMove_freeze_of rfl rfl t0_ok)

private def st_1604 : SState := (SS [(SF [0] [] [T,F,F] [F,T,F,F]),(SF [0,0] [[F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F] [F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F] [F,T,F,F])] 1)
private def h80 : HereWit := (DF 2)
private theorem h80_ok : checkHereWit certSigmaS1Tbl st_1604 1 [F] h80 = true := rfl
private def t81 : ShortTree := (PR 2 2)
private theorem t81_ok : checkShortTree certSigmaS1Tbl st_1604 1 F [F,F] t81 = true := rfl
private def h83 : HereWit := (DF 4)
private theorem h83_ok : checkHereWit certSigmaS1Tbl st_1604 1 [T,F] h83 = true := rfl
private def t84 : ShortTree := (PR 4 0)
private theorem t84_ok : checkShortTree certSigmaS1Tbl st_1604 1 F [F,T,F] t84 = true := rfl
private def h86 : HereWit := (HS (SW 1605 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h86_ok : checkHereWit certSigmaS1Tbl st_1604 1 [T,T,F] h86 = true := rfl
private def t87 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 4)) (SL (DF 2)) PF) PF))) PF) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (HS (SW 1606 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 6))) PF) PF)) PF))) (PR 4 0))
private theorem t87_ok : checkShortTree certSigmaS1Tbl st_1604 1 F [F,T,T,F] t87 = true := rfl
private def t88 : ShortTree := PF
private theorem t88_ok : checkShortTree certSigmaS1Tbl st_1604 1 F [T,T,T,F] t88 = true := rfl
private def t85 : ShortTree := SN (some h86) t87 t88
private theorem t85_ok : checkShortTree certSigmaS1Tbl st_1604 1 F [T,T,F] t85 = true := checkShortTree_node_of h86_ok t87_ok t88_ok
private def t82 : ShortTree := SN (some h83) t84 t85
private theorem t82_ok : checkShortTree certSigmaS1Tbl st_1604 1 F [T,F] t82 = true := checkShortTree_node_of h83_ok t84_ok t85_ok
private def t79 : ShortTree := SN (some h80) t81 t82
private theorem t79_ok : checkShortTree certSigmaS1Tbl st_1604 1 F [F] t79 = true := checkShortTree_node_of h80_ok t81_ok t82_ok
private def t89 : ShortTree := (PR 4 0)
private theorem t89_ok : checkShortTree certSigmaS1Tbl st_1604 1 F [T] t89 = true := rfl
private def t78 : ShortTree := SN none t79 t89
private theorem t78_ok : checkShortTree certSigmaS1Tbl st_1604 1 F [] t78 = true := checkShortTree_node_of rfl t79_ok t89_ok
private theorem st_1604_ok : ∃ st mv, certSigmaS1Tbl.get 1604 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1604) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 1 [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DG 6 0),(DR 4)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])) t78) rfl (checkSigmaMove_freeze_of rfl rfl t78_ok)

private def sl0 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0)])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0))),
  (MF 0 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0)])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 2 1) (PL 1 0)) (PL 1 0))))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS1Tbl 1605 sl0 = true := rfl

private def st_1607 : SState := (SS [(SF [0] [] [F,T,F,F] [F,F,T,F,F]),(SF [0,0] [[F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,F] [F,F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,F] [F,F,T,F,F])] 1)
private def t91 : ShortTree := (PR 4 0)
private theorem t91_ok : checkShortTree certSigmaS1Tbl st_1607 1 F [F] t91 = true := rfl
private def h93 : HereWit := (DF 4)
private theorem h93_ok : checkHereWit certSigmaS1Tbl st_1607 1 [T] h93 = true := rfl
private def t94 : ShortTree := (PR 4 0)
private theorem t94_ok : checkShortTree certSigmaS1Tbl st_1607 1 F [F,T] t94 = true := rfl
private def h96 : HereWit := (HS (SW 1608 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h96_ok : checkHereWit certSigmaS1Tbl st_1607 1 [T,T] h96 = true := rfl
private def h98 : HereWit := (DF 4)
private theorem h98_ok : checkHereWit certSigmaS1Tbl st_1607 1 [F,T,T] h98 = true := rfl
private def h100 : HereWit := (DF 2)
private theorem h100_ok : checkHereWit certSigmaS1Tbl st_1607 1 [F,F,T,T] h100 = true := rfl
private def t101 : ShortTree := PF
private theorem t101_ok : checkShortTree certSigmaS1Tbl st_1607 1 F [F,F,F,T,T] t101 = true := rfl
private def h103 : HereWit := (DF 4)
private theorem h103_ok : checkHereWit certSigmaS1Tbl st_1607 1 [T,F,F,T,T] h103 = true := rfl
private def t104 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 2))) PF) PF))) PF)
private theorem t104_ok : checkShortTree certSigmaS1Tbl st_1607 1 F [F,T,F,F,T,T] t104 = true := rfl
private def t105 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (HS (SW 1609 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF)) PF)
private theorem t105_ok : checkShortTree certSigmaS1Tbl st_1607 1 F [T,T,F,F,T,T] t105 = true := rfl
private def t102 : ShortTree := SN (some h103) t104 t105
private theorem t102_ok : checkShortTree certSigmaS1Tbl st_1607 1 F [T,F,F,T,T] t102 = true := checkShortTree_node_of h103_ok t104_ok t105_ok
private def t99 : ShortTree := SN (some h100) t101 t102
private theorem t99_ok : checkShortTree certSigmaS1Tbl st_1607 1 F [F,F,T,T] t99 = true := checkShortTree_node_of h100_ok t101_ok t102_ok
private def t106 : ShortTree := (PR 4 0)
private theorem t106_ok : checkShortTree certSigmaS1Tbl st_1607 1 F [T,F,T,T] t106 = true := rfl
private def t97 : ShortTree := SN (some h98) t99 t106
private theorem t97_ok : checkShortTree certSigmaS1Tbl st_1607 1 F [F,T,T] t97 = true := checkShortTree_node_of h98_ok t99_ok t106_ok
private def t107 : ShortTree := PF
private theorem t107_ok : checkShortTree certSigmaS1Tbl st_1607 1 F [T,T,T] t107 = true := rfl
private def t95 : ShortTree := SN (some h96) t97 t107
private theorem t95_ok : checkShortTree certSigmaS1Tbl st_1607 1 F [T,T] t95 = true := checkShortTree_node_of h96_ok t97_ok t107_ok
private def t92 : ShortTree := SN (some h93) t94 t95
private theorem t92_ok : checkShortTree certSigmaS1Tbl st_1607 1 F [T] t92 = true := checkShortTree_node_of h93_ok t94_ok t95_ok
private def t90 : ShortTree := SN none t91 t92
private theorem t90_ok : checkShortTree certSigmaS1Tbl st_1607 1 F [] t90 = true := checkShortTree_node_of rfl t91_ok t92_ok
private theorem st_1607_ok : ∃ st mv, certSigmaS1Tbl.get 1607 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1607) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0)])) t90) rfl (checkSigmaMove_freeze_of rfl rfl t90_ok)

private def sl1 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS1Tbl 1608 sl1 = true := rfl

private def st_1610 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F])] 1)
private def h110 : HereWit := (DF 2)
private theorem h110_ok : checkHereWit certSigmaS1Tbl st_1610 1 [F] h110 = true := rfl
private def t111 : ShortTree := (PR 2 2)
private theorem t111_ok : checkShortTree certSigmaS1Tbl st_1610 1 F [F,F] t111 = true := rfl
private def h113 : HereWit := (DF 4)
private theorem h113_ok : checkHereWit certSigmaS1Tbl st_1610 1 [T,F] h113 = true := rfl
private def t114 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 6))) PF))) (PR 2 2)) PF))) PF)
private theorem t114_ok : checkShortTree certSigmaS1Tbl st_1610 1 F [F,T,F] t114 = true := rfl
private def t115 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (HS (SW 1611 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (DF 4)))) PF) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (HS (SW 1612 0 2 0 0 [4,0,2,1,3,5,6]))) (SL (DF 4)) PF)) PF))) PF) PF)) PF)
private theorem t115_ok : checkShortTree certSigmaS1Tbl st_1610 1 F [T,T,F] t115 = true := rfl
private def t112 : ShortTree := SN (some h113) t114 t115
private theorem t112_ok : checkShortTree certSigmaS1Tbl st_1610 1 F [T,F] t112 = true := checkShortTree_node_of h113_ok t114_ok t115_ok
private def t109 : ShortTree := SN (some h110) t111 t112
private theorem t109_ok : checkShortTree certSigmaS1Tbl st_1610 1 F [F] t109 = true := checkShortTree_node_of h110_ok t111_ok t112_ok
private def t116 : ShortTree := (PR 4 0)
private theorem t116_ok : checkShortTree certSigmaS1Tbl st_1610 1 F [T] t116 = true := rfl
private def t108 : ShortTree := SN none t109 t116
private theorem t108_ok : checkShortTree certSigmaS1Tbl st_1610 1 F [] t108 = true := checkShortTree_node_of rfl t109_ok t116_ok
private theorem st_1610_ok : ∃ st mv, certSigmaS1Tbl.get 1610 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1610) (mv := MF 1 F (LS (SW 2038 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t108) rfl (checkSigmaMove_freeze_of rfl rfl t108_ok)

private def st_1611 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F] [F,T,T,F,F,T,F,F])] 0)
private def h119 : HereWit := (DF 0)
private theorem h119_ok : checkHereWit certSigmaS1Tbl st_1611 0 [F] h119 = true := rfl
private def t120 : ShortTree := (PR 0 0)
private theorem t120_ok : checkShortTree certSigmaS1Tbl st_1611 0 F [F,F] t120 = true := rfl
private def h122 : HereWit := (DF 0)
private theorem h122_ok : checkHereWit certSigmaS1Tbl st_1611 0 [T,F] h122 = true := rfl
private def t123 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 3))) PF))) (PR 0 0)) PF))) PF)
private theorem t123_ok : checkShortTree certSigmaS1Tbl st_1611 0 F [F,T,F] t123 = true := rfl
private def t124 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 1)))) PF) (PR 0 0))) PF) PF)) PF)
private theorem t124_ok : checkShortTree certSigmaS1Tbl st_1611 0 F [T,T,F] t124 = true := rfl
private def t121 : ShortTree := SN (some h122) t123 t124
private theorem t121_ok : checkShortTree certSigmaS1Tbl st_1611 0 F [T,F] t121 = true := checkShortTree_node_of h122_ok t123_ok t124_ok
private def t118 : ShortTree := SN (some h119) t120 t121
private theorem t118_ok : checkShortTree certSigmaS1Tbl st_1611 0 F [F] t118 = true := checkShortTree_node_of h119_ok t120_ok t121_ok
private def t125 : ShortTree := (PR 0 0)
private theorem t125_ok : checkShortTree certSigmaS1Tbl st_1611 0 F [T] t125 = true := rfl
private def t117 : ShortTree := SN none t118 t125
private theorem t117_ok : checkShortTree certSigmaS1Tbl st_1611 0 F [] t117 = true := checkShortTree_node_of rfl t118_ok t125_ok
private theorem st_1611_ok : ∃ st mv, certSigmaS1Tbl.get 1611 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1611) (mv := MF 0 F (LS (SW 2039 0 1 0 0 [0,1,2,3,4,5,6])) t117) rfl (checkSigmaMove_freeze_of rfl rfl t117_ok)

private def sl2 : List SigmaMove := [
  (MF 0 T (LS (SW 2040 0 1 0 0 [0,1,2,3,4,5,6])) (SN none (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF))) (PL 1 0))) (PL 0 0)) (PL 0 0))) PF) PF))))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS1Tbl 1612 sl2 = true := rfl

private def st_1613 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F] [F,F,T,T,F,F,T,F,F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F,F] [F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,T,F,F,T,F,F] [F,F,T,T,F,F,T,F,F])] 1)
private def t127 : ShortTree := (PL 4 0)
private theorem t127_ok : checkShortTree certSigmaS1Tbl st_1613 1 T [F] t127 = true := rfl
private def h129 : HereWit := (DF 4)
private theorem h129_ok : checkHereWit certSigmaS1Tbl st_1613 1 [T] h129 = true := rfl
private def h131 : HereWit := (DF 4)
private theorem h131_ok : checkHereWit certSigmaS1Tbl st_1613 1 [T,F] h131 = true := rfl
private def t132 : ShortTree := (PL 4 0)
private theorem t132_ok : checkShortTree certSigmaS1Tbl st_1613 1 T [T,F,F] t132 = true := rfl
private def h134 : HereWit := (DF 2)
private theorem h134_ok : checkHereWit certSigmaS1Tbl st_1613 1 [T,F,T] h134 = true := rfl
private def t135 : ShortTree := PF
private theorem t135_ok : checkShortTree certSigmaS1Tbl st_1613 1 T [T,F,T,F] t135 = true := rfl
private def t136 : ShortTree := (SN (some (HS (SW 1614 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (HS (SW 1615 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SL (DF 2)) PF) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 6)) (SL (DF 4)) PF)) PF) PF))) PF) PF)
private theorem t136_ok : checkShortTree certSigmaS1Tbl st_1613 1 T [T,F,T,T] t136 = true := rfl
private def t133 : ShortTree := SN (some h134) t135 t136
private theorem t133_ok : checkShortTree certSigmaS1Tbl st_1613 1 T [T,F,T] t133 = true := checkShortTree_node_of h134_ok t135_ok t136_ok
private def t130 : ShortTree := SN (some h131) t132 t133
private theorem t130_ok : checkShortTree certSigmaS1Tbl st_1613 1 T [T,F] t130 = true := checkShortTree_node_of h131_ok t132_ok t133_ok
private def t137 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 4)) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) PF) PF)
private theorem t137_ok : checkShortTree certSigmaS1Tbl st_1613 1 T [T,T] t137 = true := rfl
private def t128 : ShortTree := SN (some h129) t130 t137
private theorem t128_ok : checkShortTree certSigmaS1Tbl st_1613 1 T [T] t128 = true := checkShortTree_node_of h129_ok t130_ok t137_ok
private def t126 : ShortTree := SN none t127 t128
private theorem t126_ok : checkShortTree certSigmaS1Tbl st_1613 1 T [] t126 = true := checkShortTree_node_of rfl t127_ok t128_ok
private theorem st_1613_ok : ∃ st mv, certSigmaS1Tbl.get 1613 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1613) (mv := MF 1 T (LD (BP 0 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t126) rfl (checkSigmaMove_freeze_of rfl rfl t126_ok)

private def sl3 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS1Tbl 1614 sl3 = true := rfl

private def st_1616 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F] [F,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F] [F,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F] [F,T,F,F,T,T,F,F,T,F,F])] 1)
private def t138 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) PF))) (PL 6 1))) PF) PF))) (PL 6 1)))
private theorem t138_ok : checkShortTree certSigmaS1Tbl st_1616 1 T [] t138 = true := rfl
private theorem st_1616_ok : ∃ st mv, certSigmaS1Tbl.get 1616 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1616) (mv := MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])) t138) rfl (checkSigmaMove_freeze_of rfl rfl t138_ok)

private def st_1617 : SState := (SS [(SF [0] [] [F,T,F,F,T,T,F,F,T,F,F] [F,F,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[F,F,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,F,T,T,F,F,T,F,F] [F,F,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,F,T,T,F,F,T,F,F] [F,F,T,F,F,T,T,F,F,T,F,F])] 1)
private def t139 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) PF))) (PL 4 0))) PF) PF))) (PL 4 0)))
private theorem t139_ok : checkShortTree certSigmaS1Tbl st_1617 1 T [] t139 = true := rfl
private theorem st_1617_ok : ∃ st mv, certSigmaS1Tbl.get 1617 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1617) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0)])) t139) rfl (checkSigmaMove_freeze_of rfl rfl t139_ok)

private def st_1618 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F] [F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F] [F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,T,F,F,T,F,F] [F,T,T,F,F,T,T,F,F,T,F,F])] 1)
private def t141 : ShortTree := (PR 4 0)
private theorem t141_ok : checkShortTree certSigmaS1Tbl st_1618 1 F [F] t141 = true := rfl
private def h143 : HereWit := (HS (SW 1619 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h143_ok : checkHereWit certSigmaS1Tbl st_1618 1 [T] h143 = true := rfl
private def h145 : HereWit := (DF 4)
private theorem h145_ok : checkHereWit certSigmaS1Tbl st_1618 1 [F,T] h145 = true := rfl
private def h147 : HereWit := (DF 2)
private theorem h147_ok : checkHereWit certSigmaS1Tbl st_1618 1 [F,F,T] h147 = true := rfl
private def t148 : ShortTree := PF
private theorem t148_ok : checkShortTree certSigmaS1Tbl st_1618 1 F [F,F,F,T] t148 = true := rfl
private def h150 : HereWit := (DF 4)
private theorem h150_ok : checkHereWit certSigmaS1Tbl st_1618 1 [T,F,F,T] h150 = true := rfl
private def t151 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SL (DF 4)))) PF) PF))) PF)
private theorem t151_ok : checkShortTree certSigmaS1Tbl st_1618 1 F [F,T,F,F,T] t151 = true := rfl
private def t152 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (HS (SW 1620 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) (PR 2 2))) PF) PF)) PF)
private theorem t152_ok : checkShortTree certSigmaS1Tbl st_1618 1 F [T,T,F,F,T] t152 = true := rfl
private def t149 : ShortTree := SN (some h150) t151 t152
private theorem t149_ok : checkShortTree certSigmaS1Tbl st_1618 1 F [T,F,F,T] t149 = true := checkShortTree_node_of h150_ok t151_ok t152_ok
private def t146 : ShortTree := SN (some h147) t148 t149
private theorem t146_ok : checkShortTree certSigmaS1Tbl st_1618 1 F [F,F,T] t146 = true := checkShortTree_node_of h147_ok t148_ok t149_ok
private def t153 : ShortTree := (PR 2 2)
private theorem t153_ok : checkShortTree certSigmaS1Tbl st_1618 1 F [T,F,T] t153 = true := rfl
private def t144 : ShortTree := SN (some h145) t146 t153
private theorem t144_ok : checkShortTree certSigmaS1Tbl st_1618 1 F [F,T] t144 = true := checkShortTree_node_of h145_ok t146_ok t153_ok
private def t154 : ShortTree := (PR 4 0)
private theorem t154_ok : checkShortTree certSigmaS1Tbl st_1618 1 F [T,T] t154 = true := rfl
private def t142 : ShortTree := SN (some h143) t144 t154
private theorem t142_ok : checkShortTree certSigmaS1Tbl st_1618 1 F [T] t142 = true := checkShortTree_node_of h143_ok t144_ok t154_ok
private def t140 : ShortTree := SN none t141 t142
private theorem t140_ok : checkShortTree certSigmaS1Tbl st_1618 1 F [] t140 = true := checkShortTree_node_of rfl t141_ok t142_ok
private theorem st_1618_ok : ∃ st mv, certSigmaS1Tbl.get 1618 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1618) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t140) rfl (checkSigmaMove_freeze_of rfl rfl t140_ok)

private def sl4 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PR 1 0) (PR 0 0))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PR 1 0) (PR 0 0)))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS1Tbl 1619 sl4 = true := rfl

private def st_1621 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F])] 1)
private def h157 : HereWit := (DF 2)
private theorem h157_ok : checkHereWit certSigmaS1Tbl st_1621 1 [F] h157 = true := rfl
private def t158 : ShortTree := (PR 2 2)
private theorem t158_ok : checkShortTree certSigmaS1Tbl st_1621 1 F [F,F] t158 = true := rfl
private def h160 : HereWit := (DF 4)
private theorem h160_ok : checkHereWit certSigmaS1Tbl st_1621 1 [T,F] h160 = true := rfl
private def t161 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF))) (PR 2 2)) PF))) PF)
private theorem t161_ok : checkShortTree certSigmaS1Tbl st_1621 1 F [F,T,F] t161 = true := rfl
private def t162 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (HS (SW 1622 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (HS (SW 1623 0 2 0 0 [0,4,1,2,3,6,5]))))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t162_ok : checkShortTree certSigmaS1Tbl st_1621 1 F [T,T,F] t162 = true := rfl
private def t159 : ShortTree := SN (some h160) t161 t162
private theorem t159_ok : checkShortTree certSigmaS1Tbl st_1621 1 F [T,F] t159 = true := checkShortTree_node_of h160_ok t161_ok t162_ok
private def t156 : ShortTree := SN (some h157) t158 t159
private theorem t156_ok : checkShortTree certSigmaS1Tbl st_1621 1 F [F] t156 = true := checkShortTree_node_of h157_ok t158_ok t159_ok
private def t163 : ShortTree := (PR 4 0)
private theorem t163_ok : checkShortTree certSigmaS1Tbl st_1621 1 F [T] t163 = true := rfl
private def t155 : ShortTree := SN none t156 t163
private theorem t155_ok : checkShortTree certSigmaS1Tbl st_1621 1 F [] t155 = true := checkShortTree_node_of rfl t156_ok t163_ok
private theorem st_1621_ok : ∃ st mv, certSigmaS1Tbl.get 1621 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1621) (mv := MF 1 F (LS (SW 2041 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t155) rfl (checkSigmaMove_freeze_of rfl rfl t155_ok)

private def st_1622 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F])] 0)
private def h166 : HereWit := (DF 0)
private theorem h166_ok : checkHereWit certSigmaS1Tbl st_1622 0 [F] h166 = true := rfl
private def t167 : ShortTree := (PR 0 0)
private theorem t167_ok : checkShortTree certSigmaS1Tbl st_1622 0 F [F,F] t167 = true := rfl
private def h169 : HereWit := (DF 0)
private theorem h169_ok : checkHereWit certSigmaS1Tbl st_1622 0 [T,F] h169 = true := rfl
private def t170 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF))) (PR 0 0)) PF))) PF)
private theorem t170_ok : checkShortTree certSigmaS1Tbl st_1622 0 F [F,T,F] t170 = true := rfl
private def t171 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (HS (SW 2043 1 0 0 0 [1,2,0]))))) PF) (PR 0 0))) PF) PF)) PF)
private theorem t171_ok : checkShortTree certSigmaS1Tbl st_1622 0 F [T,T,F] t171 = true := rfl
private def t168 : ShortTree := SN (some h169) t170 t171
private theorem t168_ok : checkShortTree certSigmaS1Tbl st_1622 0 F [T,F] t168 = true := checkShortTree_node_of h169_ok t170_ok t171_ok
private def t165 : ShortTree := SN (some h166) t167 t168
private theorem t165_ok : checkShortTree certSigmaS1Tbl st_1622 0 F [F] t165 = true := checkShortTree_node_of h166_ok t167_ok t168_ok
private def t172 : ShortTree := (PR 0 0)
private theorem t172_ok : checkShortTree certSigmaS1Tbl st_1622 0 F [T] t172 = true := rfl
private def t164 : ShortTree := SN none t165 t172
private theorem t164_ok : checkShortTree certSigmaS1Tbl st_1622 0 F [] t164 = true := checkShortTree_node_of rfl t165_ok t172_ok
private theorem st_1622_ok : ∃ st mv, certSigmaS1Tbl.get 1622 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1622) (mv := MF 0 F (LS (SW 2042 0 1 0 0 [0,1,2,3,4,5,6])) t164) rfl (checkSigmaMove_freeze_of rfl rfl t164_ok)

private def st_1623 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F])] 0)
private def h175 : HereWit := (DF 0)
private theorem h175_ok : checkHereWit certSigmaS1Tbl st_1623 0 [F] h175 = true := rfl
private def t176 : ShortTree := (PR 0 0)
private theorem t176_ok : checkShortTree certSigmaS1Tbl st_1623 0 F [F,F] t176 = true := rfl
private def h178 : HereWit := (DF 0)
private theorem h178_ok : checkHereWit certSigmaS1Tbl st_1623 0 [T,F] h178 = true := rfl
private def t179 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF))) (PR 0 0)) PF))) PF)
private theorem t179_ok : checkShortTree certSigmaS1Tbl st_1623 0 F [F,T,F] t179 = true := rfl
private def t180 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (HS (SW 2043 1 0 0 0 [0,1,2]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (PR 0 0))) PF) PF)) PF)
private theorem t180_ok : checkShortTree certSigmaS1Tbl st_1623 0 F [T,T,F] t180 = true := rfl
private def t177 : ShortTree := SN (some h178) t179 t180
private theorem t177_ok : checkShortTree certSigmaS1Tbl st_1623 0 F [T,F] t177 = true := checkShortTree_node_of h178_ok t179_ok t180_ok
private def t174 : ShortTree := SN (some h175) t176 t177
private theorem t174_ok : checkShortTree certSigmaS1Tbl st_1623 0 F [F] t174 = true := checkShortTree_node_of h175_ok t176_ok t177_ok
private def t181 : ShortTree := (PR 0 0)
private theorem t181_ok : checkShortTree certSigmaS1Tbl st_1623 0 F [T] t181 = true := rfl
private def t173 : ShortTree := SN none t174 t181
private theorem t173_ok : checkShortTree certSigmaS1Tbl st_1623 0 F [] t173 = true := checkShortTree_node_of rfl t174_ok t181_ok
private theorem st_1623_ok : ∃ st mv, certSigmaS1Tbl.get 1623 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1623) (mv := MF 0 F (LS (SW 2044 0 1 0 0 [0,1,2,3,4,5,6])) t173) rfl (checkSigmaMove_freeze_of rfl rfl t173_ok)

private def st_1624 : SState := (SS [(SF [0] [] [T,T,F,F] [F,T,T,F,F]),(SF [0,0] [[F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F] [F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F] [F,T,T,F,F])] 1)
private def lst_1624 : SState := ⟨st_1624.frags, setBit4 st_1624.lmask 1⟩
private def d182_tl : List DesubTree := [(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d182_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1624 A0 0 F 2 d182_tl = true := rfl
private def d183_tl : List DesubTree := [(DG 2 0),(DG 2 0),(BP 1 [(DR 4),(DG 6 0),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 2 1),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 2 0),(BP 1 [(DR 4),(DG 6 0),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 2 1),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])]
private theorem d183_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1624 (A0.setP 0 1) 1 T 6 d183_tl = true := rfl
private def d184 : DesubTree := (DG 2 0)
private theorem d184_ok : checkDesubTree certSigmaS1Tbl lst_1624 ((A0.setP 0 1).setS 1 5) d184 = true := rfl
private def d183_l5 : List DesubTree := d184 :: d183_tl
private theorem d183_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1624 (A0.setP 0 1) 1 T 5 d183_l5 = true := checkDesubChildren_cons_of d184_ok d183_tl_ok
private def d185 : DesubTree := (DG 2 0)
private theorem d185_ok : checkDesubTree certSigmaS1Tbl lst_1624 ((A0.setP 0 1).setS 1 4) d185 = true := rfl
private def d183_l4 : List DesubTree := d185 :: d183_l5
private theorem d183_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1624 (A0.setP 0 1) 1 T 4 d183_l4 = true := checkDesubChildren_cons_of d185_ok d183_l5_ok
private def d186 : DesubTree := (DG 2 0)
private theorem d186_ok : checkDesubTree certSigmaS1Tbl lst_1624 ((A0.setP 0 1).setS 1 3) d186 = true := rfl
private def d183_l3 : List DesubTree := d186 :: d183_l4
private theorem d183_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1624 (A0.setP 0 1) 1 T 3 d183_l3 = true := checkDesubChildren_cons_of d186_ok d183_l4_ok
private def d187 : DesubTree := (DG 2 0)
private theorem d187_ok : checkDesubTree certSigmaS1Tbl lst_1624 ((A0.setP 0 1).setS 1 2) d187 = true := rfl
private def d183_l2 : List DesubTree := d187 :: d183_l3
private theorem d183_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1624 (A0.setP 0 1) 1 T 2 d183_l2 = true := checkDesubChildren_cons_of d187_ok d183_l3_ok
private def d188 : DesubTree := (DG 2 0)
private theorem d188_ok : checkDesubTree certSigmaS1Tbl lst_1624 ((A0.setP 0 1).setS 1 1) d188 = true := rfl
private def d183_l1 : List DesubTree := d188 :: d183_l2
private theorem d183_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1624 (A0.setP 0 1) 1 T 1 d183_l1 = true := checkDesubChildren_cons_of d188_ok d183_l2_ok
private def d189 : DesubTree := (DG 2 0)
private theorem d189_ok : checkDesubTree certSigmaS1Tbl lst_1624 ((A0.setP 0 1).setS 1 0) d189 = true := rfl
private def d183_l0 : List DesubTree := d189 :: d183_l1
private theorem d183_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1624 (A0.setP 0 1) 1 T 0 d183_l0 = true := checkDesubChildren_cons_of d189_ok d183_l1_ok
private def d183 : DesubTree := BS 1 d183_l0
private theorem d183_ok : checkDesubTree certSigmaS1Tbl lst_1624 (A0.setP 0 1) d183 = true := checkDesubTree_branchS_of rfl d183_l0_ok
private def d182_l1 : List DesubTree := d183 :: d182_tl
private theorem d182_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1624 A0 0 F 1 d182_l1 = true := checkDesubChildren_cons_of d183_ok d182_tl_ok
private def d190 : DesubTree := (DR 0)
private theorem d190_ok : checkDesubTree certSigmaS1Tbl lst_1624 (A0.setP 0 0) d190 = true := rfl
private def d182_l0 : List DesubTree := d190 :: d182_l1
private theorem d182_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1624 A0 0 F 0 d182_l0 = true := checkDesubChildren_cons_of d190_ok d182_l1_ok
private def d182 : DesubTree := BP 0 d182_l0
private theorem d182_ok : checkDesubTree certSigmaS1Tbl lst_1624 A0 d182 = true := checkDesubTree_branchP_of rfl d182_l0_ok
private def t192 : ShortTree := (PL 4 0)
private theorem t192_ok : checkShortTree certSigmaS1Tbl st_1624 1 T [F] t192 = true := rfl
private def h194 : HereWit := (HS (SW 1625 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h194_ok : checkHereWit certSigmaS1Tbl st_1624 1 [T] h194 = true := rfl
private def h196 : HereWit := (HS (SW 1605 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h196_ok : checkHereWit certSigmaS1Tbl st_1624 1 [T,F] h196 = true := rfl
private def h198 : HereWit := (DF 2)
private theorem h198_ok : checkHereWit certSigmaS1Tbl st_1624 1 [T,F,F] h198 = true := rfl
private def t199 : ShortTree := PF
private theorem t199_ok : checkShortTree certSigmaS1Tbl st_1624 1 T [T,F,F,F] t199 = true := rfl
private def h201 : HereWit := (DF 6)
private theorem h201_ok : checkHereWit certSigmaS1Tbl st_1624 1 [T,F,F,T] h201 = true := rfl
private def t202 : ShortTree := (SN (some (DF 2)) (PL 2 1) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (HS (SW 1626 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 2)) PF (SL (DF 2))) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)))
private theorem t202_ok : checkShortTree certSigmaS1Tbl st_1624 1 T [T,F,F,T,F] t202 = true := rfl
private def t203 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 6)) (SL (DF 2)) (PL 2 1))) PF) PF)) PF) PF)
private theorem t203_ok : checkShortTree certSigmaS1Tbl st_1624 1 T [T,F,F,T,T] t203 = true := rfl
private def t200 : ShortTree := SN (some h201) t202 t203
private theorem t200_ok : checkShortTree certSigmaS1Tbl st_1624 1 T [T,F,F,T] t200 = true := checkShortTree_node_of h201_ok t202_ok t203_ok
private def t197 : ShortTree := SN (some h198) t199 t200
private theorem t197_ok : checkShortTree certSigmaS1Tbl st_1624 1 T [T,F,F] t197 = true := checkShortTree_node_of h198_ok t199_ok t200_ok
private def t204 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 6)) PF)) PF) PF))) PF) PF))
private theorem t204_ok : checkShortTree certSigmaS1Tbl st_1624 1 T [T,F,T] t204 = true := rfl
private def t195 : ShortTree := SN (some h196) t197 t204
private theorem t195_ok : checkShortTree certSigmaS1Tbl st_1624 1 T [T,F] t195 = true := checkShortTree_node_of h196_ok t197_ok t204_ok
private def t205 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 6)) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF))) (PL 4 0)) (PL 4 0))) PF) PF)
private theorem t205_ok : checkShortTree certSigmaS1Tbl st_1624 1 T [T,T] t205 = true := rfl
private def t193 : ShortTree := SN (some h194) t195 t205
private theorem t193_ok : checkShortTree certSigmaS1Tbl st_1624 1 T [T] t193 = true := checkShortTree_node_of h194_ok t195_ok t205_ok
private def t191 : ShortTree := SN none t192 t193
private theorem t191_ok : checkShortTree certSigmaS1Tbl st_1624 1 T [] t191 = true := checkShortTree_node_of rfl t192_ok t193_ok
private theorem st_1624_ok : ∃ st mv, certSigmaS1Tbl.get 1624 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1624) (mv := MF 1 T (LD d182) t191) rfl (checkSigmaMove_freeze_of rfl d182_ok t191_ok)

private def sl5 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 1 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) PF) PF)))),
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0)])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS1Tbl 1625 sl5 = true := rfl

private def st_1627 : SState := (SS [(SF [0] [] [F,T,T,F,F] [F,F,T,T,F,F]),(SF [0,0] [[F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F] [F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,T,F,F] [F,F,T,T,F,F])] 1)
private def t207 : ShortTree := (PL 4 0)
private theorem t207_ok : checkShortTree certSigmaS1Tbl st_1627 1 T [F] t207 = true := rfl
private def h209 : HereWit := (HS (SW 1628 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h209_ok : checkHereWit certSigmaS1Tbl st_1627 1 [T] h209 = true := rfl
private def h211 : HereWit := (DF 4)
private theorem h211_ok : checkHereWit certSigmaS1Tbl st_1627 1 [T,F] h211 = true := rfl
private def h213 : HereWit := (DF 2)
private theorem h213_ok : checkHereWit certSigmaS1Tbl st_1627 1 [T,F,F] h213 = true := rfl
private def t214 : ShortTree := PF
private theorem t214_ok : checkShortTree certSigmaS1Tbl st_1627 1 T [T,F,F,F] t214 = true := rfl
private def h216 : HereWit := (DF 4)
private theorem h216_ok : checkHereWit certSigmaS1Tbl st_1627 1 [T,F,F,T] h216 = true := rfl
private def t217 : ShortTree := (SN (some (DF 2)) (PL 2 1) (SN (some (DF 2)) PF (SN (some (HS (SW 1629 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 2))) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)))
private theorem t217_ok : checkShortTree certSigmaS1Tbl st_1627 1 T [T,F,F,T,F] t217 = true := rfl
private def t218 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (PL 2 1))) PF) PF)) PF) PF)
private theorem t218_ok : checkShortTree certSigmaS1Tbl st_1627 1 T [T,F,F,T,T] t218 = true := rfl
private def t215 : ShortTree := SN (some h216) t217 t218
private theorem t215_ok : checkShortTree certSigmaS1Tbl st_1627 1 T [T,F,F,T] t215 = true := checkShortTree_node_of h216_ok t217_ok t218_ok
private def t212 : ShortTree := SN (some h213) t214 t215
private theorem t212_ok : checkShortTree certSigmaS1Tbl st_1627 1 T [T,F,F] t212 = true := checkShortTree_node_of h213_ok t214_ok t215_ok
private def t219 : ShortTree := (PL 6 1)
private theorem t219_ok : checkShortTree certSigmaS1Tbl st_1627 1 T [T,F,T] t219 = true := rfl
private def t210 : ShortTree := SN (some h211) t212 t219
private theorem t210_ok : checkShortTree certSigmaS1Tbl st_1627 1 T [T,F] t210 = true := checkShortTree_node_of h211_ok t212_ok t219_ok
private def t220 : ShortTree := (PL 6 1)
private theorem t220_ok : checkShortTree certSigmaS1Tbl st_1627 1 T [T,T] t220 = true := rfl
private def t208 : ShortTree := SN (some h209) t210 t220
private theorem t208_ok : checkShortTree certSigmaS1Tbl st_1627 1 T [T] t208 = true := checkShortTree_node_of h209_ok t210_ok t220_ok
private def t206 : ShortTree := SN none t207 t208
private theorem t206_ok : checkShortTree certSigmaS1Tbl st_1627 1 T [] t206 = true := checkShortTree_node_of rfl t207_ok t208_ok
private theorem st_1627_ok : ∃ st mv, certSigmaS1Tbl.get 1627 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1627) (mv := MF 1 T (LD (BP 0 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t206) rfl (checkSigmaMove_freeze_of rfl rfl t206_ok)

private def sl6 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS1Tbl 1628 sl6 = true := rfl

private def sl7 : List SigmaMove := [
  (MF 1 T (LS (SW 2045 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) (PL 2 1) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 2))) (PL 6 1))) PF) PF))) (PL 6 1))) (PL 4 0)) (PL 4 0))))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS1Tbl 1630 sl7 = true := rfl

private def st_1631 : SState := (SS [(SF [0] [] [F,T,F,F,T,T,F,F] [F,F,T,F,F,T,T,F,F]),(SF [0,0] [[F,F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,F,T,T,F,F] [F,F,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,F,T,T,F,F] [F,F,T,F,F,T,T,F,F])] 1)
private def t221 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) (PL 2 1) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 2))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0)))
private theorem t221_ok : checkShortTree certSigmaS1Tbl st_1631 1 T [] t221 = true := rfl
private theorem st_1631_ok : ∃ st mv, certSigmaS1Tbl.get 1631 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1631) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t221) rfl (checkSigmaMove_freeze_of rfl rfl t221_ok)

private def st_1632 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,T,F,F])] 1)
private def t222 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) (PL 2 1) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 2))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0)))
private theorem t222_ok : checkShortTree certSigmaS1Tbl st_1632 1 T [] t222 = true := rfl
private theorem st_1632_ok : ∃ st mv, certSigmaS1Tbl.get 1632 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1632) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t222) rfl (checkSigmaMove_freeze_of rfl rfl t222_ok)

private def st_1633 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,T,F,F] [F,F,T,T,F,F,T,F,F,T,T,F,F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,T,F,F] [F,F,T,T,F,F,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,T,F,F,T,F,F,T,T,F,F] [F,F,T,T,F,F,T,F,F,T,T,F,F])] 1)
private def t223 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) (PL 2 1) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 2))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0)))
private theorem t223_ok : checkShortTree certSigmaS1Tbl st_1633 1 T [] t223 = true := rfl
private theorem st_1633_ok : ∃ st mv, certSigmaS1Tbl.get 1633 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1633) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t223) rfl (checkSigmaMove_freeze_of rfl rfl t223_ok)

private def st_1634 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F] [F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,T,F,F] [F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,T,F,F] [F,T,T,F,F,T,T,F,F])] 1)
private def t225 : ShortTree := (PR 4 0)
private theorem t225_ok : checkShortTree certSigmaS1Tbl st_1634 1 F [F] t225 = true := rfl
private def h227 : HereWit := (DF 4)
private theorem h227_ok : checkHereWit certSigmaS1Tbl st_1634 1 [T] h227 = true := rfl
private def h229 : HereWit := (DF 4)
private theorem h229_ok : checkHereWit certSigmaS1Tbl st_1634 1 [F,T] h229 = true := rfl
private def h231 : HereWit := (DF 2)
private theorem h231_ok : checkHereWit certSigmaS1Tbl st_1634 1 [F,F,T] h231 = true := rfl
private def t232 : ShortTree := PF
private theorem t232_ok : checkShortTree certSigmaS1Tbl st_1634 1 F [F,F,F,T] t232 = true := rfl
private def h234 : HereWit := (HS (SW 1635 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h234_ok : checkHereWit certSigmaS1Tbl st_1634 1 [T,F,F,T] h234 = true := rfl
private def t235 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SL (DF 4)))) PF) PF))) PF)
private theorem t235_ok : checkShortTree certSigmaS1Tbl st_1634 1 F [F,T,F,F,T] t235 = true := rfl
private def t236 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (HS (SW 1636 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 4)) (SL (DF 2)) PF) (PR 2 2))) PF) PF)) PF)
private theorem t236_ok : checkShortTree certSigmaS1Tbl st_1634 1 F [T,T,F,F,T] t236 = true := rfl
private def t233 : ShortTree := SN (some h234) t235 t236
private theorem t233_ok : checkShortTree certSigmaS1Tbl st_1634 1 F [T,F,F,T] t233 = true := checkShortTree_node_of h234_ok t235_ok t236_ok
private def t230 : ShortTree := SN (some h231) t232 t233
private theorem t230_ok : checkShortTree certSigmaS1Tbl st_1634 1 F [F,F,T] t230 = true := checkShortTree_node_of h231_ok t232_ok t233_ok
private def t237 : ShortTree := (PR 2 2)
private theorem t237_ok : checkShortTree certSigmaS1Tbl st_1634 1 F [T,F,T] t237 = true := rfl
private def t228 : ShortTree := SN (some h229) t230 t237
private theorem t228_ok : checkShortTree certSigmaS1Tbl st_1634 1 F [F,T] t228 = true := checkShortTree_node_of h229_ok t230_ok t237_ok
private def t238 : ShortTree := (PR 4 0)
private theorem t238_ok : checkShortTree certSigmaS1Tbl st_1634 1 F [T,T] t238 = true := rfl
private def t226 : ShortTree := SN (some h227) t228 t238
private theorem t226_ok : checkShortTree certSigmaS1Tbl st_1634 1 F [T] t226 = true := checkShortTree_node_of h227_ok t228_ok t238_ok
private def t224 : ShortTree := SN none t225 t226
private theorem t224_ok : checkShortTree certSigmaS1Tbl st_1634 1 F [] t224 = true := checkShortTree_node_of rfl t225_ok t226_ok
private theorem st_1634_ok : ∃ st mv, certSigmaS1Tbl.get 1634 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1634) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t224) rfl (checkSigmaMove_freeze_of rfl rfl t224_ok)

private def sl8 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PR 1 0) (PR 0 0))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PR 1 0) (PR 0 0)))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS1Tbl 1635 sl8 = true := rfl

private def st_1637 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F] [F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,T,F,F] [F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,T,T,F,F,T,T,F,F] [F,T,F,T,T,F,F,T,T,F,F])] 1)
private def t240 : ShortTree := (PL 4 0)
private theorem t240_ok : checkShortTree certSigmaS1Tbl st_1637 1 T [F] t240 = true := rfl
private def h242 : HereWit := (DF 4)
private theorem h242_ok : checkHereWit certSigmaS1Tbl st_1637 1 [T] h242 = true := rfl
private def h244 : HereWit := (HS (SW 1606 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h244_ok : checkHereWit certSigmaS1Tbl st_1637 1 [T,F] h244 = true := rfl
private def h246 : HereWit := (DF 2)
private theorem h246_ok : checkHereWit certSigmaS1Tbl st_1637 1 [T,F,F] h246 = true := rfl
private def t247 : ShortTree := PF
private theorem t247_ok : checkShortTree certSigmaS1Tbl st_1637 1 T [T,F,F,F] t247 = true := rfl
private def h249 : HereWit := (DF 4)
private theorem h249_ok : checkHereWit certSigmaS1Tbl st_1637 1 [T,F,F,T] h249 = true := rfl
private def t250 : ShortTree := (SN (some (DF 2)) (PL 2 1) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (HS (SW 1638 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 2))) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)))
private theorem t250_ok : checkShortTree certSigmaS1Tbl st_1637 1 T [T,F,F,T,F] t250 = true := rfl
private def t251 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (PL 2 1))) PF) PF)) PF) PF)
private theorem t251_ok : checkShortTree certSigmaS1Tbl st_1637 1 T [T,F,F,T,T] t251 = true := rfl
private def t248 : ShortTree := SN (some h249) t250 t251
private theorem t248_ok : checkShortTree certSigmaS1Tbl st_1637 1 T [T,F,F,T] t248 = true := checkShortTree_node_of h249_ok t250_ok t251_ok
private def t245 : ShortTree := SN (some h246) t247 t248
private theorem t245_ok : checkShortTree certSigmaS1Tbl st_1637 1 T [T,F,F] t245 = true := checkShortTree_node_of h246_ok t247_ok t248_ok
private def t252 : ShortTree := (PL 4 0)
private theorem t252_ok : checkShortTree certSigmaS1Tbl st_1637 1 T [T,F,T] t252 = true := rfl
private def t243 : ShortTree := SN (some h244) t245 t252
private theorem t243_ok : checkShortTree certSigmaS1Tbl st_1637 1 T [T,F] t243 = true := checkShortTree_node_of h244_ok t245_ok t252_ok
private def t253 : ShortTree := (PL 4 0)
private theorem t253_ok : checkShortTree certSigmaS1Tbl st_1637 1 T [T,T] t253 = true := rfl
private def t241 : ShortTree := SN (some h242) t243 t253
private theorem t241_ok : checkShortTree certSigmaS1Tbl st_1637 1 T [T] t241 = true := checkShortTree_node_of h242_ok t243_ok t253_ok
private def t239 : ShortTree := SN none t240 t241
private theorem t239_ok : checkShortTree certSigmaS1Tbl st_1637 1 T [] t239 = true := checkShortTree_node_of rfl t240_ok t241_ok
private theorem st_1637_ok : ∃ st mv, certSigmaS1Tbl.get 1637 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1637) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t239) rfl (checkSigmaMove_freeze_of rfl rfl t239_ok)

private def sl9 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))))
]
private theorem sl9_ok : checkSigmaMoveSlice certSigmaS1Tbl 1638 sl9 = true := rfl

private def st_1639 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,T,F,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,T,T,F,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,T,F,F])] 1)
private def t255 : ShortTree := (PL 4 0)
private theorem t255_ok : checkShortTree certSigmaS1Tbl st_1639 1 T [F] t255 = true := rfl
private def h257 : HereWit := (HS (SW 1640 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h257_ok : checkHereWit certSigmaS1Tbl st_1639 1 [T] h257 = true := rfl
private def h259 : HereWit := (DF 4)
private theorem h259_ok : checkHereWit certSigmaS1Tbl st_1639 1 [T,F] h259 = true := rfl
private def h261 : HereWit := (DF 2)
private theorem h261_ok : checkHereWit certSigmaS1Tbl st_1639 1 [T,F,F] h261 = true := rfl
private def t262 : ShortTree := PF
private theorem t262_ok : checkShortTree certSigmaS1Tbl st_1639 1 T [T,F,F,F] t262 = true := rfl
private def h264 : HereWit := (DF 4)
private theorem h264_ok : checkHereWit certSigmaS1Tbl st_1639 1 [T,F,F,T] h264 = true := rfl
private def t265 : ShortTree := (SN (some (DF 2)) (PL 2 1) (SN (some (DF 2)) PF (SN (some (HS (SW 1641 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 2))) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)))
private theorem t265_ok : checkShortTree certSigmaS1Tbl st_1639 1 T [T,F,F,T,F] t265 = true := rfl
private def t266 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (PL 2 1))) PF) PF)) PF) PF)
private theorem t266_ok : checkShortTree certSigmaS1Tbl st_1639 1 T [T,F,F,T,T] t266 = true := rfl
private def t263 : ShortTree := SN (some h264) t265 t266
private theorem t263_ok : checkShortTree certSigmaS1Tbl st_1639 1 T [T,F,F,T] t263 = true := checkShortTree_node_of h264_ok t265_ok t266_ok
private def t260 : ShortTree := SN (some h261) t262 t263
private theorem t260_ok : checkShortTree certSigmaS1Tbl st_1639 1 T [T,F,F] t260 = true := checkShortTree_node_of h261_ok t262_ok t263_ok
private def t267 : ShortTree := (PL 4 0)
private theorem t267_ok : checkShortTree certSigmaS1Tbl st_1639 1 T [T,F,T] t267 = true := rfl
private def t258 : ShortTree := SN (some h259) t260 t267
private theorem t258_ok : checkShortTree certSigmaS1Tbl st_1639 1 T [T,F] t258 = true := checkShortTree_node_of h259_ok t260_ok t267_ok
private def t268 : ShortTree := (PL 4 0)
private theorem t268_ok : checkShortTree certSigmaS1Tbl st_1639 1 T [T,T] t268 = true := rfl
private def t256 : ShortTree := SN (some h257) t258 t268
private theorem t256_ok : checkShortTree certSigmaS1Tbl st_1639 1 T [T] t256 = true := checkShortTree_node_of h257_ok t258_ok t268_ok
private def t254 : ShortTree := SN none t255 t256
private theorem t254_ok : checkShortTree certSigmaS1Tbl st_1639 1 T [] t254 = true := checkShortTree_node_of rfl t255_ok t256_ok
private theorem st_1639_ok : ∃ st mv, certSigmaS1Tbl.get 1639 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1639) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t254) rfl (checkSigmaMove_freeze_of rfl rfl t254_ok)

private def sl10 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl10_ok : checkSigmaMoveSlice certSigmaS1Tbl 1640 sl10 = true := rfl

private def sl11 : List SigmaMove := [
  (MF 1 T (LS (SW 2046 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 6 1) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (PL 2 1))) PF) PF)) PF) PF))) (PL 4 0)) (PL 4 0))))
]
private theorem sl11_ok : checkSigmaMoveSlice certSigmaS1Tbl 1642 sl11 = true := rfl

private def st_1643 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F])] 1)
private def h271 : HereWit := (DF 2)
private theorem h271_ok : checkHereWit certSigmaS1Tbl st_1643 1 [F] h271 = true := rfl
private def t272 : ShortTree := (PR 2 2)
private theorem t272_ok : checkShortTree certSigmaS1Tbl st_1643 1 F [F,F] t272 = true := rfl
private def h274 : HereWit := (DF 4)
private theorem h274_ok : checkHereWit certSigmaS1Tbl st_1643 1 [T,F] h274 = true := rfl
private def t275 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SN (some (HS (SW 1611 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 2))) PF) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (HS (SW 1622 0 2 0 0 [0,4,1,2,3,6,5])))) PF))) (PR 2 2)) PF))) PF)
private theorem t275_ok : checkShortTree certSigmaS1Tbl st_1643 1 F [F,T,F] t275 = true := rfl
private def t276 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (HS (SW 1644 0 2 0 0 [0,4,1,2,3,6,5]))))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t276_ok : checkShortTree certSigmaS1Tbl st_1643 1 F [T,T,F] t276 = true := rfl
private def t273 : ShortTree := SN (some h274) t275 t276
private theorem t273_ok : checkShortTree certSigmaS1Tbl st_1643 1 F [T,F] t273 = true := checkShortTree_node_of h274_ok t275_ok t276_ok
private def t270 : ShortTree := SN (some h271) t272 t273
private theorem t270_ok : checkShortTree certSigmaS1Tbl st_1643 1 F [F] t270 = true := checkShortTree_node_of h271_ok t272_ok t273_ok
private def t277 : ShortTree := (PR 4 0)
private theorem t277_ok : checkShortTree certSigmaS1Tbl st_1643 1 F [T] t277 = true := rfl
private def t269 : ShortTree := SN none t270 t277
private theorem t269_ok : checkShortTree certSigmaS1Tbl st_1643 1 F [] t269 = true := checkShortTree_node_of rfl t270_ok t277_ok
private theorem st_1643_ok : ∃ st mv, certSigmaS1Tbl.get 1643 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1643) (mv := MF 1 F (LS (SW 2047 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t269) rfl (checkSigmaMove_freeze_of rfl rfl t269_ok)

private def st_1644 : SState := (SS [(SF [0] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [] [F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F] [F,T,F,T,T,F,F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F])] 0)
private def h280 : HereWit := (DF 0)
private theorem h280_ok : checkHereWit certSigmaS1Tbl st_1644 0 [F] h280 = true := rfl
private def t281 : ShortTree := (PR 0 0)
private theorem t281_ok : checkShortTree certSigmaS1Tbl st_1644 0 F [F,F] t281 = true := rfl
private def h283 : HereWit := (DF 0)
private theorem h283_ok : checkHereWit certSigmaS1Tbl st_1644 0 [T,F] h283 = true := rfl
private def t284 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 3)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 2043 1 0 0 0 [1,0,2])))) PF))) (PR 0 0)) PF))) PF)
private theorem t284_ok : checkShortTree certSigmaS1Tbl st_1644 0 F [F,T,F] t284 = true := rfl
private def t285 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (PR 0 0))) PF) PF)) PF)
private theorem t285_ok : checkShortTree certSigmaS1Tbl st_1644 0 F [T,T,F] t285 = true := rfl
private def t282 : ShortTree := SN (some h283) t284 t285
private theorem t282_ok : checkShortTree certSigmaS1Tbl st_1644 0 F [T,F] t282 = true := checkShortTree_node_of h283_ok t284_ok t285_ok
private def t279 : ShortTree := SN (some h280) t281 t282
private theorem t279_ok : checkShortTree certSigmaS1Tbl st_1644 0 F [F] t279 = true := checkShortTree_node_of h280_ok t281_ok t282_ok
private def t286 : ShortTree := (PR 0 0)
private theorem t286_ok : checkShortTree certSigmaS1Tbl st_1644 0 F [T] t286 = true := rfl
private def t278 : ShortTree := SN none t279 t286
private theorem t278_ok : checkShortTree certSigmaS1Tbl st_1644 0 F [] t278 = true := checkShortTree_node_of rfl t279_ok t286_ok
private theorem st_1644_ok : ∃ st mv, certSigmaS1Tbl.get 1644 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1644) (mv := MF 0 F (LS (SW 2048 0 1 0 0 [0,1,2,3,4,5,6])) t278) rfl (checkSigmaMove_freeze_of rfl rfl t278_ok)

private def st_1645 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,F,T,F,T,T,F,F]),(SF [0,0] [[F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F] [F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,T,T,F,F] [F,F,T,F,T,T,F,F])] 1)
private def t288 : ShortTree := (PL 4 0)
private theorem t288_ok : checkShortTree certSigmaS1Tbl st_1645 1 T [F] t288 = true := rfl
private def h290 : HereWit := (DF 4)
private theorem h290_ok : checkHereWit certSigmaS1Tbl st_1645 1 [T] h290 = true := rfl
private def t291 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (HS (SW 1646 0 2 0 0 [0,4,1,2,3,6,5]))) (SL (DF 4)) PF)) PF) PF))) PF) PF)))
private theorem t291_ok : checkShortTree certSigmaS1Tbl st_1645 1 T [T,F] t291 = true := rfl
private def h293 : HereWit := (DF 4)
private theorem h293_ok : checkHereWit certSigmaS1Tbl st_1645 1 [T,T] h293 = true := rfl
private def t294 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (HS (SW 1647 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (HS (SW 1648 0 2 0 0 [0,4,1,2,3,6,5]))) (SL (DF 4)) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 6))) PF) PF))) (PL 4 0)) (PL 4 0))) PF)
private theorem t294_ok : checkShortTree certSigmaS1Tbl st_1645 1 T [T,T,F] t294 = true := rfl
private def t295 : ShortTree := PF
private theorem t295_ok : checkShortTree certSigmaS1Tbl st_1645 1 T [T,T,T] t295 = true := rfl
private def t292 : ShortTree := SN (some h293) t294 t295
private theorem t292_ok : checkShortTree certSigmaS1Tbl st_1645 1 T [T,T] t292 = true := checkShortTree_node_of h293_ok t294_ok t295_ok
private def t289 : ShortTree := SN (some h290) t291 t292
private theorem t289_ok : checkShortTree certSigmaS1Tbl st_1645 1 T [T] t289 = true := checkShortTree_node_of h290_ok t291_ok t292_ok
private def t287 : ShortTree := SN none t288 t289
private theorem t287_ok : checkShortTree certSigmaS1Tbl st_1645 1 T [] t287 = true := checkShortTree_node_of rfl t288_ok t289_ok
private theorem st_1645_ok : ∃ st mv, certSigmaS1Tbl.get 1645 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1645) (mv := MF 1 T (LD (BP 0 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t287) rfl (checkSigmaMove_freeze_of rfl rfl t287_ok)

private def sl12 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (PR 1 0))) (PR 0 0)) (PR 1 0)))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl12_ok : checkSigmaMoveSlice certSigmaS1Tbl 1646 sl12 = true := rfl

private def st_1649 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,F,T,T,F,F] [F,T,F,F,T,F,T,T,F,F])] 1)
private def h298 : HereWit := (DF 2)
private theorem h298_ok : checkHereWit certSigmaS1Tbl st_1649 1 [F] h298 = true := rfl
private def t299 : ShortTree := (PR 2 2)
private theorem t299_ok : checkShortTree certSigmaS1Tbl st_1649 1 F [F,F] t299 = true := rfl
private def h301 : HereWit := (DF 4)
private theorem h301_ok : checkHereWit certSigmaS1Tbl st_1649 1 [T,F] h301 = true := rfl
private def t302 : ShortTree := (PR 4 0)
private theorem t302_ok : checkShortTree certSigmaS1Tbl st_1649 1 F [F,T,F] t302 = true := rfl
private def h304 : HereWit := (HS (SW 1626 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h304_ok : checkHereWit certSigmaS1Tbl st_1649 1 [T,T,F] h304 = true := rfl
private def t305 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 4)) (SL (DF 2)) PF) PF))) PF) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (HS (SW 1638 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF))) (PR 4 0))
private theorem t305_ok : checkShortTree certSigmaS1Tbl st_1649 1 F [F,T,T,F] t305 = true := rfl
private def t306 : ShortTree := PF
private theorem t306_ok : checkShortTree certSigmaS1Tbl st_1649 1 F [T,T,T,F] t306 = true := rfl
private def t303 : ShortTree := SN (some h304) t305 t306
private theorem t303_ok : checkShortTree certSigmaS1Tbl st_1649 1 F [T,T,F] t303 = true := checkShortTree_node_of h304_ok t305_ok t306_ok
private def t300 : ShortTree := SN (some h301) t302 t303
private theorem t300_ok : checkShortTree certSigmaS1Tbl st_1649 1 F [T,F] t300 = true := checkShortTree_node_of h301_ok t302_ok t303_ok
private def t297 : ShortTree := SN (some h298) t299 t300
private theorem t297_ok : checkShortTree certSigmaS1Tbl st_1649 1 F [F] t297 = true := checkShortTree_node_of h298_ok t299_ok t300_ok
private def t307 : ShortTree := (PR 4 0)
private theorem t307_ok : checkShortTree certSigmaS1Tbl st_1649 1 F [T] t307 = true := rfl
private def t296 : ShortTree := SN none t297 t307
private theorem t296_ok : checkShortTree certSigmaS1Tbl st_1649 1 F [] t296 = true := checkShortTree_node_of rfl t297_ok t307_ok
private theorem st_1649_ok : ∃ st mv, certSigmaS1Tbl.get 1649 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1649) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])) t296) rfl (checkSigmaMove_freeze_of rfl rfl t296_ok)

private def st_1650 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T,T,F,F] [F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,F,T,F,T,T,F,F] [F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,F,T,F,T,T,F,F] [F,F,T,F,F,T,F,T,T,F,F])] 1)
private def t309 : ShortTree := (PR 4 0)
private theorem t309_ok : checkShortTree certSigmaS1Tbl st_1650 1 F [F] t309 = true := rfl
private def h311 : HereWit := (DF 4)
private theorem h311_ok : checkHereWit certSigmaS1Tbl st_1650 1 [T] h311 = true := rfl
private def t312 : ShortTree := (PR 4 0)
private theorem t312_ok : checkShortTree certSigmaS1Tbl st_1650 1 F [F,T] t312 = true := rfl
private def h314 : HereWit := (DF 4)
private theorem h314_ok : checkHereWit certSigmaS1Tbl st_1650 1 [T,T] h314 = true := rfl
private def h316 : HereWit := (DF 4)
private theorem h316_ok : checkHereWit certSigmaS1Tbl st_1650 1 [F,T,T] h316 = true := rfl
private def h318 : HereWit := (DF 2)
private theorem h318_ok : checkHereWit certSigmaS1Tbl st_1650 1 [F,F,T,T] h318 = true := rfl
private def t319 : ShortTree := PF
private theorem t319_ok : checkShortTree certSigmaS1Tbl st_1650 1 F [F,F,F,T,T] t319 = true := rfl
private def t320 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 2))) PF) PF))) PF) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (HS (SW 1651 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SL (DF 4)))) PF) PF)) PF))
private theorem t320_ok : checkShortTree certSigmaS1Tbl st_1650 1 F [T,F,F,T,T] t320 = true := rfl
private def t317 : ShortTree := SN (some h318) t319 t320
private theorem t317_ok : checkShortTree certSigmaS1Tbl st_1650 1 F [F,F,T,T] t317 = true := checkShortTree_node_of h318_ok t319_ok t320_ok
private def t321 : ShortTree := (PR 4 0)
private theorem t321_ok : checkShortTree certSigmaS1Tbl st_1650 1 F [T,F,T,T] t321 = true := rfl
private def t315 : ShortTree := SN (some h316) t317 t321
private theorem t315_ok : checkShortTree certSigmaS1Tbl st_1650 1 F [F,T,T] t315 = true := checkShortTree_node_of h316_ok t317_ok t321_ok
private def t322 : ShortTree := PF
private theorem t322_ok : checkShortTree certSigmaS1Tbl st_1650 1 F [T,T,T] t322 = true := rfl
private def t313 : ShortTree := SN (some h314) t315 t322
private theorem t313_ok : checkShortTree certSigmaS1Tbl st_1650 1 F [T,T] t313 = true := checkShortTree_node_of h314_ok t315_ok t322_ok
private def t310 : ShortTree := SN (some h311) t312 t313
private theorem t310_ok : checkShortTree certSigmaS1Tbl st_1650 1 F [T] t310 = true := checkShortTree_node_of h311_ok t312_ok t313_ok
private def t308 : ShortTree := SN none t309 t310
private theorem t308_ok : checkShortTree certSigmaS1Tbl st_1650 1 F [] t308 = true := checkShortTree_node_of rfl t309_ok t310_ok
private theorem st_1650_ok : ∃ st mv, certSigmaS1Tbl.get 1650 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1650) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0)])) t308) rfl (checkSigmaMove_freeze_of rfl rfl t308_ok)

private def sl13 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl13_ok : checkSigmaMoveSlice certSigmaS1Tbl 1651 sl13 = true := rfl

private def st_1652 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F,F])] 1)
private def h325 : HereWit := (DF 2)
private theorem h325_ok : checkHereWit certSigmaS1Tbl st_1652 1 [F] h325 = true := rfl
private def t326 : ShortTree := (PR 2 2)
private theorem t326_ok : checkShortTree certSigmaS1Tbl st_1652 1 F [F,F] t326 = true := rfl
private def h328 : HereWit := (DF 4)
private theorem h328_ok : checkHereWit certSigmaS1Tbl st_1652 1 [T,F] h328 = true := rfl
private def t329 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SN (some (DF 6)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (HS (SW 1623 0 2 0 0 [4,0,2,1,3,5,6])))) PF))) (PR 2 2)) PF))) PF)
private theorem t329_ok : checkShortTree certSigmaS1Tbl st_1652 1 F [F,T,F] t329 = true := rfl
private def t330 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (HS (SW 1644 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 4)) PF)) PF))) PF) PF)) PF)
private theorem t330_ok : checkShortTree certSigmaS1Tbl st_1652 1 F [T,T,F] t330 = true := rfl
private def t327 : ShortTree := SN (some h328) t329 t330
private theorem t327_ok : checkShortTree certSigmaS1Tbl st_1652 1 F [T,F] t327 = true := checkShortTree_node_of h328_ok t329_ok t330_ok
private def t324 : ShortTree := SN (some h325) t326 t327
private theorem t324_ok : checkShortTree certSigmaS1Tbl st_1652 1 F [F] t324 = true := checkShortTree_node_of h325_ok t326_ok t327_ok
private def t331 : ShortTree := (PR 4 0)
private theorem t331_ok : checkShortTree certSigmaS1Tbl st_1652 1 F [T] t331 = true := rfl
private def t323 : ShortTree := SN none t324 t331
private theorem t323_ok : checkShortTree certSigmaS1Tbl st_1652 1 F [] t323 = true := checkShortTree_node_of rfl t324_ok t331_ok
private theorem st_1652_ok : ∃ st mv, certSigmaS1Tbl.get 1652 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1652) (mv := MF 1 F (LS (SW 2049 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t323) rfl (checkSigmaMove_freeze_of rfl rfl t323_ok)

private def st_1653 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,T,T,F,F])] 1)
private def t332 : ShortTree := (SN none (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (HS (SW 1654 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF))) PF) (PR 4 0))) (PR 2 2)) (PR 4 0)))
private theorem t332_ok : checkShortTree certSigmaS1Tbl st_1653 1 F [] t332 = true := rfl
private theorem st_1653_ok : ∃ st mv, certSigmaS1Tbl.get 1653 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1653) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])) t332) rfl (checkSigmaMove_freeze_of rfl rfl t332_ok)

private def sl14 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PR 1 0) (PR 0 0)))
]
private theorem sl14_ok : checkSigmaMoveSlice certSigmaS1Tbl 1654 sl14 = true := rfl

private def st_1655 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F,F])] 1)
private def t334 : ShortTree := (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SN (some (HS (SW 1612 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 2))) PF) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF))) (PR 2 2)) PF))) PF) (PR 4 0)))
private theorem t334_ok : checkShortTree certSigmaS1Tbl st_1655 1 F [F] t334 = true := rfl
private def t335 : ShortTree := (PR 4 0)
private theorem t335_ok : checkShortTree certSigmaS1Tbl st_1655 1 F [T] t335 = true := rfl
private def t333 : ShortTree := SN none t334 t335
private theorem t333_ok : checkShortTree certSigmaS1Tbl st_1655 1 F [] t333 = true := checkShortTree_node_of rfl t334_ok t335_ok
private theorem st_1655_ok : ∃ st mv, certSigmaS1Tbl.get 1655 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1655) (mv := MF 1 F (LS (SW 2050 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t333) rfl (checkSigmaMove_freeze_of rfl rfl t333_ok)

private def st_1656 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,F,T,T,F,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,F,T,T,F,F])] 1)
private def t337 : ShortTree := (PL 4 0)
private theorem t337_ok : checkShortTree certSigmaS1Tbl st_1656 1 T [F] t337 = true := rfl
private def h339 : HereWit := (DF 4)
private theorem h339_ok : checkHereWit certSigmaS1Tbl st_1656 1 [T] h339 = true := rfl
private def t340 : ShortTree := (PL 4 0)
private theorem t340_ok : checkShortTree certSigmaS1Tbl st_1656 1 T [T,F] t340 = true := rfl
private def h342 : HereWit := (DF 4)
private theorem h342_ok : checkHereWit certSigmaS1Tbl st_1656 1 [T,T] h342 = true := rfl
private def t343 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (HS (SW 1657 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 4)) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (HS (SW 1658 0 2 0 0 [0,4,1,2,3,6,5])))) PF) PF))) (PL 4 0)) (PL 4 0))) PF)
private theorem t343_ok : checkShortTree certSigmaS1Tbl st_1656 1 T [T,T,F] t343 = true := rfl
private def t344 : ShortTree := PF
private theorem t344_ok : checkShortTree certSigmaS1Tbl st_1656 1 T [T,T,T] t344 = true := rfl
private def t341 : ShortTree := SN (some h342) t343 t344
private theorem t341_ok : checkShortTree certSigmaS1Tbl st_1656 1 T [T,T] t341 = true := checkShortTree_node_of h342_ok t343_ok t344_ok
private def t338 : ShortTree := SN (some h339) t340 t341
private theorem t338_ok : checkShortTree certSigmaS1Tbl st_1656 1 T [T] t338 = true := checkShortTree_node_of h339_ok t340_ok t341_ok
private def t336 : ShortTree := SN none t337 t338
private theorem t336_ok : checkShortTree certSigmaS1Tbl st_1656 1 T [] t336 = true := checkShortTree_node_of rfl t337_ok t338_ok
private theorem st_1656_ok : ∃ st mv, certSigmaS1Tbl.get 1656 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1656) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])) t336) rfl (checkSigmaMove_freeze_of rfl rfl t336_ok)

private def sl15 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1)])) (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (PR 1 0))) (PR 0 0)) (PR 0 0)))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl15_ok : checkSigmaMoveSlice certSigmaS1Tbl 1657 sl15 = true := rfl

private def st_1659 : SState := (SS [(SF [0] [] [T,F] [F,T,F]),(SF [0,0] [[F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F] [F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F] [F,T,F])] 1)
private def h347 : HereWit := (DF 2)
private theorem h347_ok : checkHereWit certSigmaS1Tbl st_1659 1 [F] h347 = true := rfl
private def t348 : ShortTree := (PR 2 2)
private theorem t348_ok : checkShortTree certSigmaS1Tbl st_1659 1 F [F,F] t348 = true := rfl
private def h350 : HereWit := (DF 4)
private theorem h350_ok : checkHereWit certSigmaS1Tbl st_1659 1 [T,F] h350 = true := rfl
private def t351 : ShortTree := (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SL (DF 2))) PF) (SN (some (HS (SW 1619 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 2)) PF (SL (DF 4))) PF))) (PR 2 2)) PF))) PF)
private theorem t351_ok : checkShortTree certSigmaS1Tbl st_1659 1 F [F,T,F] t351 = true := rfl
private def h353 : HereWit := (HS (SW 1625 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h353_ok : checkHereWit certSigmaS1Tbl st_1659 1 [T,T,F] h353 = true := rfl
private def h355 : HereWit := (HS (SW 1628 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h355_ok : checkHereWit certSigmaS1Tbl st_1659 1 [F,T,T,F] h355 = true := rfl
private def t356 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SL (DF 2)) PF) PF))) PF) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (HS (SW 1640 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF)))
private theorem t356_ok : checkShortTree certSigmaS1Tbl st_1659 1 F [F,F,T,T,F] t356 = true := rfl
private def t357 : ShortTree := (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (DF 4)))) PF) (PR 4 0))) PF) PF)
private theorem t357_ok : checkShortTree certSigmaS1Tbl st_1659 1 F [T,F,T,T,F] t357 = true := rfl
private def t354 : ShortTree := SN (some h355) t356 t357
private theorem t354_ok : checkShortTree certSigmaS1Tbl st_1659 1 F [F,T,T,F] t354 = true := checkShortTree_node_of h355_ok t356_ok t357_ok
private def t358 : ShortTree := PF
private theorem t358_ok : checkShortTree certSigmaS1Tbl st_1659 1 F [T,T,T,F] t358 = true := rfl
private def t352 : ShortTree := SN (some h353) t354 t358
private theorem t352_ok : checkShortTree certSigmaS1Tbl st_1659 1 F [T,T,F] t352 = true := checkShortTree_node_of h353_ok t354_ok t358_ok
private def t349 : ShortTree := SN (some h350) t351 t352
private theorem t349_ok : checkShortTree certSigmaS1Tbl st_1659 1 F [T,F] t349 = true := checkShortTree_node_of h350_ok t351_ok t352_ok
private def t346 : ShortTree := SN (some h347) t348 t349
private theorem t346_ok : checkShortTree certSigmaS1Tbl st_1659 1 F [F] t346 = true := checkShortTree_node_of h347_ok t348_ok t349_ok
private def t359 : ShortTree := (PR 4 0)
private theorem t359_ok : checkShortTree certSigmaS1Tbl st_1659 1 F [T] t359 = true := rfl
private def t345 : ShortTree := SN none t346 t359
private theorem t345_ok : checkShortTree certSigmaS1Tbl st_1659 1 F [] t345 = true := checkShortTree_node_of rfl t346_ok t359_ok
private theorem st_1659_ok : ∃ st mv, certSigmaS1Tbl.get 1659 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1659) (mv := MF 1 F (LD (BP 0 [(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])) t345) rfl (checkSigmaMove_freeze_of rfl rfl t345_ok)

private def st_1660 : SState := (SS [(SF [0] [] [F,T,F] [F,F,T,F]),(SF [0,0] [[F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F] [F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F] [F,F,T,F])] 1)
private def lst_1660 : SState := ⟨st_1660.frags, setBit4 st_1660.lmask 1⟩
private def d360_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0)]
private theorem d360_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1660 A0 0 F 1 d360_tl = true := rfl
private def d361_tl : List DesubTree := [(DG 2 0),(BP 1 [(DG 6 0),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 2 1),(DL 0)]),(DR 4),(DR 4)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d361_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1660 (A0.setP 0 0) 1 T 4 d361_tl = true := rfl
private def d362 : DesubTree := (BP 1 [(DG 6 0),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 2 1),(DL 0)]),(DR 4),(DR 4)])
private theorem d362_ok : checkDesubTree certSigmaS1Tbl lst_1660 ((A0.setP 0 0).setS 1 3) d362 = true := rfl
private def d361_l3 : List DesubTree := d362 :: d361_tl
private theorem d361_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1660 (A0.setP 0 0) 1 T 3 d361_l3 = true := checkDesubChildren_cons_of d362_ok d361_tl_ok
private def d363 : DesubTree := (DG 2 0)
private theorem d363_ok : checkDesubTree certSigmaS1Tbl lst_1660 ((A0.setP 0 0).setS 1 2) d363 = true := rfl
private def d361_l2 : List DesubTree := d363 :: d361_l3
private theorem d361_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1660 (A0.setP 0 0) 1 T 2 d361_l2 = true := checkDesubChildren_cons_of d363_ok d361_l3_ok
private def d364 : DesubTree := (DG 2 0)
private theorem d364_ok : checkDesubTree certSigmaS1Tbl lst_1660 ((A0.setP 0 0).setS 1 1) d364 = true := rfl
private def d361_l1 : List DesubTree := d364 :: d361_l2
private theorem d361_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1660 (A0.setP 0 0) 1 T 1 d361_l1 = true := checkDesubChildren_cons_of d364_ok d361_l2_ok
private def d365 : DesubTree := (DG 2 0)
private theorem d365_ok : checkDesubTree certSigmaS1Tbl lst_1660 ((A0.setP 0 0).setS 1 0) d365 = true := rfl
private def d361_l0 : List DesubTree := d365 :: d361_l1
private theorem d361_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1660 (A0.setP 0 0) 1 T 0 d361_l0 = true := checkDesubChildren_cons_of d365_ok d361_l1_ok
private def d361 : DesubTree := BS 1 d361_l0
private theorem d361_ok : checkDesubTree certSigmaS1Tbl lst_1660 (A0.setP 0 0) d361 = true := checkDesubTree_branchS_of rfl d361_l0_ok
private def d360_l0 : List DesubTree := d361 :: d360_tl
private theorem d360_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1660 A0 0 F 0 d360_l0 = true := checkDesubChildren_cons_of d361_ok d360_tl_ok
private def d360 : DesubTree := BP 0 d360_l0
private theorem d360_ok : checkDesubTree certSigmaS1Tbl lst_1660 A0 d360 = true := checkDesubTree_branchP_of rfl d360_l0_ok
private def t367 : ShortTree := (PR 4 0)
private theorem t367_ok : checkShortTree certSigmaS1Tbl st_1660 1 F [F] t367 = true := rfl
private def h369 : HereWit := (DF 4)
private theorem h369_ok : checkHereWit certSigmaS1Tbl st_1660 1 [T] h369 = true := rfl
private def t370 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (DF 4)))) PF) (SN (some (HS (SW 1661 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 4)) PF)) PF))) (PR 4 0)) PF))) (PR 2 2))
private theorem t370_ok : checkShortTree certSigmaS1Tbl st_1660 1 F [F,T] t370 = true := rfl
private def h372 : HereWit := (HS (SW 1662 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h372_ok : checkHereWit certSigmaS1Tbl st_1660 1 [T,T] h372 = true := rfl
private def h374 : HereWit := (HS (SW 1663 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h374_ok : checkHereWit certSigmaS1Tbl st_1660 1 [F,T,T] h374 = true := rfl
private def h376 : HereWit := (DF 2)
private theorem h376_ok : checkHereWit certSigmaS1Tbl st_1660 1 [F,F,T,T] h376 = true := rfl
private def t377 : ShortTree := PF
private theorem t377_ok : checkShortTree certSigmaS1Tbl st_1660 1 F [F,F,F,T,T] t377 = true := rfl
private def h379 : HereWit := (DF 4)
private theorem h379_ok : checkHereWit certSigmaS1Tbl st_1660 1 [T,F,F,T,T] h379 = true := rfl
private def t380 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 2))) PF) PF))) PF)
private theorem t380_ok : checkShortTree certSigmaS1Tbl st_1660 1 F [F,T,F,F,T,T] t380 = true := rfl
private def t381 : ShortTree := (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (HS (SW 1664 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 6)))) PF) PF)) PF)
private theorem t381_ok : checkShortTree certSigmaS1Tbl st_1660 1 F [T,T,F,F,T,T] t381 = true := rfl
private def t378 : ShortTree := SN (some h379) t380 t381
private theorem t378_ok : checkShortTree certSigmaS1Tbl st_1660 1 F [T,F,F,T,T] t378 = true := checkShortTree_node_of h379_ok t380_ok t381_ok
private def t375 : ShortTree := SN (some h376) t377 t378
private theorem t375_ok : checkShortTree certSigmaS1Tbl st_1660 1 F [F,F,T,T] t375 = true := checkShortTree_node_of h376_ok t377_ok t378_ok
private def t382 : ShortTree := (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 6)) PF))) PF) (PR 4 0))) PF) PF)
private theorem t382_ok : checkShortTree certSigmaS1Tbl st_1660 1 F [T,F,T,T] t382 = true := rfl
private def t373 : ShortTree := SN (some h374) t375 t382
private theorem t373_ok : checkShortTree certSigmaS1Tbl st_1660 1 F [F,T,T] t373 = true := checkShortTree_node_of h374_ok t375_ok t382_ok
private def t383 : ShortTree := PF
private theorem t383_ok : checkShortTree certSigmaS1Tbl st_1660 1 F [T,T,T] t383 = true := rfl
private def t371 : ShortTree := SN (some h372) t373 t383
private theorem t371_ok : checkShortTree certSigmaS1Tbl st_1660 1 F [T,T] t371 = true := checkShortTree_node_of h372_ok t373_ok t383_ok
private def t368 : ShortTree := SN (some h369) t370 t371
private theorem t368_ok : checkShortTree certSigmaS1Tbl st_1660 1 F [T] t368 = true := checkShortTree_node_of h369_ok t370_ok t371_ok
private def t366 : ShortTree := SN none t367 t368
private theorem t366_ok : checkShortTree certSigmaS1Tbl st_1660 1 F [] t366 = true := checkShortTree_node_of rfl t367_ok t368_ok
private theorem st_1660_ok : ∃ st mv, certSigmaS1Tbl.get 1660 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1660) (mv := MF 1 F (LD d360) t366) rfl (checkSigmaMove_freeze_of rfl d360_ok t366_ok)

private def sl16 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0))))
]
private theorem sl16_ok : checkSigmaMoveSlice certSigmaS1Tbl 1661 sl16 = true := rfl

private def sl17 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0))))
]
private theorem sl17_ok : checkSigmaMoveSlice certSigmaS1Tbl 1662 sl17 = true := rfl

private def sl18 : List SigmaMove := [
  (MF 0 T (LD (BP 0 [(BS 0 [(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 2 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 3 1)) (PL 3 1))) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 1 0)))
]
private theorem sl18_ok : checkSigmaMoveSlice certSigmaS1Tbl 1663 sl18 = true := rfl

private def st_1665 : SState := (SS [(SF [0] [] [T,F,F,T,F] [F,T,F,F,T,F]),(SF [0,0] [[F,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F] [F,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,F] [F,T,F,F,T,F])] 1)
private def h386 : HereWit := (DF 2)
private theorem h386_ok : checkHereWit certSigmaS1Tbl st_1665 1 [F] h386 = true := rfl
private def t387 : ShortTree := (PR 2 2)
private theorem t387_ok : checkShortTree certSigmaS1Tbl st_1665 1 F [F,F] t387 = true := rfl
private def h389 : HereWit := (DF 4)
private theorem h389_ok : checkHereWit certSigmaS1Tbl st_1665 1 [T,F] h389 = true := rfl
private def t390 : ShortTree := (PR 4 0)
private theorem t390_ok : checkShortTree certSigmaS1Tbl st_1665 1 F [F,T,F] t390 = true := rfl
private def h392 : HereWit := (DF 4)
private theorem h392_ok : checkHereWit certSigmaS1Tbl st_1665 1 [T,T,F] h392 = true := rfl
private def t393 : ShortTree := (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) PF))) PF) (SN (some (HS (SW 1635 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF))) (PR 4 0))
private theorem t393_ok : checkShortTree certSigmaS1Tbl st_1665 1 F [F,T,T,F] t393 = true := rfl
private def t394 : ShortTree := PF
private theorem t394_ok : checkShortTree certSigmaS1Tbl st_1665 1 F [T,T,T,F] t394 = true := rfl
private def t391 : ShortTree := SN (some h392) t393 t394
private theorem t391_ok : checkShortTree certSigmaS1Tbl st_1665 1 F [T,T,F] t391 = true := checkShortTree_node_of h392_ok t393_ok t394_ok
private def t388 : ShortTree := SN (some h389) t390 t391
private theorem t388_ok : checkShortTree certSigmaS1Tbl st_1665 1 F [T,F] t388 = true := checkShortTree_node_of h389_ok t390_ok t391_ok
private def t385 : ShortTree := SN (some h386) t387 t388
private theorem t385_ok : checkShortTree certSigmaS1Tbl st_1665 1 F [F] t385 = true := checkShortTree_node_of h386_ok t387_ok t388_ok
private def t395 : ShortTree := (PR 4 0)
private theorem t395_ok : checkShortTree certSigmaS1Tbl st_1665 1 F [T] t395 = true := rfl
private def t384 : ShortTree := SN none t385 t395
private theorem t384_ok : checkShortTree certSigmaS1Tbl st_1665 1 F [] t384 = true := checkShortTree_node_of rfl t385_ok t395_ok
private theorem st_1665_ok : ∃ st mv, certSigmaS1Tbl.get 1665 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1665) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])) t384) rfl (checkSigmaMove_freeze_of rfl rfl t384_ok)

private def st_1666 : SState := (SS [(SF [0] [] [F,T,F,F,T,F] [F,F,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,F,T,F] [F,F,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,F,T,F] [F,F,T,F,F,T,F])] 1)
private def t397 : ShortTree := (PL 4 0)
private theorem t397_ok : checkShortTree certSigmaS1Tbl st_1666 1 T [F] t397 = true := rfl
private def h399 : HereWit := (DF 4)
private theorem h399_ok : checkHereWit certSigmaS1Tbl st_1666 1 [T] h399 = true := rfl
private def t400 : ShortTree := (PL 4 0)
private theorem t400_ok : checkShortTree certSigmaS1Tbl st_1666 1 T [T,F] t400 = true := rfl
private def h402 : HereWit := (DF 4)
private theorem h402_ok : checkHereWit certSigmaS1Tbl st_1666 1 [T,T] h402 = true := rfl
private def h404 : HereWit := (DF 4)
private theorem h404_ok : checkHereWit certSigmaS1Tbl st_1666 1 [T,T,F] h404 = true := rfl
private def h406 : HereWit := (DF 2)
private theorem h406_ok : checkHereWit certSigmaS1Tbl st_1666 1 [T,T,F,F] h406 = true := rfl
private def t407 : ShortTree := PF
private theorem t407_ok : checkShortTree certSigmaS1Tbl st_1666 1 T [T,T,F,F,F] t407 = true := rfl
private def t408 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (HS (SW 1667 0 2 0 0 [0,4,1,2,3,6,5]))))) PF) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF) PF))
private theorem t408_ok : checkShortTree certSigmaS1Tbl st_1666 1 T [T,T,F,F,T] t408 = true := rfl
private def t405 : ShortTree := SN (some h406) t407 t408
private theorem t405_ok : checkShortTree certSigmaS1Tbl st_1666 1 T [T,T,F,F] t405 = true := checkShortTree_node_of h406_ok t407_ok t408_ok
private def t409 : ShortTree := PF
private theorem t409_ok : checkShortTree certSigmaS1Tbl st_1666 1 T [T,T,F,T] t409 = true := rfl
private def t403 : ShortTree := SN (some h404) t405 t409
private theorem t403_ok : checkShortTree certSigmaS1Tbl st_1666 1 T [T,T,F] t403 = true := checkShortTree_node_of h404_ok t405_ok t409_ok
private def t410 : ShortTree := PF
private theorem t410_ok : checkShortTree certSigmaS1Tbl st_1666 1 T [T,T,T] t410 = true := rfl
private def t401 : ShortTree := SN (some h402) t403 t410
private theorem t401_ok : checkShortTree certSigmaS1Tbl st_1666 1 T [T,T] t401 = true := checkShortTree_node_of h402_ok t403_ok t410_ok
private def t398 : ShortTree := SN (some h399) t400 t401
private theorem t398_ok : checkShortTree certSigmaS1Tbl st_1666 1 T [T] t398 = true := checkShortTree_node_of h399_ok t400_ok t401_ok
private def t396 : ShortTree := SN none t397 t398
private theorem t396_ok : checkShortTree certSigmaS1Tbl st_1666 1 T [] t396 = true := checkShortTree_node_of rfl t397_ok t398_ok
private theorem st_1666_ok : ∃ st mv, certSigmaS1Tbl.get 1666 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1666) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t396) rfl (checkSigmaMove_freeze_of rfl rfl t396_ok)

private def sl19 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl19_ok : checkSigmaMoveSlice certSigmaS1Tbl 1667 sl19 = true := rfl

private def st_1668 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,F,F,T,F])] 1)
private def t412 : ShortTree := (PL 4 0)
private theorem t412_ok : checkShortTree certSigmaS1Tbl st_1668 1 T [F] t412 = true := rfl
private def h414 : HereWit := (DF 4)
private theorem h414_ok : checkHereWit certSigmaS1Tbl st_1668 1 [T] h414 = true := rfl
private def t415 : ShortTree := (PL 4 0)
private theorem t415_ok : checkShortTree certSigmaS1Tbl st_1668 1 T [T,F] t415 = true := rfl
private def h417 : HereWit := (DF 4)
private theorem h417_ok : checkHereWit certSigmaS1Tbl st_1668 1 [T,T] h417 = true := rfl
private def h419 : HereWit := (DF 4)
private theorem h419_ok : checkHereWit certSigmaS1Tbl st_1668 1 [T,T,F] h419 = true := rfl
private def h421 : HereWit := (DF 2)
private theorem h421_ok : checkHereWit certSigmaS1Tbl st_1668 1 [T,T,F,F] h421 = true := rfl
private def t422 : ShortTree := PF
private theorem t422_ok : checkShortTree certSigmaS1Tbl st_1668 1 T [T,T,F,F,F] t422 = true := rfl
private def t423 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (HS (SW 1654 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (DF 4)))) PF) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF) PF))
private theorem t423_ok : checkShortTree certSigmaS1Tbl st_1668 1 T [T,T,F,F,T] t423 = true := rfl
private def t420 : ShortTree := SN (some h421) t422 t423
private theorem t420_ok : checkShortTree certSigmaS1Tbl st_1668 1 T [T,T,F,F] t420 = true := checkShortTree_node_of h421_ok t422_ok t423_ok
private def t424 : ShortTree := PF
private theorem t424_ok : checkShortTree certSigmaS1Tbl st_1668 1 T [T,T,F,T] t424 = true := rfl
private def t418 : ShortTree := SN (some h419) t420 t424
private theorem t418_ok : checkShortTree certSigmaS1Tbl st_1668 1 T [T,T,F] t418 = true := checkShortTree_node_of h419_ok t420_ok t424_ok
private def t425 : ShortTree := PF
private theorem t425_ok : checkShortTree certSigmaS1Tbl st_1668 1 T [T,T,T] t425 = true := rfl
private def t416 : ShortTree := SN (some h417) t418 t425
private theorem t416_ok : checkShortTree certSigmaS1Tbl st_1668 1 T [T,T] t416 = true := checkShortTree_node_of h417_ok t418_ok t425_ok
private def t413 : ShortTree := SN (some h414) t415 t416
private theorem t413_ok : checkShortTree certSigmaS1Tbl st_1668 1 T [T] t413 = true := checkShortTree_node_of h414_ok t415_ok t416_ok
private def t411 : ShortTree := SN none t412 t413
private theorem t411_ok : checkShortTree certSigmaS1Tbl st_1668 1 T [] t411 = true := checkShortTree_node_of rfl t412_ok t413_ok
private theorem st_1668_ok : ∃ st mv, certSigmaS1Tbl.get 1668 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1668) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t411) rfl (checkSigmaMove_freeze_of rfl rfl t411_ok)

private def st_1669 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F] [F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F] [F,F,T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,T,F,F,T,F,F,T,F] [F,F,T,T,F,F,T,F,F,T,F])] 1)
private def t427 : ShortTree := (PL 4 0)
private theorem t427_ok : checkShortTree certSigmaS1Tbl st_1669 1 T [F] t427 = true := rfl
private def h429 : HereWit := (DF 4)
private theorem h429_ok : checkHereWit certSigmaS1Tbl st_1669 1 [T] h429 = true := rfl
private def t430 : ShortTree := (PL 4 0)
private theorem t430_ok : checkShortTree certSigmaS1Tbl st_1669 1 T [T,F] t430 = true := rfl
private def h432 : HereWit := (DF 4)
private theorem h432_ok : checkHereWit certSigmaS1Tbl st_1669 1 [T,T] h432 = true := rfl
private def h434 : HereWit := (DF 4)
private theorem h434_ok : checkHereWit certSigmaS1Tbl st_1669 1 [T,T,F] h434 = true := rfl
private def h436 : HereWit := (DF 2)
private theorem h436_ok : checkHereWit certSigmaS1Tbl st_1669 1 [T,T,F,F] h436 = true := rfl
private def t437 : ShortTree := PF
private theorem t437_ok : checkShortTree certSigmaS1Tbl st_1669 1 T [T,T,F,F,F] t437 = true := rfl
private def t438 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (HS (SW 1670 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (DF 4)))) PF) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF) PF))
private theorem t438_ok : checkShortTree certSigmaS1Tbl st_1669 1 T [T,T,F,F,T] t438 = true := rfl
private def t435 : ShortTree := SN (some h436) t437 t438
private theorem t435_ok : checkShortTree certSigmaS1Tbl st_1669 1 T [T,T,F,F] t435 = true := checkShortTree_node_of h436_ok t437_ok t438_ok
private def t439 : ShortTree := PF
private theorem t439_ok : checkShortTree certSigmaS1Tbl st_1669 1 T [T,T,F,T] t439 = true := rfl
private def t433 : ShortTree := SN (some h434) t435 t439
private theorem t433_ok : checkShortTree certSigmaS1Tbl st_1669 1 T [T,T,F] t433 = true := checkShortTree_node_of h434_ok t435_ok t439_ok
private def t440 : ShortTree := PF
private theorem t440_ok : checkShortTree certSigmaS1Tbl st_1669 1 T [T,T,T] t440 = true := rfl
private def t431 : ShortTree := SN (some h432) t433 t440
private theorem t431_ok : checkShortTree certSigmaS1Tbl st_1669 1 T [T,T] t431 = true := checkShortTree_node_of h432_ok t433_ok t440_ok
private def t428 : ShortTree := SN (some h429) t430 t431
private theorem t428_ok : checkShortTree certSigmaS1Tbl st_1669 1 T [T] t428 = true := checkShortTree_node_of h429_ok t430_ok t431_ok
private def t426 : ShortTree := SN none t427 t428
private theorem t426_ok : checkShortTree certSigmaS1Tbl st_1669 1 T [] t426 = true := checkShortTree_node_of rfl t427_ok t428_ok
private theorem st_1669_ok : ∃ st mv, certSigmaS1Tbl.get 1669 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1669) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t426) rfl (checkSigmaMove_freeze_of rfl rfl t426_ok)

private def sl20 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl20_ok : checkSigmaMoveSlice certSigmaS1Tbl 1670 sl20 = true := rfl

private def st_1671 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F,F,T,F] [F,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F,F,T,F] [F,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F,T,F,F,T,F] [F,T,F,F,T,T,F,F,T,F,F,T,F])] 1)
private def t441 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (DF 4)))) PF) PF))) (PL 6 1))) PF) PF)))
private theorem t441_ok : checkShortTree certSigmaS1Tbl st_1671 1 T [] t441 = true := rfl
private theorem st_1671_ok : ∃ st mv, certSigmaS1Tbl.get 1671 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1671) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t441) rfl (checkSigmaMove_freeze_of rfl rfl t441_ok)

private def st_1672 : SState := (SS [(SF [0] [] [F,T,F,F,T,T,F,F,T,F,F,T,F] [F,F,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,F,T,T,F,F,T,F,F,T,F] [F,F,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,F,T,T,F,F,T,F,F,T,F] [F,F,T,F,F,T,T,F,F,T,F,F,T,F])] 1)
private def t442 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (HS (SW 1673 0 2 0 0 [0,4,1,2,3,6,5]))))) PF) PF))) (PL 4 0))) PF) PF)))
private theorem t442_ok : checkShortTree certSigmaS1Tbl st_1672 1 T [] t442 = true := rfl
private theorem st_1672_ok : ∃ st mv, certSigmaS1Tbl.get 1672 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1672) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t442) rfl (checkSigmaMove_freeze_of rfl rfl t442_ok)

private def sl21 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl21_ok : checkSigmaMoveSlice certSigmaS1Tbl 1673 sl21 = true := rfl

private def st_1674 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T,F])] 1)
private def t443 : ShortTree := (SN none (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (HS (SW 1675 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) (PR 2 2))) PF) PF)) PF))) (PR 2 2)) (PR 4 0)))
private theorem t443_ok : checkShortTree certSigmaS1Tbl st_1674 1 F [] t443 = true := rfl
private theorem st_1674_ok : ∃ st mv, certSigmaS1Tbl.get 1674 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1674) (mv := MF 1 F (LS (SW 2051 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t443) rfl (checkSigmaMove_freeze_of rfl rfl t443_ok)

private def sl22 : List SigmaMove := [
  (MF 0 F (LS (SW 2052 0 1 0 0 [0,1,2,3,4,5,6])) (SN none (PR 1 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (PR 0 0))) (PR 0 0)) (PR 0 0))))
]
private theorem sl22_ok : checkSigmaMoveSlice certSigmaS1Tbl 1675 sl22 = true := rfl

private def st_1676 : SState := (SS [(SF [0] [] [T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F] [F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F] [F,T,T,F,F,T,F])] 1)
private def h446 : HereWit := (DF 2)
private theorem h446_ok : checkHereWit certSigmaS1Tbl st_1676 1 [F] h446 = true := rfl
private def t447 : ShortTree := (PL 2 1)
private theorem t447_ok : checkShortTree certSigmaS1Tbl st_1676 1 T [F,F] t447 = true := rfl
private def h449 : HereWit := (DF 6)
private theorem h449_ok : checkHereWit certSigmaS1Tbl st_1676 1 [F,T] h449 = true := rfl
private def t450 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (HS (SW 1647 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (HS (SW 1657 0 2 0 0 [4,0,2,1,3,5,6]))) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF))) PF) PF)))
private theorem t450_ok : checkShortTree certSigmaS1Tbl st_1676 1 T [F,T,F] t450 = true := rfl
private def t451 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (DF 4)))) (PL 4 0))) (PL 2 1)) (PL 2 1))) PF) PF)
private theorem t451_ok : checkShortTree certSigmaS1Tbl st_1676 1 T [F,T,T] t451 = true := rfl
private def t448 : ShortTree := SN (some h449) t450 t451
private theorem t448_ok : checkShortTree certSigmaS1Tbl st_1676 1 T [F,T] t448 = true := checkShortTree_node_of h449_ok t450_ok t451_ok
private def t445 : ShortTree := SN (some h446) t447 t448
private theorem t445_ok : checkShortTree certSigmaS1Tbl st_1676 1 T [F] t445 = true := checkShortTree_node_of h446_ok t447_ok t448_ok
private def t452 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SL (HS (SW 1675 0 2 0 0 [0,4,1,2,3,6,5])))) PF) PF)) PF) PF))) PF) PF))
private theorem t452_ok : checkShortTree certSigmaS1Tbl st_1676 1 T [T] t452 = true := rfl
private def t444 : ShortTree := SN none t445 t452
private theorem t444_ok : checkShortTree certSigmaS1Tbl st_1676 1 T [] t444 = true := checkShortTree_node_of rfl t445_ok t452_ok
private theorem st_1676_ok : ∃ st mv, certSigmaS1Tbl.get 1676 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1676) (mv := MF 1 T (LS (SW 2053 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t444) rfl (checkSigmaMove_freeze_of rfl rfl t444_ok)

private def st_1677 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F])] 1)
private def h455 : HereWit := (DF 2)
private theorem h455_ok : checkHereWit certSigmaS1Tbl st_1677 1 [F] h455 = true := rfl
private def t456 : ShortTree := (PL 2 1)
private theorem t456_ok : checkShortTree certSigmaS1Tbl st_1677 1 T [F,F] t456 = true := rfl
private def h458 : HereWit := (DF 4)
private theorem h458_ok : checkHereWit certSigmaS1Tbl st_1677 1 [F,T] h458 = true := rfl
private def t459 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (HS (SW 1678 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (HS (SW 1679 0 2 0 0 [4,0,2,1,3,5,6]))) (SL (DF 4)) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 6))) PF) PF))) PF) PF)))
private theorem t459_ok : checkShortTree certSigmaS1Tbl st_1677 1 T [F,T,F] t459 = true := rfl
private def t460 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (DF 4)))) (PL 4 0))) (PL 2 1)) (PL 2 1))) PF) PF)
private theorem t460_ok : checkShortTree certSigmaS1Tbl st_1677 1 T [F,T,T] t460 = true := rfl
private def t457 : ShortTree := SN (some h458) t459 t460
private theorem t457_ok : checkShortTree certSigmaS1Tbl st_1677 1 T [F,T] t457 = true := checkShortTree_node_of h458_ok t459_ok t460_ok
private def t454 : ShortTree := SN (some h455) t456 t457
private theorem t454_ok : checkShortTree certSigmaS1Tbl st_1677 1 T [F] t454 = true := checkShortTree_node_of h455_ok t456_ok t457_ok
private def t461 : ShortTree := (PL 6 1)
private theorem t461_ok : checkShortTree certSigmaS1Tbl st_1677 1 T [T] t461 = true := rfl
private def t453 : ShortTree := SN none t454 t461
private theorem t453_ok : checkShortTree certSigmaS1Tbl st_1677 1 T [] t453 = true := checkShortTree_node_of rfl t454_ok t461_ok
private theorem st_1677_ok : ∃ st mv, certSigmaS1Tbl.get 1677 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1677) (mv := MF 1 T (LS (SW 2054 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t453) rfl (checkSigmaMove_freeze_of rfl rfl t453_ok)

private def st_1678 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,T,T,F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F] [F,F,T,T,F,F,T,F])] 0)
private def h464 : HereWit := (DF 0)
private theorem h464_ok : checkHereWit certSigmaS1Tbl st_1678 0 [F] h464 = true := rfl
private def t465 : ShortTree := (PL 0 0)
private theorem t465_ok : checkShortTree certSigmaS1Tbl st_1678 0 T [F,F] t465 = true := rfl
private def h467 : HereWit := (DF 0)
private theorem h467_ok : checkHereWit certSigmaS1Tbl st_1678 0 [F,T] h467 = true := rfl
private def t468 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 3))) PF) PF))) PF) PF)))
private theorem t468_ok : checkShortTree certSigmaS1Tbl st_1678 0 T [F,T,F] t468 = true := rfl
private def t469 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 1)))) (PL 1 0))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t469_ok : checkShortTree certSigmaS1Tbl st_1678 0 T [F,T,T] t469 = true := rfl
private def t466 : ShortTree := SN (some h467) t468 t469
private theorem t466_ok : checkShortTree certSigmaS1Tbl st_1678 0 T [F,T] t466 = true := checkShortTree_node_of h467_ok t468_ok t469_ok
private def t463 : ShortTree := SN (some h464) t465 t466
private theorem t463_ok : checkShortTree certSigmaS1Tbl st_1678 0 T [F] t463 = true := checkShortTree_node_of h464_ok t465_ok t466_ok
private def t470 : ShortTree := (PL 0 0)
private theorem t470_ok : checkShortTree certSigmaS1Tbl st_1678 0 T [T] t470 = true := rfl
private def t462 : ShortTree := SN none t463 t470
private theorem t462_ok : checkShortTree certSigmaS1Tbl st_1678 0 T [] t462 = true := checkShortTree_node_of rfl t463_ok t470_ok
private theorem st_1678_ok : ∃ st mv, certSigmaS1Tbl.get 1678 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1678) (mv := MF 0 T (LS (SW 2055 0 1 0 0 [0,1,2,3,4,5,6])) t462) rfl (checkSigmaMove_freeze_of rfl rfl t462_ok)

private def sl23 : List SigmaMove := [
  (MF 0 T (LS (SW 2056 0 1 0 0 [0,1,2,3,4,5,6])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (PL 1 0))) (PL 0 0)) (PL 0 0))) PF) PF))) (PL 0 0)))
]
private theorem sl23_ok : checkSigmaMoveSlice certSigmaS1Tbl 1679 sl23 = true := rfl

private def st_1680 : SState := (SS [(SF [0] [] [T,F,F,T,T,F,F,T,F] [F,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,T,F,F,T,F] [F,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,T,F,F,T,F] [F,T,F,F,T,T,F,F,T,F])] 1)
private def t471 : ShortTree := (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 4)) PF))) (PL 6 1))) PF) PF))) (PL 6 1))) (PL 4 0))
private theorem t471_ok : checkShortTree certSigmaS1Tbl st_1680 1 T [] t471 = true := rfl
private theorem st_1680_ok : ∃ st mv, certSigmaS1Tbl.get 1680 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1680) (mv := MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])) t471) rfl (checkSigmaMove_freeze_of rfl rfl t471_ok)

private def st_1681 : SState := (SS [(SF [0] [] [F,T,F,F,T,T,F,F,T,F] [F,F,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,F,T,T,F,F,T,F] [F,F,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,F,T,T,F,F,T,F] [F,F,T,F,F,T,T,F,F,T,F])] 1)
private def t472 : ShortTree := (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 4)) PF))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0))
private theorem t472_ok : checkShortTree certSigmaS1Tbl st_1681 1 T [] t472 = true := rfl
private theorem st_1681_ok : ∃ st mv, certSigmaS1Tbl.get 1681 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1681) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t472) rfl (checkSigmaMove_freeze_of rfl rfl t472_ok)

private def st_1682 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,F,F,T,T,F,F,T,F])] 1)
private def t473 : ShortTree := (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (HS (SW 1658 0 2 0 0 [4,0,2,1,3,5,6]))) PF))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0))
private theorem t473_ok : checkShortTree certSigmaS1Tbl st_1682 1 T [] t473 = true := rfl
private theorem st_1682_ok : ∃ st mv, certSigmaS1Tbl.get 1682 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1682) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t473) rfl (checkSigmaMove_freeze_of rfl rfl t473_ok)

private def st_1683 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F])] 1)
private def t475 : ShortTree := (PR 4 0)
private theorem t475_ok : checkShortTree certSigmaS1Tbl st_1683 1 F [F] t475 = true := rfl
private def h477 : HereWit := (DF 4)
private theorem h477_ok : checkHereWit certSigmaS1Tbl st_1683 1 [T] h477 = true := rfl
private def h479 : HereWit := (HS (SW 1661 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h479_ok : checkHereWit certSigmaS1Tbl st_1683 1 [F,T] h479 = true := rfl
private def h481 : HereWit := (DF 2)
private theorem h481_ok : checkHereWit certSigmaS1Tbl st_1683 1 [F,F,T] h481 = true := rfl
private def t482 : ShortTree := PF
private theorem t482_ok : checkShortTree certSigmaS1Tbl st_1683 1 F [F,F,F,T] t482 = true := rfl
private def h484 : HereWit := (DF 4)
private theorem h484_ok : checkHereWit certSigmaS1Tbl st_1683 1 [T,F,F,T] h484 = true := rfl
private def t485 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SL (DF 4)))) PF) PF))) PF)
private theorem t485_ok : checkShortTree certSigmaS1Tbl st_1683 1 F [F,T,F,F,T] t485 = true := rfl
private def t486 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (HS (SW 1684 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) (PR 2 2))) PF) PF)) PF)
private theorem t486_ok : checkShortTree certSigmaS1Tbl st_1683 1 F [T,T,F,F,T] t486 = true := rfl
private def t483 : ShortTree := SN (some h484) t485 t486
private theorem t483_ok : checkShortTree certSigmaS1Tbl st_1683 1 F [T,F,F,T] t483 = true := checkShortTree_node_of h484_ok t485_ok t486_ok
private def t480 : ShortTree := SN (some h481) t482 t483
private theorem t480_ok : checkShortTree certSigmaS1Tbl st_1683 1 F [F,F,T] t480 = true := checkShortTree_node_of h481_ok t482_ok t483_ok
private def t487 : ShortTree := (PR 2 2)
private theorem t487_ok : checkShortTree certSigmaS1Tbl st_1683 1 F [T,F,T] t487 = true := rfl
private def t478 : ShortTree := SN (some h479) t480 t487
private theorem t478_ok : checkShortTree certSigmaS1Tbl st_1683 1 F [F,T] t478 = true := checkShortTree_node_of h479_ok t480_ok t487_ok
private def t488 : ShortTree := (PR 4 0)
private theorem t488_ok : checkShortTree certSigmaS1Tbl st_1683 1 F [T,T] t488 = true := rfl
private def t476 : ShortTree := SN (some h477) t478 t488
private theorem t476_ok : checkShortTree certSigmaS1Tbl st_1683 1 F [T] t476 = true := checkShortTree_node_of h477_ok t478_ok t488_ok
private def t474 : ShortTree := SN none t475 t476
private theorem t474_ok : checkShortTree certSigmaS1Tbl st_1683 1 F [] t474 = true := checkShortTree_node_of rfl t475_ok t476_ok
private theorem st_1683_ok : ∃ st mv, certSigmaS1Tbl.get 1683 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1683) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t474) rfl (checkSigmaMove_freeze_of rfl rfl t474_ok)

private def sl24 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl24_ok : checkSigmaMoveSlice certSigmaS1Tbl 1684 sl24 = true := rfl

private def st_1685 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,T,T,F,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,T,F,F,T,F])] 1)
private def h491 : HereWit := (DF 2)
private theorem h491_ok : checkHereWit certSigmaS1Tbl st_1685 1 [F] h491 = true := rfl
private def t492 : ShortTree := (PR 2 2)
private theorem t492_ok : checkShortTree certSigmaS1Tbl st_1685 1 F [F,F] t492 = true := rfl
private def h494 : HereWit := (DF 4)
private theorem h494_ok : checkHereWit certSigmaS1Tbl st_1685 1 [T,F] h494 = true := rfl
private def t495 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF))) (PR 2 2)) PF))) PF)
private theorem t495_ok : checkShortTree certSigmaS1Tbl st_1685 1 F [F,T,F] t495 = true := rfl
private def t496 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (HS (SW 1646 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (DF 4)))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t496_ok : checkShortTree certSigmaS1Tbl st_1685 1 F [T,T,F] t496 = true := rfl
private def t493 : ShortTree := SN (some h494) t495 t496
private theorem t493_ok : checkShortTree certSigmaS1Tbl st_1685 1 F [T,F] t493 = true := checkShortTree_node_of h494_ok t495_ok t496_ok
private def t490 : ShortTree := SN (some h491) t492 t493
private theorem t490_ok : checkShortTree certSigmaS1Tbl st_1685 1 F [F] t490 = true := checkShortTree_node_of h491_ok t492_ok t493_ok
private def t497 : ShortTree := (PR 4 0)
private theorem t497_ok : checkShortTree certSigmaS1Tbl st_1685 1 F [T] t497 = true := rfl
private def t489 : ShortTree := SN none t490 t497
private theorem t489_ok : checkShortTree certSigmaS1Tbl st_1685 1 F [] t489 = true := checkShortTree_node_of rfl t490_ok t497_ok
private theorem st_1685_ok : ∃ st mv, certSigmaS1Tbl.get 1685 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1685) (mv := MF 1 F (LD (BP 0 [(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t489) rfl (checkSigmaMove_freeze_of rfl rfl t489_ok)

private def st_1686 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F])] 1)
private def t499 : ShortTree := (PR 4 0)
private theorem t499_ok : checkShortTree certSigmaS1Tbl st_1686 1 F [F] t499 = true := rfl
private def h501 : HereWit := (DF 4)
private theorem h501_ok : checkHereWit certSigmaS1Tbl st_1686 1 [T] h501 = true := rfl
private def t502 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 4)) PF)) PF))) (PR 4 0)) PF))) (PR 2 2))
private theorem t502_ok : checkShortTree certSigmaS1Tbl st_1686 1 F [F,T] t502 = true := rfl
private def t503 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (HS (SW 1687 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (HS (SW 1688 0 2 0 0 [0,4,1,2,3,6,5]))) PF))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t503_ok : checkShortTree certSigmaS1Tbl st_1686 1 F [T,T] t503 = true := rfl
private def t500 : ShortTree := SN (some h501) t502 t503
private theorem t500_ok : checkShortTree certSigmaS1Tbl st_1686 1 F [T] t500 = true := checkShortTree_node_of h501_ok t502_ok t503_ok
private def t498 : ShortTree := SN none t499 t500
private theorem t498_ok : checkShortTree certSigmaS1Tbl st_1686 1 F [] t498 = true := checkShortTree_node_of rfl t499_ok t500_ok
private theorem st_1686_ok : ∃ st mv, certSigmaS1Tbl.get 1686 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1686) (mv := MF 1 F (LS (SW 2057 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t498) rfl (checkSigmaMove_freeze_of rfl rfl t498_ok)

private def st_1687 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,T,T,F]] [] [F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F])] 0)
private def h506 : HereWit := (DF 0)
private theorem h506_ok : checkHereWit certSigmaS1Tbl st_1687 0 [F] h506 = true := rfl
private def t507 : ShortTree := (PL 0 0)
private theorem t507_ok : checkShortTree certSigmaS1Tbl st_1687 0 T [F,F] t507 = true := rfl
private def h509 : HereWit := (DF 0)
private theorem h509_ok : checkHereWit certSigmaS1Tbl st_1687 0 [F,T] h509 = true := rfl
private def t510 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF) PF))) PF) PF)))
private theorem t510_ok : checkShortTree certSigmaS1Tbl st_1687 0 T [F,T,F] t510 = true := rfl
private def t511 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (HS (SW 2059 1 0 0 0 [1,2,0]))))) (PL 1 0))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t511_ok : checkShortTree certSigmaS1Tbl st_1687 0 T [F,T,T] t511 = true := rfl
private def t508 : ShortTree := SN (some h509) t510 t511
private theorem t508_ok : checkShortTree certSigmaS1Tbl st_1687 0 T [F,T] t508 = true := checkShortTree_node_of h509_ok t510_ok t511_ok
private def t505 : ShortTree := SN (some h506) t507 t508
private theorem t505_ok : checkShortTree certSigmaS1Tbl st_1687 0 T [F] t505 = true := checkShortTree_node_of h506_ok t507_ok t508_ok
private def t512 : ShortTree := (PL 0 0)
private theorem t512_ok : checkShortTree certSigmaS1Tbl st_1687 0 T [T] t512 = true := rfl
private def t504 : ShortTree := SN none t505 t512
private theorem t504_ok : checkShortTree certSigmaS1Tbl st_1687 0 T [] t504 = true := checkShortTree_node_of rfl t505_ok t512_ok
private theorem st_1687_ok : ∃ st mv, certSigmaS1Tbl.get 1687 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1687) (mv := MF 0 T (LS (SW 2058 0 1 0 0 [0,1,2,3,4,5,6])) t504) rfl (checkSigmaMove_freeze_of rfl rfl t504_ok)

private def st_1688 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F])] 0)
private def t514 : ShortTree := (PR 0 0)
private theorem t514_ok : checkShortTree certSigmaS1Tbl st_1688 0 F [F] t514 = true := rfl
private def h516 : HereWit := (DF 0)
private theorem h516_ok : checkHereWit certSigmaS1Tbl st_1688 0 [T] h516 = true := rfl
private def t517 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF))) (PR 0 0)) PF))) (PR 0 0))
private theorem t517_ok : checkShortTree certSigmaS1Tbl st_1688 0 F [F,T] t517 = true := rfl
private def t518 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (HS (SW 2059 1 0 0 0 [0,1,2]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (PR 0 0))) PF) PF)) PF)
private theorem t518_ok : checkShortTree certSigmaS1Tbl st_1688 0 F [T,T] t518 = true := rfl
private def t515 : ShortTree := SN (some h516) t517 t518
private theorem t515_ok : checkShortTree certSigmaS1Tbl st_1688 0 F [T] t515 = true := checkShortTree_node_of h516_ok t517_ok t518_ok
private def t513 : ShortTree := SN none t514 t515
private theorem t513_ok : checkShortTree certSigmaS1Tbl st_1688 0 F [] t513 = true := checkShortTree_node_of rfl t514_ok t515_ok
private theorem st_1688_ok : ∃ st mv, certSigmaS1Tbl.get 1688 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1688) (mv := MF 0 F (LS (SW 2060 0 1 0 0 [0,1,2,3,4,5,6])) t513) rfl (checkSigmaMove_freeze_of rfl rfl t513_ok)

private def st_1689 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,F])] 1)
private def t519 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (HS (SW 1620 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF) PF))) PF) PF)))
private theorem t519_ok : checkShortTree certSigmaS1Tbl st_1689 1 T [] t519 = true := rfl
private theorem st_1689_ok : ∃ st mv, certSigmaS1Tbl.get 1689 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1689) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t519) rfl (checkSigmaMove_freeze_of rfl rfl t519_ok)

private def st_1690 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,F])] 1)
private def t520 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (HS (SW 1684 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF) PF))) PF) PF)))
private theorem t520_ok : checkShortTree certSigmaS1Tbl st_1690 1 T [] t520 = true := rfl
private theorem st_1690_ok : ∃ st mv, certSigmaS1Tbl.get 1690 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1690) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t520) rfl (checkSigmaMove_freeze_of rfl rfl t520_ok)

private def st_1691 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,F] [F,T,F,F,T,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,F] [F,T,F,F,T,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,F] [F,T,F,F,T,F,T,T,F,F,T,F])] 1)
private def t521 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (HS (SW 1636 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF) PF))) PF) PF)))
private theorem t521_ok : checkShortTree certSigmaS1Tbl st_1691 1 T [] t521 = true := rfl
private theorem st_1691_ok : ∃ st mv, certSigmaS1Tbl.get 1691 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1691) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t521) rfl (checkSigmaMove_freeze_of rfl rfl t521_ok)

private def st_1692 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T,T,F,F,T,F] [F,F,T,F,F,T,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F,F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,F,T,F,T,T,F,F,T,F] [F,F,T,F,F,T,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,F,T,F,T,T,F,F,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,F,T,F,T,T,F,F,T,F] [F,F,T,F,F,T,F,T,T,F,F,T,F])] 1)
private def t522 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (HS (SW 1693 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF) PF))) PF) PF)))
private theorem t522_ok : checkShortTree certSigmaS1Tbl st_1692 1 T [] t522 = true := rfl
private theorem st_1692_ok : ∃ st mv, certSigmaS1Tbl.get 1692 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1692) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t522) rfl (checkSigmaMove_freeze_of rfl rfl t522_ok)

private def sl25 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl25_ok : checkSigmaMoveSlice certSigmaS1Tbl 1693 sl25 = true := rfl

private def st_1694 : SState := (SS [(SF [0] [] [T,T,F] [F,T,T,F]),(SF [0,0] [[F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F] [F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F] [F,T,T,F])] 1)
private def h525 : HereWit := (DF 2)
private theorem h525_ok : checkHereWit certSigmaS1Tbl st_1694 1 [F] h525 = true := rfl
private def t526 : ShortTree := (PL 2 1)
private theorem t526_ok : checkShortTree certSigmaS1Tbl st_1694 1 T [F,F] t526 = true := rfl
private def h528 : HereWit := (HS (SW 1662 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h528_ok : checkHereWit certSigmaS1Tbl st_1694 1 [F,T] h528 = true := rfl
private def h530 : HereWit := (HS (SW 1608 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h530_ok : checkHereWit certSigmaS1Tbl st_1694 1 [F,T,F] h530 = true := rfl
private def h532 : HereWit := (DF 2)
private theorem h532_ok : checkHereWit certSigmaS1Tbl st_1694 1 [F,T,F,F] h532 = true := rfl
private def t533 : ShortTree := PF
private theorem t533_ok : checkShortTree certSigmaS1Tbl st_1694 1 T [F,T,F,F,F] t533 = true := rfl
private def t534 : ShortTree := (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 6)) (SL (DF 2)) (SL (DF 4)))) PF) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 6))) PF) PF)) PF) PF))
private theorem t534_ok : checkShortTree certSigmaS1Tbl st_1694 1 T [F,T,F,F,T] t534 = true := rfl
private def t531 : ShortTree := SN (some h532) t533 t534
private theorem t531_ok : checkShortTree certSigmaS1Tbl st_1694 1 T [F,T,F,F] t531 = true := checkShortTree_node_of h532_ok t533_ok t534_ok
private def t535 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF))) PF) PF))
private theorem t535_ok : checkShortTree certSigmaS1Tbl st_1694 1 T [F,T,F,T] t535 = true := rfl
private def t529 : ShortTree := SN (some h530) t531 t535
private theorem t529_ok : checkShortTree certSigmaS1Tbl st_1694 1 T [F,T,F] t529 = true := checkShortTree_node_of h530_ok t531_ok t535_ok
private def t536 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (DF 4)))) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) PF))) (PL 2 1)) (PL 2 1))) PF) PF)
private theorem t536_ok : checkShortTree certSigmaS1Tbl st_1694 1 T [F,T,T] t536 = true := rfl
private def t527 : ShortTree := SN (some h528) t529 t536
private theorem t527_ok : checkShortTree certSigmaS1Tbl st_1694 1 T [F,T] t527 = true := checkShortTree_node_of h528_ok t529_ok t536_ok
private def t524 : ShortTree := SN (some h525) t526 t527
private theorem t524_ok : checkShortTree certSigmaS1Tbl st_1694 1 T [F] t524 = true := checkShortTree_node_of h525_ok t526_ok t527_ok
private def t537 : ShortTree := (PL 4 0)
private theorem t537_ok : checkShortTree certSigmaS1Tbl st_1694 1 T [T] t537 = true := rfl
private def t523 : ShortTree := SN none t524 t537
private theorem t523_ok : checkShortTree certSigmaS1Tbl st_1694 1 T [] t523 = true := checkShortTree_node_of rfl t524_ok t537_ok
private theorem st_1694_ok : ∃ st mv, certSigmaS1Tbl.get 1694 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1694) (mv := MF 1 T (LD (BP 0 [(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4)]),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t523) rfl (checkSigmaMove_freeze_of rfl rfl t523_ok)

private def st_1695 : SState := (SS [(SF [0] [] [F,T,T,F] [F,F,T,T,F]),(SF [0,0] [[F,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F] [F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,T,F] [F,F,T,T,F])] 1)
private def h540 : HereWit := (DF 2)
private theorem h540_ok : checkHereWit certSigmaS1Tbl st_1695 1 [F] h540 = true := rfl
private def t541 : ShortTree := (PL 2 1)
private theorem t541_ok : checkShortTree certSigmaS1Tbl st_1695 1 T [F,F] t541 = true := rfl
private def h543 : HereWit := (HS (SW 1663 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h543_ok : checkHereWit certSigmaS1Tbl st_1695 1 [F,T] h543 = true := rfl
private def h545 : HereWit := (DF 4)
private theorem h545_ok : checkHereWit certSigmaS1Tbl st_1695 1 [F,T,F] h545 = true := rfl
private def h547 : HereWit := (DF 2)
private theorem h547_ok : checkHereWit certSigmaS1Tbl st_1695 1 [F,T,F,F] h547 = true := rfl
private def t548 : ShortTree := PF
private theorem t548_ok : checkShortTree certSigmaS1Tbl st_1695 1 T [F,T,F,F,F] t548 = true := rfl
private def t549 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (SL (DF 4)))) PF) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF) PF))
private theorem t549_ok : checkShortTree certSigmaS1Tbl st_1695 1 T [F,T,F,F,T] t549 = true := rfl
private def t546 : ShortTree := SN (some h547) t548 t549
private theorem t546_ok : checkShortTree certSigmaS1Tbl st_1695 1 T [F,T,F,F] t546 = true := checkShortTree_node_of h547_ok t548_ok t549_ok
private def t550 : ShortTree := (PL 6 1)
private theorem t550_ok : checkShortTree certSigmaS1Tbl st_1695 1 T [F,T,F,T] t550 = true := rfl
private def t544 : ShortTree := SN (some h545) t546 t550
private theorem t544_ok : checkShortTree certSigmaS1Tbl st_1695 1 T [F,T,F] t544 = true := checkShortTree_node_of h545_ok t546_ok t550_ok
private def t551 : ShortTree := (PL 6 1)
private theorem t551_ok : checkShortTree certSigmaS1Tbl st_1695 1 T [F,T,T] t551 = true := rfl
private def t542 : ShortTree := SN (some h543) t544 t551
private theorem t542_ok : checkShortTree certSigmaS1Tbl st_1695 1 T [F,T] t542 = true := checkShortTree_node_of h543_ok t544_ok t551_ok
private def t539 : ShortTree := SN (some h540) t541 t542
private theorem t539_ok : checkShortTree certSigmaS1Tbl st_1695 1 T [F] t539 = true := checkShortTree_node_of h540_ok t541_ok t542_ok
private def t552 : ShortTree := (PL 4 0)
private theorem t552_ok : checkShortTree certSigmaS1Tbl st_1695 1 T [T] t552 = true := rfl
private def t538 : ShortTree := SN none t539 t552
private theorem t538_ok : checkShortTree certSigmaS1Tbl st_1695 1 T [] t538 = true := checkShortTree_node_of rfl t539_ok t552_ok
private theorem st_1695_ok : ∃ st mv, certSigmaS1Tbl.get 1695 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1695) (mv := MF 1 T (LD (BP 0 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(BP 1 [(DG 6 0),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 2 0),(BP 1 [(DG 6 0),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t538) rfl (checkSigmaMove_freeze_of rfl rfl t538_ok)

private def st_1696 : SState := (SS [(SF [0] [] [T,F,F,T,T,F] [F,T,F,F,T,T,F]),(SF [0,0] [[F,T,F,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,T,F] [F,T,F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,T,F] [F,T,F,F,T,T,F])] 1)
private def t553 : ShortTree := (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (PL 6 1))) PF) PF))) (PL 6 1))) (PL 4 0)) (PL 4 0))) (PL 4 0))
private theorem t553_ok : checkShortTree certSigmaS1Tbl st_1696 1 T [] t553 = true := rfl
private theorem st_1696_ok : ∃ st mv, certSigmaS1Tbl.get 1696 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1696) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t553) rfl (checkSigmaMove_freeze_of rfl rfl t553_ok)

private def sl26 : List SigmaMove := [
  (MF 1 T (LS (SW 2061 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0)))
]
private theorem sl26_ok : checkSigmaMoveSlice certSigmaS1Tbl 1697 sl26 = true := rfl

private def st_1698 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,T,F] [F,T,T,F,F,T,F,F,T,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,F,T,T,F] [F,T,T,F,F,T,F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F,F,T,T,F] [F,T,T,F,F,T,F,F,T,T,F])] 1)
private def t554 : ShortTree := (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0))
private theorem t554_ok : checkShortTree certSigmaS1Tbl st_1698 1 T [] t554 = true := rfl
private theorem st_1698_ok : ∃ st mv, certSigmaS1Tbl.get 1698 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1698) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t554) rfl (checkSigmaMove_freeze_of rfl rfl t554_ok)

private def st_1699 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,T,F,F,T,F,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,T,F])] 1)
private def t555 : ShortTree := (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0))
private theorem t555_ok : checkShortTree certSigmaS1Tbl st_1699 1 T [] t555 = true := rfl
private theorem st_1699_ok : ∃ st mv, certSigmaS1Tbl.get 1699 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1699) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t555) rfl (checkSigmaMove_freeze_of rfl rfl t555_ok)

private def st_1700 : SState := (SS [(SF [0] [] [T,T,F,F,T,T,F] [F,T,T,F,F,T,T,F]),(SF [0,0] [[F,T,T,F,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,T,F] [F,T,T,F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,T,F] [F,T,T,F,F,T,T,F])] 1)
private def h558 : HereWit := (DF 2)
private theorem h558_ok : checkHereWit certSigmaS1Tbl st_1700 1 [F] h558 = true := rfl
private def t559 : ShortTree := (PL 2 1)
private theorem t559_ok : checkShortTree certSigmaS1Tbl st_1700 1 T [F,F] t559 = true := rfl
private def h561 : HereWit := (DF 4)
private theorem h561_ok : checkHereWit certSigmaS1Tbl st_1700 1 [F,T] h561 = true := rfl
private def h563 : HereWit := (DF 4)
private theorem h563_ok : checkHereWit certSigmaS1Tbl st_1700 1 [F,T,F] h563 = true := rfl
private def h565 : HereWit := (DF 2)
private theorem h565_ok : checkHereWit certSigmaS1Tbl st_1700 1 [F,T,F,F] h565 = true := rfl
private def t566 : ShortTree := PF
private theorem t566_ok : checkShortTree certSigmaS1Tbl st_1700 1 T [F,T,F,F,F] t566 = true := rfl
private def h568 : HereWit := (DF 6)
private theorem h568_ok : checkHereWit certSigmaS1Tbl st_1700 1 [F,T,F,F,T] h568 = true := rfl
private def t569 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (HS (SW 1693 0 2 0 0 [4,0,2,1,3,5,6]))) (SL (DF 2)) (SL (DF 4)))) PF) PF)))
private theorem t569_ok : checkShortTree certSigmaS1Tbl st_1700 1 T [F,T,F,F,T,F] t569 = true := rfl
private def t570 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF) PF)
private theorem t570_ok : checkShortTree certSigmaS1Tbl st_1700 1 T [F,T,F,F,T,T] t570 = true := rfl
private def t567 : ShortTree := SN (some h568) t569 t570
private theorem t567_ok : checkShortTree certSigmaS1Tbl st_1700 1 T [F,T,F,F,T] t567 = true := checkShortTree_node_of h568_ok t569_ok t570_ok
private def t564 : ShortTree := SN (some h565) t566 t567
private theorem t564_ok : checkShortTree certSigmaS1Tbl st_1700 1 T [F,T,F,F] t564 = true := checkShortTree_node_of h565_ok t566_ok t567_ok
private def t571 : ShortTree := (PL 4 0)
private theorem t571_ok : checkShortTree certSigmaS1Tbl st_1700 1 T [F,T,F,T] t571 = true := rfl
private def t562 : ShortTree := SN (some h563) t564 t571
private theorem t562_ok : checkShortTree certSigmaS1Tbl st_1700 1 T [F,T,F] t562 = true := checkShortTree_node_of h563_ok t564_ok t571_ok
private def t572 : ShortTree := (PL 4 0)
private theorem t572_ok : checkShortTree certSigmaS1Tbl st_1700 1 T [F,T,T] t572 = true := rfl
private def t560 : ShortTree := SN (some h561) t562 t572
private theorem t560_ok : checkShortTree certSigmaS1Tbl st_1700 1 T [F,T] t560 = true := checkShortTree_node_of h561_ok t562_ok t572_ok
private def t557 : ShortTree := SN (some h558) t559 t560
private theorem t557_ok : checkShortTree certSigmaS1Tbl st_1700 1 T [F] t557 = true := checkShortTree_node_of h558_ok t559_ok t560_ok
private def t573 : ShortTree := (PL 4 0)
private theorem t573_ok : checkShortTree certSigmaS1Tbl st_1700 1 T [T] t573 = true := rfl
private def t556 : ShortTree := SN none t557 t573
private theorem t556_ok : checkShortTree certSigmaS1Tbl st_1700 1 T [] t556 = true := checkShortTree_node_of rfl t557_ok t573_ok
private theorem st_1700_ok : ∃ st mv, certSigmaS1Tbl.get 1700 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1700) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t556) rfl (checkSigmaMove_freeze_of rfl rfl t556_ok)

private def st_1701 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,T,F] [F,T,F,T,T,F,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,T,F] [F,T,F,T,T,F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,T,T,F,F,T,T,F] [F,T,F,T,T,F,F,T,T,F])] 1)
private def h576 : HereWit := (DF 2)
private theorem h576_ok : checkHereWit certSigmaS1Tbl st_1701 1 [F] h576 = true := rfl
private def t577 : ShortTree := (PL 2 1)
private theorem t577_ok : checkShortTree certSigmaS1Tbl st_1701 1 T [F,F] t577 = true := rfl
private def h579 : HereWit := (DF 4)
private theorem h579_ok : checkHereWit certSigmaS1Tbl st_1701 1 [F,T] h579 = true := rfl
private def h581 : HereWit := (HS (SW 1609 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h581_ok : checkHereWit certSigmaS1Tbl st_1701 1 [F,T,F] h581 = true := rfl
private def h583 : HereWit := (DF 2)
private theorem h583_ok : checkHereWit certSigmaS1Tbl st_1701 1 [F,T,F,F] h583 = true := rfl
private def t584 : ShortTree := PF
private theorem t584_ok : checkShortTree certSigmaS1Tbl st_1701 1 T [F,T,F,F,F] t584 = true := rfl
private def h586 : HereWit := (DF 4)
private theorem h586_ok : checkHereWit certSigmaS1Tbl st_1701 1 [F,T,F,F,T] h586 = true := rfl
private def t587 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (HS (SW 1651 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (SL (DF 4)))) PF) PF)))
private theorem t587_ok : checkShortTree certSigmaS1Tbl st_1701 1 T [F,T,F,F,T,F] t587 = true := rfl
private def t588 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF) PF)
private theorem t588_ok : checkShortTree certSigmaS1Tbl st_1701 1 T [F,T,F,F,T,T] t588 = true := rfl
private def t585 : ShortTree := SN (some h586) t587 t588
private theorem t585_ok : checkShortTree certSigmaS1Tbl st_1701 1 T [F,T,F,F,T] t585 = true := checkShortTree_node_of h586_ok t587_ok t588_ok
private def t582 : ShortTree := SN (some h583) t584 t585
private theorem t582_ok : checkShortTree certSigmaS1Tbl st_1701 1 T [F,T,F,F] t582 = true := checkShortTree_node_of h583_ok t584_ok t585_ok
private def t589 : ShortTree := (PL 4 0)
private theorem t589_ok : checkShortTree certSigmaS1Tbl st_1701 1 T [F,T,F,T] t589 = true := rfl
private def t580 : ShortTree := SN (some h581) t582 t589
private theorem t580_ok : checkShortTree certSigmaS1Tbl st_1701 1 T [F,T,F] t580 = true := checkShortTree_node_of h581_ok t582_ok t589_ok
private def t590 : ShortTree := (PL 4 0)
private theorem t590_ok : checkShortTree certSigmaS1Tbl st_1701 1 T [F,T,T] t590 = true := rfl
private def t578 : ShortTree := SN (some h579) t580 t590
private theorem t578_ok : checkShortTree certSigmaS1Tbl st_1701 1 T [F,T] t578 = true := checkShortTree_node_of h579_ok t580_ok t590_ok
private def t575 : ShortTree := SN (some h576) t577 t578
private theorem t575_ok : checkShortTree certSigmaS1Tbl st_1701 1 T [F] t575 = true := checkShortTree_node_of h576_ok t577_ok t578_ok
private def t591 : ShortTree := (PL 4 0)
private theorem t591_ok : checkShortTree certSigmaS1Tbl st_1701 1 T [T] t591 = true := rfl
private def t574 : ShortTree := SN none t575 t591
private theorem t574_ok : checkShortTree certSigmaS1Tbl st_1701 1 T [] t574 = true := checkShortTree_node_of rfl t575_ok t591_ok
private theorem st_1701_ok : ∃ st mv, certSigmaS1Tbl.get 1701 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1701) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t574) rfl (checkSigmaMove_freeze_of rfl rfl t574_ok)

private def st_1702 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F] [F,F,T,F,T,T,F,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,T,F] [F,F,T,F,T,T,F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,T,T,F,F,T,T,F] [F,F,T,F,T,T,F,F,T,T,F])] 1)
private def h594 : HereWit := (DF 2)
private theorem h594_ok : checkHereWit certSigmaS1Tbl st_1702 1 [F] h594 = true := rfl
private def t595 : ShortTree := (PL 2 1)
private theorem t595_ok : checkShortTree certSigmaS1Tbl st_1702 1 T [F,F] t595 = true := rfl
private def h597 : HereWit := (HS (SW 1664 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h597_ok : checkHereWit certSigmaS1Tbl st_1702 1 [F,T] h597 = true := rfl
private def h599 : HereWit := (DF 4)
private theorem h599_ok : checkHereWit certSigmaS1Tbl st_1702 1 [F,T,F] h599 = true := rfl
private def h601 : HereWit := (DF 2)
private theorem h601_ok : checkHereWit certSigmaS1Tbl st_1702 1 [F,T,F,F] h601 = true := rfl
private def t602 : ShortTree := PF
private theorem t602_ok : checkShortTree certSigmaS1Tbl st_1702 1 T [F,T,F,F,F] t602 = true := rfl
private def h604 : HereWit := (DF 4)
private theorem h604_ok : checkHereWit certSigmaS1Tbl st_1702 1 [F,T,F,F,T] h604 = true := rfl
private def t605 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (HS (SW 1703 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (SL (DF 4)))) PF) PF)))
private theorem t605_ok : checkShortTree certSigmaS1Tbl st_1702 1 T [F,T,F,F,T,F] t605 = true := rfl
private def t606 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF) PF)
private theorem t606_ok : checkShortTree certSigmaS1Tbl st_1702 1 T [F,T,F,F,T,T] t606 = true := rfl
private def t603 : ShortTree := SN (some h604) t605 t606
private theorem t603_ok : checkShortTree certSigmaS1Tbl st_1702 1 T [F,T,F,F,T] t603 = true := checkShortTree_node_of h604_ok t605_ok t606_ok
private def t600 : ShortTree := SN (some h601) t602 t603
private theorem t600_ok : checkShortTree certSigmaS1Tbl st_1702 1 T [F,T,F,F] t600 = true := checkShortTree_node_of h601_ok t602_ok t603_ok
private def t607 : ShortTree := (PL 4 0)
private theorem t607_ok : checkShortTree certSigmaS1Tbl st_1702 1 T [F,T,F,T] t607 = true := rfl
private def t598 : ShortTree := SN (some h599) t600 t607
private theorem t598_ok : checkShortTree certSigmaS1Tbl st_1702 1 T [F,T,F] t598 = true := checkShortTree_node_of h599_ok t600_ok t607_ok
private def t608 : ShortTree := (PL 4 0)
private theorem t608_ok : checkShortTree certSigmaS1Tbl st_1702 1 T [F,T,T] t608 = true := rfl
private def t596 : ShortTree := SN (some h597) t598 t608
private theorem t596_ok : checkShortTree certSigmaS1Tbl st_1702 1 T [F,T] t596 = true := checkShortTree_node_of h597_ok t598_ok t608_ok
private def t593 : ShortTree := SN (some h594) t595 t596
private theorem t593_ok : checkShortTree certSigmaS1Tbl st_1702 1 T [F] t593 = true := checkShortTree_node_of h594_ok t595_ok t596_ok
private def t609 : ShortTree := (PL 4 0)
private theorem t609_ok : checkShortTree certSigmaS1Tbl st_1702 1 T [T] t609 = true := rfl
private def t592 : ShortTree := SN none t593 t609
private theorem t592_ok : checkShortTree certSigmaS1Tbl st_1702 1 T [] t592 = true := checkShortTree_node_of rfl t593_ok t609_ok
private theorem st_1702_ok : ∃ st mv, certSigmaS1Tbl.get 1702 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1702) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t592) rfl (checkSigmaMove_freeze_of rfl rfl t592_ok)

private def sl27 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 0 0)))
]
private theorem sl27_ok : checkSigmaMoveSlice certSigmaS1Tbl 1703 sl27 = true := rfl

private def st_1704 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F,F,T,T,F] [F,T,F,F,T,F,T,T,F,F,T,T,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F,F,T,T,F] [F,T,F,F,T,F,T,T,F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,F,T,T,F,F,T,T,F] [F,T,F,F,T,F,T,T,F,F,T,T,F])] 1)
private def t610 : ShortTree := (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 6 1) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF) PF))) (PL 4 0)) (PL 4 0))) (PL 4 0))
private theorem t610_ok : checkShortTree certSigmaS1Tbl st_1704 1 T [] t610 = true := rfl
private theorem st_1704_ok : ∃ st mv, certSigmaS1Tbl.get 1704 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1704) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t610) rfl (checkSigmaMove_freeze_of rfl rfl t610_ok)

private def sl28 : List SigmaMove := [
  (MF 1 T (LS (SW 2062 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF) PF))) (PL 4 0)) (PL 4 0))) (PL 4 0)))
]
private theorem sl28_ok : checkSigmaMoveSlice certSigmaS1Tbl 1705 sl28 = true := rfl

private def st_1706 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T,T,F,F,T,T,F] [F,T,T,F,F,T,F,T,T,F,F,T,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,T,T,F,F,T,T,F] [F,T,T,F,F,T,F,T,T,F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,T,T,F,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F,T,T,F,F,T,T,F] [F,T,T,F,F,T,F,T,T,F,F,T,T,F])] 1)
private def t611 : ShortTree := (SN none (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (HS (SW 1667 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (HS (SW 1673 0 2 0 0 [4,0,2,1,3,5,6]))) (SL (DF 4)))) PF) PF))) PF) (PR 4 0))) (PR 2 2)) (PR 4 0)))
private theorem t611_ok : checkShortTree certSigmaS1Tbl st_1706 1 F [] t611 = true := rfl
private theorem st_1706_ok : ∃ st mv, certSigmaS1Tbl.get 1706 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1706) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t611) rfl (checkSigmaMove_freeze_of rfl rfl t611_ok)

private def st_1707 : SState := (SS [(SF [0] [] [T,F,T,T,F] [F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F] [F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,T,T,F] [F,T,F,T,T,F])] 1)
private def h614 : HereWit := (DF 2)
private theorem h614_ok : checkHereWit certSigmaS1Tbl st_1707 1 [F] h614 = true := rfl
private def t615 : ShortTree := (PL 2 1)
private theorem t615_ok : checkShortTree certSigmaS1Tbl st_1707 1 T [F,F] t615 = true := rfl
private def h617 : HereWit := (DF 4)
private theorem h617_ok : checkHereWit certSigmaS1Tbl st_1707 1 [F,T] h617 = true := rfl
private def t618 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF))) PF) PF)))
private theorem t618_ok : checkShortTree certSigmaS1Tbl st_1707 1 T [F,T,F] t618 = true := rfl
private def t619 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (HS (SW 1614 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (DF 4)))) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) PF))) (PL 2 1)) (PL 2 1))) PF) PF)
private theorem t619_ok : checkShortTree certSigmaS1Tbl st_1707 1 T [F,T,T] t619 = true := rfl
private def t616 : ShortTree := SN (some h617) t618 t619
private theorem t616_ok : checkShortTree certSigmaS1Tbl st_1707 1 T [F,T] t616 = true := checkShortTree_node_of h617_ok t618_ok t619_ok
private def t613 : ShortTree := SN (some h614) t615 t616
private theorem t613_ok : checkShortTree certSigmaS1Tbl st_1707 1 T [F] t613 = true := checkShortTree_node_of h614_ok t615_ok t616_ok
private def t620 : ShortTree := (PL 4 0)
private theorem t620_ok : checkShortTree certSigmaS1Tbl st_1707 1 T [T] t620 = true := rfl
private def t612 : ShortTree := SN none t613 t620
private theorem t612_ok : checkShortTree certSigmaS1Tbl st_1707 1 T [] t612 = true := checkShortTree_node_of rfl t613_ok t620_ok
private theorem st_1707_ok : ∃ st mv, certSigmaS1Tbl.get 1707 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1707) (mv := MF 1 T (LD (BP 0 [(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t612) rfl (checkSigmaMove_freeze_of rfl rfl t612_ok)

private def st_1708 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F])] 1)
private def h623 : HereWit := (DF 2)
private theorem h623_ok : checkHereWit certSigmaS1Tbl st_1708 1 [F] h623 = true := rfl
private def t624 : ShortTree := (PL 2 1)
private theorem t624_ok : checkShortTree certSigmaS1Tbl st_1708 1 T [F,F] t624 = true := rfl
private def h626 : HereWit := (DF 4)
private theorem h626_ok : checkHereWit certSigmaS1Tbl st_1708 1 [F,T] h626 = true := rfl
private def t627 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (HS (SW 1687 0 2 0 0 [0,4,1,2,3,6,5])))) PF) PF))) PF) PF)))
private theorem t627_ok : checkShortTree certSigmaS1Tbl st_1708 1 T [F,T,F] t627 = true := rfl
private def t628 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (HS (SW 1678 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (HS (SW 1709 0 2 0 0 [0,4,1,2,3,6,5]))))) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) PF))) (PL 2 1)) (PL 2 1))) PF) PF)
private theorem t628_ok : checkShortTree certSigmaS1Tbl st_1708 1 T [F,T,T] t628 = true := rfl
private def t625 : ShortTree := SN (some h626) t627 t628
private theorem t625_ok : checkShortTree certSigmaS1Tbl st_1708 1 T [F,T] t625 = true := checkShortTree_node_of h626_ok t627_ok t628_ok
private def t622 : ShortTree := SN (some h623) t624 t625
private theorem t622_ok : checkShortTree certSigmaS1Tbl st_1708 1 T [F] t622 = true := checkShortTree_node_of h623_ok t624_ok t625_ok
private def t629 : ShortTree := (PL 4 0)
private theorem t629_ok : checkShortTree certSigmaS1Tbl st_1708 1 T [T] t629 = true := rfl
private def t621 : ShortTree := SN none t622 t629
private theorem t621_ok : checkShortTree certSigmaS1Tbl st_1708 1 T [] t621 = true := checkShortTree_node_of rfl t622_ok t629_ok
private theorem st_1708_ok : ∃ st mv, certSigmaS1Tbl.get 1708 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1708) (mv := MF 1 T (LS (SW 2063 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t621) rfl (checkSigmaMove_freeze_of rfl rfl t621_ok)

private def st_1709 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F]] [] [F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F] [F,F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F])] 0)
private def t631 : ShortTree := (PR 0 0)
private theorem t631_ok : checkShortTree certSigmaS1Tbl st_1709 0 F [F] t631 = true := rfl
private def h633 : HereWit := (DF 0)
private theorem h633_ok : checkHereWit certSigmaS1Tbl st_1709 0 [T] h633 = true := rfl
private def t634 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 3)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (HS (SW 2059 1 0 0 0 [1,0,2]))) PF)) PF))) (PR 0 0)) PF))) (PR 0 0))
private theorem t634_ok : checkShortTree certSigmaS1Tbl st_1709 0 F [F,T] t634 = true := rfl
private def t635 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (PR 0 0))) PF) PF)) PF)
private theorem t635_ok : checkShortTree certSigmaS1Tbl st_1709 0 F [T,T] t635 = true := rfl
private def t632 : ShortTree := SN (some h633) t634 t635
private theorem t632_ok : checkShortTree certSigmaS1Tbl st_1709 0 F [T] t632 = true := checkShortTree_node_of h633_ok t634_ok t635_ok
private def t630 : ShortTree := SN none t631 t632
private theorem t630_ok : checkShortTree certSigmaS1Tbl st_1709 0 F [] t630 = true := checkShortTree_node_of rfl t631_ok t632_ok
private theorem st_1709_ok : ∃ st mv, certSigmaS1Tbl.get 1709 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1709) (mv := MF 0 F (LS (SW 2064 0 1 0 0 [0,1,2,3,4,5,6])) t630) rfl (checkSigmaMove_freeze_of rfl rfl t630_ok)

private def st_1710 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T,F])] 1)
private def h638 : HereWit := (DF 2)
private theorem h638_ok : checkHereWit certSigmaS1Tbl st_1710 1 [F] h638 = true := rfl
private def t639 : ShortTree := (PR 2 2)
private theorem t639_ok : checkShortTree certSigmaS1Tbl st_1710 1 F [F,F] t639 = true := rfl
private def h641 : HereWit := (DF 4)
private theorem h641_ok : checkHereWit certSigmaS1Tbl st_1710 1 [T,F] h641 = true := rfl
private def t642 : ShortTree := (PR 4 0)
private theorem t642_ok : checkShortTree certSigmaS1Tbl st_1710 1 F [F,T,F] t642 = true := rfl
private def h644 : HereWit := (DF 4)
private theorem h644_ok : checkHereWit certSigmaS1Tbl st_1710 1 [T,T,F] h644 = true := rfl
private def h646 : HereWit := (HS (SW 1629 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h646_ok : checkHereWit certSigmaS1Tbl st_1710 1 [F,T,T,F] h646 = true := rfl
private def t647 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SL (DF 2)) PF) PF))) PF) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (HS (SW 1641 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF)))
private theorem t647_ok : checkShortTree certSigmaS1Tbl st_1710 1 F [F,F,T,T,F] t647 = true := rfl
private def t648 : ShortTree := (PR 4 0)
private theorem t648_ok : checkShortTree certSigmaS1Tbl st_1710 1 F [T,F,T,T,F] t648 = true := rfl
private def t645 : ShortTree := SN (some h646) t647 t648
private theorem t645_ok : checkShortTree certSigmaS1Tbl st_1710 1 F [F,T,T,F] t645 = true := checkShortTree_node_of h646_ok t647_ok t648_ok
private def t649 : ShortTree := PF
private theorem t649_ok : checkShortTree certSigmaS1Tbl st_1710 1 F [T,T,T,F] t649 = true := rfl
private def t643 : ShortTree := SN (some h644) t645 t649
private theorem t643_ok : checkShortTree certSigmaS1Tbl st_1710 1 F [T,T,F] t643 = true := checkShortTree_node_of h644_ok t645_ok t649_ok
private def t640 : ShortTree := SN (some h641) t642 t643
private theorem t640_ok : checkShortTree certSigmaS1Tbl st_1710 1 F [T,F] t640 = true := checkShortTree_node_of h641_ok t642_ok t643_ok
private def t637 : ShortTree := SN (some h638) t639 t640
private theorem t637_ok : checkShortTree certSigmaS1Tbl st_1710 1 F [F] t637 = true := checkShortTree_node_of h638_ok t639_ok t640_ok
private def t650 : ShortTree := (PR 4 0)
private theorem t650_ok : checkShortTree certSigmaS1Tbl st_1710 1 F [T] t650 = true := rfl
private def t636 : ShortTree := SN none t637 t650
private theorem t636_ok : checkShortTree certSigmaS1Tbl st_1710 1 F [] t636 = true := checkShortTree_node_of rfl t637_ok t650_ok
private theorem st_1710_ok : ∃ st mv, certSigmaS1Tbl.get 1710 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1710) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])) t636) rfl (checkSigmaMove_freeze_of rfl rfl t636_ok)

private def st_1711 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T,T,F] [F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,F,T,F,T,T,F] [F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,F,T,F,T,T,F] [F,F,T,F,F,T,F,T,T,F])] 1)
private def t652 : ShortTree := (PR 4 0)
private theorem t652_ok : checkShortTree certSigmaS1Tbl st_1711 1 F [F] t652 = true := rfl
private def h654 : HereWit := (DF 4)
private theorem h654_ok : checkHereWit certSigmaS1Tbl st_1711 1 [T] h654 = true := rfl
private def t655 : ShortTree := (PR 4 0)
private theorem t655_ok : checkShortTree certSigmaS1Tbl st_1711 1 F [F,T] t655 = true := rfl
private def h657 : HereWit := (DF 4)
private theorem h657_ok : checkHereWit certSigmaS1Tbl st_1711 1 [T,T] h657 = true := rfl
private def h659 : HereWit := (DF 4)
private theorem h659_ok : checkHereWit certSigmaS1Tbl st_1711 1 [F,T,T] h659 = true := rfl
private def h661 : HereWit := (DF 2)
private theorem h661_ok : checkHereWit certSigmaS1Tbl st_1711 1 [F,F,T,T] h661 = true := rfl
private def t662 : ShortTree := PF
private theorem t662_ok : checkShortTree certSigmaS1Tbl st_1711 1 F [F,F,F,T,T] t662 = true := rfl
private def t663 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SL (DF 2))) PF) PF))) PF) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (HS (SW 1703 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SL (DF 4)))) PF) PF)) PF))
private theorem t663_ok : checkShortTree certSigmaS1Tbl st_1711 1 F [T,F,F,T,T] t663 = true := rfl
private def t660 : ShortTree := SN (some h661) t662 t663
private theorem t660_ok : checkShortTree certSigmaS1Tbl st_1711 1 F [F,F,T,T] t660 = true := checkShortTree_node_of h661_ok t662_ok t663_ok
private def t664 : ShortTree := (PR 4 0)
private theorem t664_ok : checkShortTree certSigmaS1Tbl st_1711 1 F [T,F,T,T] t664 = true := rfl
private def t658 : ShortTree := SN (some h659) t660 t664
private theorem t658_ok : checkShortTree certSigmaS1Tbl st_1711 1 F [F,T,T] t658 = true := checkShortTree_node_of h659_ok t660_ok t664_ok
private def t665 : ShortTree := PF
private theorem t665_ok : checkShortTree certSigmaS1Tbl st_1711 1 F [T,T,T] t665 = true := rfl
private def t656 : ShortTree := SN (some h657) t658 t665
private theorem t656_ok : checkShortTree certSigmaS1Tbl st_1711 1 F [T,T] t656 = true := checkShortTree_node_of h657_ok t658_ok t665_ok
private def t653 : ShortTree := SN (some h654) t655 t656
private theorem t653_ok : checkShortTree certSigmaS1Tbl st_1711 1 F [T] t653 = true := checkShortTree_node_of h654_ok t655_ok t656_ok
private def t651 : ShortTree := SN none t652 t653
private theorem t651_ok : checkShortTree certSigmaS1Tbl st_1711 1 F [] t651 = true := checkShortTree_node_of rfl t652_ok t653_ok
private theorem st_1711_ok : ∃ st mv, certSigmaS1Tbl.get 1711 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1711) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0)])) t651) rfl (checkSigmaMove_freeze_of rfl rfl t651_ok)

private def st_1712 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,F,T,F,T,T,F])] 1)
private def h668 : HereWit := (DF 2)
private theorem h668_ok : checkHereWit certSigmaS1Tbl st_1712 1 [F] h668 = true := rfl
private def t669 : ShortTree := (PL 2 1)
private theorem t669_ok : checkShortTree certSigmaS1Tbl st_1712 1 T [F,F] t669 = true := rfl
private def h671 : HereWit := (DF 4)
private theorem h671_ok : checkHereWit certSigmaS1Tbl st_1712 1 [F,T] h671 = true := rfl
private def t672 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (HS (SW 1648 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF))) PF) PF)))
private theorem t672_ok : checkShortTree certSigmaS1Tbl st_1712 1 T [F,T,F] t672 = true := rfl
private def t673 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) PF))) (PL 2 1)) (PL 2 1))) PF) PF)
private theorem t673_ok : checkShortTree certSigmaS1Tbl st_1712 1 T [F,T,T] t673 = true := rfl
private def t670 : ShortTree := SN (some h671) t672 t673
private theorem t670_ok : checkShortTree certSigmaS1Tbl st_1712 1 T [F,T] t670 = true := checkShortTree_node_of h671_ok t672_ok t673_ok
private def t667 : ShortTree := SN (some h668) t669 t670
private theorem t667_ok : checkShortTree certSigmaS1Tbl st_1712 1 T [F] t667 = true := checkShortTree_node_of h668_ok t669_ok t670_ok
private def t674 : ShortTree := (PL 4 0)
private theorem t674_ok : checkShortTree certSigmaS1Tbl st_1712 1 T [T] t674 = true := rfl
private def t666 : ShortTree := SN none t667 t674
private theorem t666_ok : checkShortTree certSigmaS1Tbl st_1712 1 T [] t666 = true := checkShortTree_node_of rfl t667_ok t674_ok
private theorem st_1712_ok : ∃ st mv, certSigmaS1Tbl.get 1712 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1712) (mv := MF 1 T (LD (BP 0 [(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t666) rfl (checkSigmaMove_freeze_of rfl rfl t666_ok)

private def st_1713 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T,F])] 1)
private def h677 : HereWit := (DF 2)
private theorem h677_ok : checkHereWit certSigmaS1Tbl st_1713 1 [F] h677 = true := rfl
private def t678 : ShortTree := (PL 2 1)
private theorem t678_ok : checkShortTree certSigmaS1Tbl st_1713 1 T [F,F] t678 = true := rfl
private def h680 : HereWit := (DF 4)
private theorem h680_ok : checkHereWit certSigmaS1Tbl st_1713 1 [F,T] h680 = true := rfl
private def t681 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (HS (SW 1709 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (HS (SW 1688 0 2 0 0 [4,0,2,1,3,5,6])))) PF) PF))) PF) PF)))
private theorem t681_ok : checkShortTree certSigmaS1Tbl st_1713 1 T [F,T,F] t681 = true := rfl
private def t682 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) PF))) (PL 2 1)) (PL 2 1))) PF) PF)
private theorem t682_ok : checkShortTree certSigmaS1Tbl st_1713 1 T [F,T,T] t682 = true := rfl
private def t679 : ShortTree := SN (some h680) t681 t682
private theorem t679_ok : checkShortTree certSigmaS1Tbl st_1713 1 T [F,T] t679 = true := checkShortTree_node_of h680_ok t681_ok t682_ok
private def t676 : ShortTree := SN (some h677) t678 t679
private theorem t676_ok : checkShortTree certSigmaS1Tbl st_1713 1 T [F] t676 = true := checkShortTree_node_of h677_ok t678_ok t679_ok
private def t683 : ShortTree := (PL 4 0)
private theorem t683_ok : checkShortTree certSigmaS1Tbl st_1713 1 T [T] t683 = true := rfl
private def t675 : ShortTree := SN none t676 t683
private theorem t675_ok : checkShortTree certSigmaS1Tbl st_1713 1 T [] t675 = true := checkShortTree_node_of rfl t676_ok t683_ok
private theorem st_1713_ok : ∃ st mv, certSigmaS1Tbl.get 1713 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1713) (mv := MF 1 T (LS (SW 2065 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t675) rfl (checkSigmaMove_freeze_of rfl rfl t675_ok)

private def st_1714 : SState := (SS [(SF [0] [] [T,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,T,F,F,T,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,T,F,F,T,F,T,T,F] [F,T,T,F,F,T,F,T,T,F])] 1)
private def t684 : ShortTree := (SN none (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (HS (SW 1670 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF))) PF) (PR 4 0))) (PR 2 2)) (PR 4 0)))
private theorem t684_ok : checkShortTree certSigmaS1Tbl st_1714 1 F [] t684 = true := rfl
private theorem st_1714_ok : ∃ st mv, certSigmaS1Tbl.get 1714 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1714) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t684) rfl (checkSigmaMove_freeze_of rfl rfl t684_ok)

private def st_1715 : SState := (SS [(SF [0] [] [T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T,F,T,T,F,F,T,F,T,T,F] [F,T,F,T,T,F,F,T,F,T,T,F])] 1)
private def t686 : ShortTree := (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (HS (SW 1615 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (DF 4)))) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) PF))) (PL 2 1)) (PL 2 1))) PF) PF)))
private theorem t686_ok : checkShortTree certSigmaS1Tbl st_1715 1 T [F] t686 = true := rfl
private def t687 : ShortTree := (PL 4 0)
private theorem t687_ok : checkShortTree certSigmaS1Tbl st_1715 1 T [T] t687 = true := rfl
private def t685 : ShortTree := SN none t686 t687
private theorem t685_ok : checkShortTree certSigmaS1Tbl st_1715 1 T [] t685 = true := checkShortTree_node_of rfl t686_ok t687_ok
private theorem st_1715_ok : ∃ st mv, certSigmaS1Tbl.get 1715 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1715) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t685) rfl (checkSigmaMove_freeze_of rfl rfl t685_ok)

private def st_1716 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [F,T,F,T,T,F,F,T,F,T,T,F] [F,F,T,F,T,T,F,F,T,F,T,T,F])] 1)
private def t689 : ShortTree := (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (HS (SW 1679 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (DF 4)))) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) PF))) (PL 2 1)) (PL 2 1))) PF) PF)))
private theorem t689_ok : checkShortTree certSigmaS1Tbl st_1716 1 T [F] t689 = true := rfl
private def t690 : ShortTree := (PL 4 0)
private theorem t690_ok : checkShortTree certSigmaS1Tbl st_1716 1 T [T] t690 = true := rfl
private def t688 : ShortTree := SN none t689 t690
private theorem t688_ok : checkShortTree certSigmaS1Tbl st_1716 1 T [] t688 = true := checkShortTree_node_of rfl t689_ok t690_ok
private theorem st_1716_ok : ∃ st mv, certSigmaS1Tbl.get 1716 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1716) (mv := MF 1 T (LS (SW 2066 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t688) rfl (checkSigmaMove_freeze_of rfl rfl t688_ok)

private def st_1717 : SState := (SS [(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [0,3,0] [[F],[T]] [] [F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [1,3,1] [[F],[T]] [] [F]),(SF [2,0,2] [[F],[F]] [] [F]),(SF [2,1,2] [[F],[F]] [] [F]),(SF [2,3,2] [[F],[T]] [] [F])] 3)
private def t692 : ShortTree := (SN (some (DF 1)) (PL 1 1) (SN (some (DF 8)) (PL 8 2) (SN (some (HS (SW 967 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 968 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (DF 1)) PF (SN (some (HS (SW 969 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (DF 8)) (PL 8 2) (PL 1 1)) (PL 1 1))) PF) PF)))
private theorem t692_ok : checkShortTree certSigmaS1Tbl st_1717 2 T [F] t692 = true := rfl
private def h694 : HereWit := (HS (SW 970 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h694_ok : checkHereWit certSigmaS1Tbl st_1717 2 [T] h694 = true := rfl
private def h696 : HereWit := (HS (SW 971 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h696_ok : checkHereWit certSigmaS1Tbl st_1717 2 [T,F] h696 = true := rfl
private def h698 : HereWit := (DF 1)
private theorem h698_ok : checkHereWit certSigmaS1Tbl st_1717 2 [T,F,F] h698 = true := rfl
private def t699 : ShortTree := PF
private theorem t699_ok : checkShortTree certSigmaS1Tbl st_1717 2 T [T,F,F,F] t699 = true := rfl
private def h701 : HereWit := (HS (SW 972 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h701_ok : checkHereWit certSigmaS1Tbl st_1717 2 [T,F,F,T] h701 = true := rfl
private def t702 : ShortTree := (SN (some (DF 1)) (PL 1 1) (SN (some (DF 1)) PF (SN (some (HS (SW 973 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 974 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (DF 1)) PF (SN (some (DF 8)) (PL 8 2) (SN (some (HS (SW 975 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SL (HS (SW 976 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF))) PF) PF)))
private theorem t702_ok : checkShortTree certSigmaS1Tbl st_1717 2 T [T,F,F,T,F] t702 = true := rfl
private def t703 : ShortTree := (SN (some (HS (SW 977 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 978 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (DF 1)) PF (SN (some (HS (SW 979 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 980 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (DF 1)) PF (SN (some (HS (SW 981 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SL (DF 1)) (PL 1 1))) PF) PF)) PF) PF)
private theorem t703_ok : checkShortTree certSigmaS1Tbl st_1717 2 T [T,F,F,T,T] t703 = true := rfl
private def t700 : ShortTree := SN (some h701) t702 t703
private theorem t700_ok : checkShortTree certSigmaS1Tbl st_1717 2 T [T,F,F,T] t700 = true := checkShortTree_node_of h701_ok t702_ok t703_ok
private def t697 : ShortTree := SN (some h698) t699 t700
private theorem t697_ok : checkShortTree certSigmaS1Tbl st_1717 2 T [T,F,F] t697 = true := checkShortTree_node_of h698_ok t699_ok t700_ok
private def t704 : ShortTree := (PL 8 2)
private theorem t704_ok : checkShortTree certSigmaS1Tbl st_1717 2 T [T,F,T] t704 = true := rfl
private def t695 : ShortTree := SN (some h696) t697 t704
private theorem t695_ok : checkShortTree certSigmaS1Tbl st_1717 2 T [T,F] t695 = true := checkShortTree_node_of h696_ok t697_ok t704_ok
private def t705 : ShortTree := (PL 8 2)
private theorem t705_ok : checkShortTree certSigmaS1Tbl st_1717 2 T [T,T] t705 = true := rfl
private def t693 : ShortTree := SN (some h694) t695 t705
private theorem t693_ok : checkShortTree certSigmaS1Tbl st_1717 2 T [T] t693 = true := checkShortTree_node_of h694_ok t695_ok t705_ok
private def t691 : ShortTree := SN none t692 t693
private theorem t691_ok : checkShortTree certSigmaS1Tbl st_1717 2 T [] t691 = true := checkShortTree_node_of rfl t692_ok t693_ok
private theorem st_1717_ok : ∃ st mv, certSigmaS1Tbl.get 1717 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1717) (mv := MF 2 T (LS (SW 2067 0 1 2 3 [0,1,2,3,4,5,6,7,8])) t691) rfl (checkSigmaMove_freeze_of rfl rfl t691_ok)

private def st_1718 : SState := (SS [(SF [0] [] [F,T,T,F] [F,F,T,T,F]),(SF [0,0] [[F,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [F,T,T,F] [F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [F,T,T,F] [T,F,T,T,F])] 1)
private def t706 : ShortTree := (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 7)) (PL 7 2) (PL 6 1))) (PL 4 0))
private theorem t706_ok : checkShortTree certSigmaS1Tbl st_1718 1 T [] t706 = true := rfl
private theorem st_1718_ok : ∃ st mv, certSigmaS1Tbl.get 1718 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1718) (mv := MF 1 T (LD (BP 0 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(BP 1 [(DG 6 0),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 2 0),(BP 1 [(DG 6 0),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t706) rfl (checkSigmaMove_freeze_of rfl rfl t706_ok)

private def st_1719 : SState := (SS [(SF [0] [] [F,T,T,F,F] [F,F,T,T,F,F]),(SF [0,0] [[F,F,T,T,F,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [F,T,T,F,F] [F,F,T,T,F,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,F,T,T,F,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [F,T,T,F,F] [T,F,T,T,F,F])] 1)
private def t708 : ShortTree := (PL 4 0)
private theorem t708_ok : checkShortTree certSigmaS1Tbl st_1719 1 T [F] t708 = true := rfl
private def h710 : HereWit := (HS (SW 1720 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h710_ok : checkHereWit certSigmaS1Tbl st_1719 1 [T] h710 = true := rfl
private def h712 : HereWit := (DF 4)
private theorem h712_ok : checkHereWit certSigmaS1Tbl st_1719 1 [T,F] h712 = true := rfl
private def h714 : HereWit := (DF 2)
private theorem h714_ok : checkHereWit certSigmaS1Tbl st_1719 1 [T,F,F] h714 = true := rfl
private def t715 : ShortTree := PF
private theorem t715_ok : checkShortTree certSigmaS1Tbl st_1719 1 T [T,F,F,F] t715 = true := rfl
private def h717 : HereWit := (DF 4)
private theorem h717_ok : checkHereWit certSigmaS1Tbl st_1719 1 [T,F,F,T] h717 = true := rfl
private def t718 : ShortTree := (SN (some (DF 2)) (PL 2 1) (SN (some (DF 2)) PF (SN (some (HS (SW 1721 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 7 2) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)))
private theorem t718_ok : checkShortTree certSigmaS1Tbl st_1719 1 T [T,F,F,T,F] t718 = true := rfl
private def t719 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (PL 2 1))) PF) PF)) PF) PF)
private theorem t719_ok : checkShortTree certSigmaS1Tbl st_1719 1 T [T,F,F,T,T] t719 = true := rfl
private def t716 : ShortTree := SN (some h717) t718 t719
private theorem t716_ok : checkShortTree certSigmaS1Tbl st_1719 1 T [T,F,F,T] t716 = true := checkShortTree_node_of h717_ok t718_ok t719_ok
private def t713 : ShortTree := SN (some h714) t715 t716
private theorem t713_ok : checkShortTree certSigmaS1Tbl st_1719 1 T [T,F,F] t713 = true := checkShortTree_node_of h714_ok t715_ok t716_ok
private def t720 : ShortTree := (PL 6 1)
private theorem t720_ok : checkShortTree certSigmaS1Tbl st_1719 1 T [T,F,T] t720 = true := rfl
private def t711 : ShortTree := SN (some h712) t713 t720
private theorem t711_ok : checkShortTree certSigmaS1Tbl st_1719 1 T [T,F] t711 = true := checkShortTree_node_of h712_ok t713_ok t720_ok
private def t721 : ShortTree := (PL 6 1)
private theorem t721_ok : checkShortTree certSigmaS1Tbl st_1719 1 T [T,T] t721 = true := rfl
private def t709 : ShortTree := SN (some h710) t711 t721
private theorem t709_ok : checkShortTree certSigmaS1Tbl st_1719 1 T [T] t709 = true := checkShortTree_node_of h710_ok t711_ok t721_ok
private def t707 : ShortTree := SN none t708 t709
private theorem t707_ok : checkShortTree certSigmaS1Tbl st_1719 1 T [] t707 = true := checkShortTree_node_of rfl t708_ok t709_ok
private theorem st_1719_ok : ∃ st mv, certSigmaS1Tbl.get 1719 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1719) (mv := MF 1 T (LD (BP 0 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t707) rfl (checkSigmaMove_freeze_of rfl rfl t707_ok)

private def sl29 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PR 0 0) (PR 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 1 T (LS (SW 2068 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (PL 7 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 7 2) (PL 2 1)) (PL 2 1))) PF) PF))) (PL 6 1)))
]
private theorem sl29_ok : checkSigmaMoveSlice certSigmaS1Tbl 1720 sl29 = true := rfl

private def st_1723 : SState := (SS [(SF [0] [] [T,F] [F,T,F]),(SF [0,0] [[F,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F] [F,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F] [T,T,F])] 1)
private def t722 : ShortTree := (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (PL 7 2) (SN (some (DF 4)) (SN (some (HS (SW 1720 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 6)) (PL 7 2) (PL 2 1)) (PL 2 1))) PF) PF))) (SN (some (DF 4)) (PL 4 0) (PL 7 2)))
private theorem t722_ok : checkShortTree certSigmaS1Tbl st_1723 1 T [] t722 = true := rfl
private theorem st_1723_ok : ∃ st mv, certSigmaS1Tbl.get 1723 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1723) (mv := MF 1 T (LD (BP 0 [(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])) t722) rfl (checkSigmaMove_freeze_of rfl rfl t722_ok)

private def sl30 : List SigmaMove := [
  (MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 1 [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(DG 6 0),(DR 4)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])) (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (PL 6 1) (PL 7 2)) (PL 7 2))))
]
private theorem sl30_ok : checkSigmaMoveSlice certSigmaS1Tbl 1724 sl30 = true := rfl

private def sl31 : List SigmaMove := [
  (MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])) (SN none (PL 6 1) (SN (some (DF 4)) (PL 4 0) (PL 7 2))))
]
private theorem sl31_ok : checkSigmaMoveSlice certSigmaS1Tbl 1725 sl31 = true := rfl

private def st_1726 : SState := (SS [(SF [0] [] [T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T,F,F,T,F,T,T,F] [F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T,F,F,T,F,T,T,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T,F,F,T,F,T,T,F] [T,T,F,F,T,F,T,T,F])] 1)
private def t723 : ShortTree := (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (PL 7 2) (SN (some (DF 4)) (SN (some (HS (SW 1721 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 7 2) (PL 2 1)) (PL 2 1))) PF) PF))) (PL 4 0))
private theorem t723_ok : checkShortTree certSigmaS1Tbl st_1726 1 T [] t723 = true := rfl
private theorem st_1726_ok : ∃ st mv, certSigmaS1Tbl.get 1726 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1726) (mv := MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])) t723) rfl (checkSigmaMove_freeze_of rfl rfl t723_ok)

private def sl32 : List SigmaMove := [
  (MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])) (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (PL 7 2)) (PL 7 2)))),
  (MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (PL 7 2) (PL 4 0))) (PL 4 0)))
]
private theorem sl32_ok : checkSigmaMoveSlice certSigmaS1Tbl 1727 sl32 = true := rfl

private def sl33 : List SigmaMove := [
  (MF 1 T (LS (SW 2069 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 6 1) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (PL 2 1))) PF) PF)) PF) PF))) (PL 4 0)) (PL 4 0))))
]
private theorem sl33_ok : checkSigmaMoveSlice certSigmaS1Tbl 1729 sl33 = true := rfl

private def sl34 : List SigmaMove := [
  (MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (PL 7 2) (PL 4 0))) (PL 4 0)))
]
private theorem sl34_ok : checkSigmaMoveSlice certSigmaS1Tbl 1730 sl34 = true := rfl

private def sl35 : List SigmaMove := [
  (MF 1 T (LS (SW 2070 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) (PL 2 1) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 7 2) (PL 6 1))) PF) PF))) (PL 6 1))) (PL 4 0)) (PL 4 0))))
]
private theorem sl35_ok : checkSigmaMoveSlice certSigmaS1Tbl 1731 sl35 = true := rfl

private def sl36 : List SigmaMove := [
  (MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])) (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (PL 7 2) (PL 6 1))) (PL 4 0))),
  (MF 1 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])) (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (PL 7 2)) (PL 6 1))))
]
private theorem sl36_ok : checkSigmaMoveSlice certSigmaS1Tbl 1732 sl36 = true := rfl

private def sl37 : List SigmaMove := [
  (MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) (SN none (PL 4 0) (SN (some (DF 4)) (PL 4 0) (PL 7 2))))
]
private theorem sl37_ok : checkSigmaMoveSlice certSigmaS1Tbl 1734 sl37 = true := rfl

theorem sigmaS1P16_ok :
    ∀ i, 1603 ≤ i → i < 1735 →
      ∃ st mv, certSigmaS1Tbl.get i = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 1673
  · 
    by_cases h1 : i < 1639
    · 
      by_cases h2 : i < 1621
      · 
        by_cases h3 : i < 1612
        · 
          by_cases h4 : i < 1607
          · 
            by_cases h5 : i < 1604
            · exact (by omega : 1603 = i) ▸ st_1603_ok
            · 
              by_cases h6 : i < 1605
              · exact (by omega : 1604 = i) ▸ st_1604_ok
              · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 1607; omega)
          · 
            by_cases h7 : i < 1610
            · 
              by_cases h8 : i < 1608
              · exact (by omega : 1607 = i) ▸ st_1607_ok
              · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 1610; omega)
            · 
              by_cases h9 : i < 1611
              · exact (by omega : 1610 = i) ▸ st_1610_ok
              · exact (by omega : 1611 = i) ▸ st_1611_ok
        · 
          by_cases h10 : i < 1616
          · 
            by_cases h11 : i < 1613
            · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 1613; omega)
            · 
              by_cases h12 : i < 1614
              · exact (by omega : 1613 = i) ▸ st_1613_ok
              · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 1616; omega)
          · 
            by_cases h13 : i < 1618
            · 
              by_cases h14 : i < 1617
              · exact (by omega : 1616 = i) ▸ st_1616_ok
              · exact (by omega : 1617 = i) ▸ st_1617_ok
            · 
              by_cases h15 : i < 1619
              · exact (by omega : 1618 = i) ▸ st_1618_ok
              · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 1621; omega)
      · 
        by_cases h16 : i < 1630
        · 
          by_cases h17 : i < 1624
          · 
            by_cases h18 : i < 1622
            · exact (by omega : 1621 = i) ▸ st_1621_ok
            · 
              by_cases h19 : i < 1623
              · exact (by omega : 1622 = i) ▸ st_1622_ok
              · exact (by omega : 1623 = i) ▸ st_1623_ok
          · 
            by_cases h20 : i < 1627
            · 
              by_cases h21 : i < 1625
              · exact (by omega : 1624 = i) ▸ st_1624_ok
              · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 1627; omega)
            · 
              by_cases h22 : i < 1628
              · exact (by omega : 1627 = i) ▸ st_1627_ok
              · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 1630; omega)
        · 
          by_cases h23 : i < 1634
          · 
            by_cases h24 : i < 1632
            · 
              by_cases h25 : i < 1631
              · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 1631; omega)
              · exact (by omega : 1631 = i) ▸ st_1631_ok
            · 
              by_cases h26 : i < 1633
              · exact (by omega : 1632 = i) ▸ st_1632_ok
              · exact (by omega : 1633 = i) ▸ st_1633_ok
          · 
            by_cases h27 : i < 1637
            · 
              by_cases h28 : i < 1635
              · exact (by omega : 1634 = i) ▸ st_1634_ok
              · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 1637; omega)
            · 
              by_cases h29 : i < 1638
              · exact (by omega : 1637 = i) ▸ st_1637_ok
              · exact sigma_step_of_checkMoveSlice sl9_ok i (by omega) (by change i < 1639; omega)
    · 
      by_cases h30 : i < 1656
      · 
        by_cases h31 : i < 1649
        · 
          by_cases h32 : i < 1643
          · 
            by_cases h33 : i < 1640
            · exact (by omega : 1639 = i) ▸ st_1639_ok
            · 
              by_cases h34 : i < 1642
              · exact sigma_step_of_checkMoveSlice sl10_ok i (by omega) (by change i < 1642; omega)
              · exact sigma_step_of_checkMoveSlice sl11_ok i (by omega) (by change i < 1643; omega)
          · 
            by_cases h35 : i < 1645
            · 
              by_cases h36 : i < 1644
              · exact (by omega : 1643 = i) ▸ st_1643_ok
              · exact (by omega : 1644 = i) ▸ st_1644_ok
            · 
              by_cases h37 : i < 1646
              · exact (by omega : 1645 = i) ▸ st_1645_ok
              · exact sigma_step_of_checkMoveSlice sl12_ok i (by omega) (by change i < 1649; omega)
        · 
          by_cases h38 : i < 1652
          · 
            by_cases h39 : i < 1650
            · exact (by omega : 1649 = i) ▸ st_1649_ok
            · 
              by_cases h40 : i < 1651
              · exact (by omega : 1650 = i) ▸ st_1650_ok
              · exact sigma_step_of_checkMoveSlice sl13_ok i (by omega) (by change i < 1652; omega)
          · 
            by_cases h41 : i < 1654
            · 
              by_cases h42 : i < 1653
              · exact (by omega : 1652 = i) ▸ st_1652_ok
              · exact (by omega : 1653 = i) ▸ st_1653_ok
            · 
              by_cases h43 : i < 1655
              · exact sigma_step_of_checkMoveSlice sl14_ok i (by omega) (by change i < 1655; omega)
              · exact (by omega : 1655 = i) ▸ st_1655_ok
      · 
        by_cases h44 : i < 1665
        · 
          by_cases h45 : i < 1660
          · 
            by_cases h46 : i < 1657
            · exact (by omega : 1656 = i) ▸ st_1656_ok
            · 
              by_cases h47 : i < 1659
              · exact sigma_step_of_checkMoveSlice sl15_ok i (by omega) (by change i < 1659; omega)
              · exact (by omega : 1659 = i) ▸ st_1659_ok
          · 
            by_cases h48 : i < 1662
            · 
              by_cases h49 : i < 1661
              · exact (by omega : 1660 = i) ▸ st_1660_ok
              · exact sigma_step_of_checkMoveSlice sl16_ok i (by omega) (by change i < 1662; omega)
            · 
              by_cases h50 : i < 1663
              · exact sigma_step_of_checkMoveSlice sl17_ok i (by omega) (by change i < 1663; omega)
              · exact sigma_step_of_checkMoveSlice sl18_ok i (by omega) (by change i < 1665; omega)
        · 
          by_cases h51 : i < 1669
          · 
            by_cases h52 : i < 1667
            · 
              by_cases h53 : i < 1666
              · exact (by omega : 1665 = i) ▸ st_1665_ok
              · exact (by omega : 1666 = i) ▸ st_1666_ok
            · 
              by_cases h54 : i < 1668
              · exact sigma_step_of_checkMoveSlice sl19_ok i (by omega) (by change i < 1668; omega)
              · exact (by omega : 1668 = i) ▸ st_1668_ok
          · 
            by_cases h55 : i < 1671
            · 
              by_cases h56 : i < 1670
              · exact (by omega : 1669 = i) ▸ st_1669_ok
              · exact sigma_step_of_checkMoveSlice sl20_ok i (by omega) (by change i < 1671; omega)
            · 
              by_cases h57 : i < 1672
              · exact (by omega : 1671 = i) ▸ st_1671_ok
              · exact (by omega : 1672 = i) ▸ st_1672_ok
  · 
    by_cases h58 : i < 1702
    · 
      by_cases h59 : i < 1687
      · 
        by_cases h60 : i < 1680
        · 
          by_cases h61 : i < 1676
          · 
            by_cases h62 : i < 1674
            · exact sigma_step_of_checkMoveSlice sl21_ok i (by omega) (by change i < 1674; omega)
            · 
              by_cases h63 : i < 1675
              · exact (by omega : 1674 = i) ▸ st_1674_ok
              · exact sigma_step_of_checkMoveSlice sl22_ok i (by omega) (by change i < 1676; omega)
          · 
            by_cases h64 : i < 1678
            · 
              by_cases h65 : i < 1677
              · exact (by omega : 1676 = i) ▸ st_1676_ok
              · exact (by omega : 1677 = i) ▸ st_1677_ok
            · 
              by_cases h66 : i < 1679
              · exact (by omega : 1678 = i) ▸ st_1678_ok
              · exact sigma_step_of_checkMoveSlice sl23_ok i (by omega) (by change i < 1680; omega)
        · 
          by_cases h67 : i < 1683
          · 
            by_cases h68 : i < 1681
            · exact (by omega : 1680 = i) ▸ st_1680_ok
            · 
              by_cases h69 : i < 1682
              · exact (by omega : 1681 = i) ▸ st_1681_ok
              · exact (by omega : 1682 = i) ▸ st_1682_ok
          · 
            by_cases h70 : i < 1685
            · 
              by_cases h71 : i < 1684
              · exact (by omega : 1683 = i) ▸ st_1683_ok
              · exact sigma_step_of_checkMoveSlice sl24_ok i (by omega) (by change i < 1685; omega)
            · 
              by_cases h72 : i < 1686
              · exact (by omega : 1685 = i) ▸ st_1685_ok
              · exact (by omega : 1686 = i) ▸ st_1686_ok
      · 
        by_cases h73 : i < 1694
        · 
          by_cases h74 : i < 1690
          · 
            by_cases h75 : i < 1688
            · exact (by omega : 1687 = i) ▸ st_1687_ok
            · 
              by_cases h76 : i < 1689
              · exact (by omega : 1688 = i) ▸ st_1688_ok
              · exact (by omega : 1689 = i) ▸ st_1689_ok
          · 
            by_cases h77 : i < 1692
            · 
              by_cases h78 : i < 1691
              · exact (by omega : 1690 = i) ▸ st_1690_ok
              · exact (by omega : 1691 = i) ▸ st_1691_ok
            · 
              by_cases h79 : i < 1693
              · exact (by omega : 1692 = i) ▸ st_1692_ok
              · exact sigma_step_of_checkMoveSlice sl25_ok i (by omega) (by change i < 1694; omega)
        · 
          by_cases h80 : i < 1698
          · 
            by_cases h81 : i < 1696
            · 
              by_cases h82 : i < 1695
              · exact (by omega : 1694 = i) ▸ st_1694_ok
              · exact (by omega : 1695 = i) ▸ st_1695_ok
            · 
              by_cases h83 : i < 1697
              · exact (by omega : 1696 = i) ▸ st_1696_ok
              · exact sigma_step_of_checkMoveSlice sl26_ok i (by omega) (by change i < 1698; omega)
          · 
            by_cases h84 : i < 1700
            · 
              by_cases h85 : i < 1699
              · exact (by omega : 1698 = i) ▸ st_1698_ok
              · exact (by omega : 1699 = i) ▸ st_1699_ok
            · 
              by_cases h86 : i < 1701
              · exact (by omega : 1700 = i) ▸ st_1700_ok
              · exact (by omega : 1701 = i) ▸ st_1701_ok
    · 
      by_cases h87 : i < 1716
      · 
        by_cases h88 : i < 1709
        · 
          by_cases h89 : i < 1705
          · 
            by_cases h90 : i < 1703
            · exact (by omega : 1702 = i) ▸ st_1702_ok
            · 
              by_cases h91 : i < 1704
              · exact sigma_step_of_checkMoveSlice sl27_ok i (by omega) (by change i < 1704; omega)
              · exact (by omega : 1704 = i) ▸ st_1704_ok
          · 
            by_cases h92 : i < 1707
            · 
              by_cases h93 : i < 1706
              · exact sigma_step_of_checkMoveSlice sl28_ok i (by omega) (by change i < 1706; omega)
              · exact (by omega : 1706 = i) ▸ st_1706_ok
            · 
              by_cases h94 : i < 1708
              · exact (by omega : 1707 = i) ▸ st_1707_ok
              · exact (by omega : 1708 = i) ▸ st_1708_ok
        · 
          by_cases h95 : i < 1712
          · 
            by_cases h96 : i < 1710
            · exact (by omega : 1709 = i) ▸ st_1709_ok
            · 
              by_cases h97 : i < 1711
              · exact (by omega : 1710 = i) ▸ st_1710_ok
              · exact (by omega : 1711 = i) ▸ st_1711_ok
          · 
            by_cases h98 : i < 1714
            · 
              by_cases h99 : i < 1713
              · exact (by omega : 1712 = i) ▸ st_1712_ok
              · exact (by omega : 1713 = i) ▸ st_1713_ok
            · 
              by_cases h100 : i < 1715
              · exact (by omega : 1714 = i) ▸ st_1714_ok
              · exact (by omega : 1715 = i) ▸ st_1715_ok
      · 
        by_cases h101 : i < 1725
        · 
          by_cases h102 : i < 1719
          · 
            by_cases h103 : i < 1717
            · exact (by omega : 1716 = i) ▸ st_1716_ok
            · 
              by_cases h104 : i < 1718
              · exact (by omega : 1717 = i) ▸ st_1717_ok
              · exact (by omega : 1718 = i) ▸ st_1718_ok
          · 
            by_cases h105 : i < 1723
            · 
              by_cases h106 : i < 1720
              · exact (by omega : 1719 = i) ▸ st_1719_ok
              · exact sigma_step_of_checkMoveSlice sl29_ok i (by omega) (by change i < 1723; omega)
            · 
              by_cases h107 : i < 1724
              · exact (by omega : 1723 = i) ▸ st_1723_ok
              · exact sigma_step_of_checkMoveSlice sl30_ok i (by omega) (by change i < 1725; omega)
        · 
          by_cases h108 : i < 1730
          · 
            by_cases h109 : i < 1727
            · 
              by_cases h110 : i < 1726
              · exact sigma_step_of_checkMoveSlice sl31_ok i (by omega) (by change i < 1726; omega)
              · exact (by omega : 1726 = i) ▸ st_1726_ok
            · 
              by_cases h111 : i < 1729
              · exact sigma_step_of_checkMoveSlice sl32_ok i (by omega) (by change i < 1729; omega)
              · exact sigma_step_of_checkMoveSlice sl33_ok i (by omega) (by change i < 1730; omega)
          · 
            by_cases h112 : i < 1732
            · 
              by_cases h113 : i < 1731
              · exact sigma_step_of_checkMoveSlice sl34_ok i (by omega) (by change i < 1731; omega)
              · exact sigma_step_of_checkMoveSlice sl35_ok i (by omega) (by change i < 1732; omega)
            · 
              by_cases h114 : i < 1734
              · exact sigma_step_of_checkMoveSlice sl36_ok i (by omega) (by change i < 1734; omega)
              · exact sigma_step_of_checkMoveSlice sl37_ok i (by omega) (by change i < 1735; omega)

end SigmaS1P16

end XYXAvoid
