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
# Pure-Kernel `W_sigma` Verification Part 13 for `S1` (states 1269..1405)
-/

@[expose] public section

namespace XYXAvoid

section SigmaS1P13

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

private def st_1269 : SState := (SS [(SF [0] [] [F] [T,F]),(SF [0,0] [[T,F]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F] [F,F]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,F]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [F] [T,F])] 1)
private def lst_1269 : SState := ⟨st_1269.frags, setBit4 st_1269.lmask 1⟩
private def d0_tl : List DesubTree := [(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(BS 0 [(DL 0),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(BS 1 [(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DG 1 0),(DR 0),(DR 0),(DG 1 0)]),(DG 2 1),(DL 0),(DG 2 1),(DG 2 1),(DL 0),(DG 2 1),(DG 2 1),(DG 2 1)]),(DR 4),(DR 4)]
private theorem d0_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1269 A0 1 F 1 d0_tl = true := rfl
private def d1_tl : List DesubTree := [(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0),(BS 1 [(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(BS 1 [(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]),(DG 2 1),(DL 0),(DG 2 1),(DG 2 1),(DG 2 1)]
private theorem d1_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1269 (A0.setP 1 0) 0 T 4 d1_tl = true := rfl
private def d2 : DesubTree := (BP 0 [(DR 0),(DR 0),(DG 1 0),(DG 1 0),(DR 0),(BS 1 [(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(BS 1 [(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])])
private theorem d2_ok : checkDesubTree certSigmaS1Tbl lst_1269 ((A0.setP 1 0).setS 0 3) d2 = true := rfl
private def d1_l3 : List DesubTree := d2 :: d1_tl
private theorem d1_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1269 (A0.setP 1 0) 0 T 3 d1_l3 = true := checkDesubChildren_cons_of d2_ok d1_tl_ok
private def d3 : DesubTree := (DG 2 1)
private theorem d3_ok : checkDesubTree certSigmaS1Tbl lst_1269 ((A0.setP 1 0).setS 0 2) d3 = true := rfl
private def d1_l2 : List DesubTree := d3 :: d1_l3
private theorem d1_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1269 (A0.setP 1 0) 0 T 2 d1_l2 = true := checkDesubChildren_cons_of d3_ok d1_l3_ok
private def d4 : DesubTree := (DL 0)
private theorem d4_ok : checkDesubTree certSigmaS1Tbl lst_1269 ((A0.setP 1 0).setS 0 1) d4 = true := rfl
private def d1_l1 : List DesubTree := d4 :: d1_l2
private theorem d1_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1269 (A0.setP 1 0) 0 T 1 d1_l1 = true := checkDesubChildren_cons_of d4_ok d1_l2_ok
private def d5 : DesubTree := (DL 0)
private theorem d5_ok : checkDesubTree certSigmaS1Tbl lst_1269 ((A0.setP 1 0).setS 0 0) d5 = true := rfl
private def d1_l0 : List DesubTree := d5 :: d1_l1
private theorem d1_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1269 (A0.setP 1 0) 0 T 0 d1_l0 = true := checkDesubChildren_cons_of d5_ok d1_l1_ok
private def d1 : DesubTree := BS 0 d1_l0
private theorem d1_ok : checkDesubTree certSigmaS1Tbl lst_1269 (A0.setP 1 0) d1 = true := checkDesubTree_branchS_of rfl d1_l0_ok
private def d0_l0 : List DesubTree := d1 :: d0_tl
private theorem d0_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1269 A0 1 F 0 d0_l0 = true := checkDesubChildren_cons_of d1_ok d0_tl_ok
private def d0 : DesubTree := BP 1 d0_l0
private theorem d0_ok : checkDesubTree certSigmaS1Tbl lst_1269 A0 d0 = true := checkDesubTree_branchP_of rfl d0_l0_ok
private def t7 : ShortTree := (PL 6 1)
private theorem t7_ok : checkShortTree certSigmaS1Tbl st_1269 1 T [F] t7 = true := rfl
private def h9 : HereWit := (HS (SW 2732 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h9_ok : checkHereWit certSigmaS1Tbl st_1269 1 [T] h9 = true := rfl
private def h11 : HereWit := (DF 4)
private theorem h11_ok : checkHereWit certSigmaS1Tbl st_1269 1 [T,F] h11 = true := rfl
private def h13 : HereWit := (DF 2)
private theorem h13_ok : checkHereWit certSigmaS1Tbl st_1269 1 [T,F,F] h13 = true := rfl
private def t14 : ShortTree := PF
private theorem t14_ok : checkShortTree certSigmaS1Tbl st_1269 1 T [T,F,F,F] t14 = true := rfl
private def h16 : HereWit := (DF 4)
private theorem h16_ok : checkHereWit certSigmaS1Tbl st_1269 1 [T,F,F,T] h16 = true := rfl
private def t17 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PL 2 1) (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 4),(DR 4),(DR 0),(DR 4),(DR 0),(DR 0),(DR 4)]))) (SL (DF 4)) PF))) PF) PF)))
private theorem t17_ok : checkShortTree certSigmaS1Tbl st_1269 1 T [T,F,F,T,F] t17 = true := rfl
private def t18 : ShortTree := (SN (some (HD (BP 0 [(DR 0),(DR 0),(DR 4),(DR 4),(DR 0),(DR 4),(DR 0),(DR 0),(DR 4)]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (PL 4 0))) PF) PF)) PF) PF)
private theorem t18_ok : checkShortTree certSigmaS1Tbl st_1269 1 T [T,F,F,T,T] t18 = true := rfl
private def t15 : ShortTree := SN (some h16) t17 t18
private theorem t15_ok : checkShortTree certSigmaS1Tbl st_1269 1 T [T,F,F,T] t15 = true := checkShortTree_node_of h16_ok t17_ok t18_ok
private def t12 : ShortTree := SN (some h13) t14 t15
private theorem t12_ok : checkShortTree certSigmaS1Tbl st_1269 1 T [T,F,F] t12 = true := checkShortTree_node_of h13_ok t14_ok t15_ok
private def t19 : ShortTree := (PL 2 1)
private theorem t19_ok : checkShortTree certSigmaS1Tbl st_1269 1 T [T,F,T] t19 = true := rfl
private def t10 : ShortTree := SN (some h11) t12 t19
private theorem t10_ok : checkShortTree certSigmaS1Tbl st_1269 1 T [T,F] t10 = true := checkShortTree_node_of h11_ok t12_ok t19_ok
private def t20 : ShortTree := (PL 2 1)
private theorem t20_ok : checkShortTree certSigmaS1Tbl st_1269 1 T [T,T] t20 = true := rfl
private def t8 : ShortTree := SN (some h9) t10 t20
private theorem t8_ok : checkShortTree certSigmaS1Tbl st_1269 1 T [T] t8 = true := checkShortTree_node_of h9_ok t10_ok t20_ok
private def t6 : ShortTree := SN none t7 t8
private theorem t6_ok : checkShortTree certSigmaS1Tbl st_1269 1 T [] t6 = true := checkShortTree_node_of rfl t7_ok t8_ok
private theorem st_1269_ok : ∃ st mv, certSigmaS1Tbl.get 1269 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1269) (mv := MF 1 T (LD d0) t6) rfl (checkSigmaMove_freeze_of rfl d0_ok t6_ok)

private def sl0 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(BP 0 [(DG 2 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DG 3 0),(DR 0),(DR 0)]),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (PL 2 1) (SN (some (HS (SW 1925 1 0 0 0 [1,2,0]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 3 1)) (PL 3 1))) (PL 1 0)) (PL 1 0)))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (PL 2 1) (PL 1 0)))
]
private theorem sl0_ok : checkSigmaMoveSlice certSigmaS1Tbl 1270 sl0 = true := rfl

private def sl1 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (PL 2 1) (PL 3 1)))
]
private theorem sl1_ok : checkSigmaMoveSlice certSigmaS1Tbl 1272 sl1 = true := rfl

private def st_1273 : SState := (SS [(SF [0] [] [F] [T,F]),(SF [0,0] [[T,F]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F] [F,F]),(SF [2] [] [F] [T,F]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,F]] [] [T])] 1)
private def lst_1273 : SState := ⟨st_1273.frags, setBit4 st_1273.lmask 2⟩
private def d21_tl : List DesubTree := [(BS 2 [(DG 3 0),(DL 5),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(BS 2 [(DL 5),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(BS 2 [(DL 5),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)])]
private theorem d21_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1273 A0 0 F 3 d21_tl = true := rfl
private def d22 : DesubTree := (BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DL 5),(DG 3 0),(DG 3 0),(DL 5),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d22_ok : checkDesubTree certSigmaS1Tbl lst_1273 (A0.setP 0 2) d22 = true := rfl
private def d21_l2 : List DesubTree := d22 :: d21_tl
private theorem d21_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1273 A0 0 F 2 d21_l2 = true := checkDesubChildren_cons_of d22_ok d21_tl_ok
private def d23 : DesubTree := (DR 0)
private theorem d23_ok : checkDesubTree certSigmaS1Tbl lst_1273 (A0.setP 0 1) d23 = true := rfl
private def d21_l1 : List DesubTree := d23 :: d21_l2
private theorem d21_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1273 A0 0 F 1 d21_l1 = true := checkDesubChildren_cons_of d23_ok d21_l2_ok
private def d24 : DesubTree := (DR 0)
private theorem d24_ok : checkDesubTree certSigmaS1Tbl lst_1273 (A0.setP 0 0) d24 = true := rfl
private def d21_l0 : List DesubTree := d24 :: d21_l1
private theorem d21_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1273 A0 0 F 0 d21_l0 = true := checkDesubChildren_cons_of d24_ok d21_l1_ok
private def d21 : DesubTree := BP 0 d21_l0
private theorem d21_ok : checkDesubTree certSigmaS1Tbl lst_1273 A0 d21 = true := checkDesubTree_branchP_of rfl d21_l0_ok
private def t25 : ShortTree := (SN none (SN (some (HS (SW 1274 1 0 0 0 [4,6,0,5,2,1,3]))) (PL 5 0) (SN (some (HS (SW 1275 1 0 0 0 [4,6,0,5,2,1,3]))) (PL 3 1) (SN (some (DF 3)) (SN (some (DF 3)) (SN (some (HS (SW 1276 1 0 0 0 [4,6,0,5,2,1,3]))) PF (SN (some (DF 5)) (SN (some (DF 5)) (PL 3 1) (PL 5 0)) (PL 5 0))) PF) PF))) (SN (some (DF 3)) (PL 8 1) (PL 3 1)))
private theorem t25_ok : checkShortTree certSigmaS1Tbl st_1273 2 T [] t25 = true := rfl
private theorem st_1273_ok : ∃ st mv, certSigmaS1Tbl.get 1273 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1273) (mv := MF 2 T (LD d21) t25) rfl (checkSigmaMove_freeze_of rfl d21_ok t25_ok)

private def sl2 : List SigmaMove := [
  (MF 1 T (LD (BS 1 [(DL 2),(DL 2),(DL 3),(DL 3),(DL 2),(DL 3),(BP 1 [(DR 2),(DR 2),(DG 5 0),(DR 3),(DR 2),(DR 3),(DR 2),(DR 2),(DR 3)]),(DL 2),(DL 3),(DL 3),(DL 3)])) (SN none (PL 6 1) (SN (some (DF 3)) (PL 5 1) (PL 3 0)))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0)))
]
private theorem sl2_ok : checkSigmaMoveSlice certSigmaS1Tbl 1274 sl2 = true := rfl

private def sl3 : List SigmaMove := [
  (MF 1 T (LD (BS 1 [(DL 2),(DL 2),(DL 3),(DL 3),(DL 2),(DL 3),(DL 3),(DL 2),(DL 3),(DL 3),(DL 3)])) (SN none (SN (some (DF 3)) (PL 2 0) (SN (some (DF 3)) (PL 3 0) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 3)) PF (SN (some (DF 2)) (PL 3 0) (PL 2 0))) PF) PF))) (SN (some (DF 3)) (PL 5 1) (PL 3 0))))
]
private theorem sl3_ok : checkSigmaMoveSlice certSigmaS1Tbl 1276 sl3 = true := rfl

private def st_1277 : SState := (SS [(SF [0] [] [F] [T,F]),(SF [0,0] [[T,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [F] [T,F]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [F] [T,F])] 1)
private def lst_1277 : SState := ⟨st_1277.frags, setBit4 st_1277.lmask 1⟩
private def d26_tl : List DesubTree := [(BS 1 [(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(BS 1 [(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(BS 1 [(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)])]
private theorem d26_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1277 A0 0 F 3 d26_tl = true := rfl
private def d27 : DesubTree := (BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d27_ok : checkDesubTree certSigmaS1Tbl lst_1277 (A0.setP 0 2) d27 = true := rfl
private def d26_l2 : List DesubTree := d27 :: d26_tl
private theorem d26_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1277 A0 0 F 2 d26_l2 = true := checkDesubChildren_cons_of d27_ok d26_tl_ok
private def d28 : DesubTree := (DR 0)
private theorem d28_ok : checkDesubTree certSigmaS1Tbl lst_1277 (A0.setP 0 1) d28 = true := rfl
private def d26_l1 : List DesubTree := d28 :: d26_l2
private theorem d26_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1277 A0 0 F 1 d26_l1 = true := checkDesubChildren_cons_of d28_ok d26_l2_ok
private def d29 : DesubTree := (DR 0)
private theorem d29_ok : checkDesubTree certSigmaS1Tbl lst_1277 (A0.setP 0 0) d29 = true := rfl
private def d26_l0 : List DesubTree := d29 :: d26_l1
private theorem d26_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1277 A0 0 F 0 d26_l0 = true := checkDesubChildren_cons_of d29_ok d26_l1_ok
private def d26 : DesubTree := BP 0 d26_l0
private theorem d26_ok : checkDesubTree certSigmaS1Tbl lst_1277 A0 d26 = true := checkDesubTree_branchP_of rfl d26_l0_ok
private def t30 : ShortTree := (SN none (SN (some (HS (SW 1278 0 2 0 0 [0,4,1,2,3,6,5]))) (PL 4 0) (SN (some (HS (SW 1279 0 2 0 0 [0,4,1,2,3,6,5]))) (PL 2 1) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (HS (SW 1280 0 2 0 0 [0,4,1,2,3,6,5]))) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 2 1) (PL 4 0)) (PL 4 0))) PF) PF))) (SN (some (DF 2)) (PL 6 1) (PL 2 1)))
private theorem t30_ok : checkShortTree certSigmaS1Tbl st_1277 1 T [] t30 = true := rfl
private theorem st_1277_ok : ∃ st mv, certSigmaS1Tbl.get 1277 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1277) (mv := MF 1 T (LD d26) t30) rfl (checkSigmaMove_freeze_of rfl d26_ok t30_ok)

private def sl4 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(BP 0 [(DR 0),(DR 0),(DG 2 0),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)]),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (PL 3 1) (SN (some (DF 1)) (PL 2 1) (PL 1 0)))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (SN (some (DF 1)) (PL 0 0) (PL 1 0)) (PL 1 0)))
]
private theorem sl4_ok : checkSigmaMoveSlice certSigmaS1Tbl 1278 sl4 = true := rfl

private def sl5 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 1),(DL 1),(DL 1)])) (SN none (SN (some (DF 1)) (PL 0 0) (SN (some (DF 1)) (PL 1 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 1)) PF (SN (some (DF 0)) (PL 1 0) (PL 0 0))) PF) PF))) (SN (some (DF 1)) (PL 2 1) (PL 1 0)))),
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl5_ok : checkSigmaMoveSlice certSigmaS1Tbl 1280 sl5 = true := rfl

private def st_1282 : SState := (SS [(SF [0] [] [T,F,F] [T,F,F]),(SF [0,0] [[T,F,F]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T,F,F] [T,F,F]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,F,F]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T,F,F] [T,F,F])] 1)
private def t32 : ShortTree := (PL 4 0)
private theorem t32_ok : checkShortTree certSigmaS1Tbl st_1282 1 T [F] t32 = true := rfl
private def h34 : HereWit := (DF 2)
private theorem h34_ok : checkHereWit certSigmaS1Tbl st_1282 1 [T] h34 = true := rfl
private def h36 : HereWit := (DF 2)
private theorem h36_ok : checkHereWit certSigmaS1Tbl st_1282 1 [T,F] h36 = true := rfl
private def h38 : HereWit := (DF 4)
private theorem h38_ok : checkHereWit certSigmaS1Tbl st_1282 1 [T,F,F] h38 = true := rfl
private def t39 : ShortTree := PF
private theorem t39_ok : checkShortTree certSigmaS1Tbl st_1282 1 T [T,F,F,F] t39 = true := rfl
private def h41 : HereWit := (HS (SW 1283 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h41_ok : checkHereWit certSigmaS1Tbl st_1282 1 [T,F,F,T] h41 = true := rfl
private def t42 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 6)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (HS (SW 1284 0 2 0 0 [0,4,1,2,3,6,5]))) (PL 2 1) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)))
private theorem t42_ok : checkShortTree certSigmaS1Tbl st_1282 1 T [T,F,F,T,F] t42 = true := rfl
private def t43 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 4)) (SL (DF 4)) (PL 4 0))) PF) PF)) PF) PF)
private theorem t43_ok : checkShortTree certSigmaS1Tbl st_1282 1 T [T,F,F,T,T] t43 = true := rfl
private def t40 : ShortTree := SN (some h41) t42 t43
private theorem t40_ok : checkShortTree certSigmaS1Tbl st_1282 1 T [T,F,F,T] t40 = true := checkShortTree_node_of h41_ok t42_ok t43_ok
private def t37 : ShortTree := SN (some h38) t39 t40
private theorem t37_ok : checkShortTree certSigmaS1Tbl st_1282 1 T [T,F,F] t37 = true := checkShortTree_node_of h38_ok t39_ok t40_ok
private def t44 : ShortTree := (PL 2 1)
private theorem t44_ok : checkShortTree certSigmaS1Tbl st_1282 1 T [T,F,T] t44 = true := rfl
private def t35 : ShortTree := SN (some h36) t37 t44
private theorem t35_ok : checkShortTree certSigmaS1Tbl st_1282 1 T [T,F] t35 = true := checkShortTree_node_of h36_ok t37_ok t44_ok
private def t45 : ShortTree := (PL 2 1)
private theorem t45_ok : checkShortTree certSigmaS1Tbl st_1282 1 T [T,T] t45 = true := rfl
private def t33 : ShortTree := SN (some h34) t35 t45
private theorem t33_ok : checkShortTree certSigmaS1Tbl st_1282 1 T [T] t33 = true := checkShortTree_node_of h34_ok t35_ok t45_ok
private def t31 : ShortTree := SN none t32 t33
private theorem t31_ok : checkShortTree certSigmaS1Tbl st_1282 1 T [] t31 = true := checkShortTree_node_of rfl t32_ok t33_ok
private theorem st_1282_ok : ∃ st mv, certSigmaS1Tbl.get 1282 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1282) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])) t31) rfl (checkSigmaMove_freeze_of rfl rfl t31_ok)

private def sl6 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl6_ok : checkSigmaMoveSlice certSigmaS1Tbl 1283 sl6 = true := rfl

private def st_1285 : SState := (SS [(SF [0] [] [T] [F,T]),(SF [0,0] [[F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[F]] [] [F]),(SF [1] [] [T] [F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T] [F,T])] 1)
private def lst_1285 : SState := ⟨st_1285.frags, setBit4 st_1285.lmask 1⟩
private def d46_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 1 [(DR 4),(DG 6 0),(DR 4),(BS 0 [(DG 2 1),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DG 6 0),(DR 4)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]
private theorem d46_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1285 A0 0 F 4 d46_tl = true := rfl
private def d47 : DesubTree := (BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0)])
private theorem d47_ok : checkDesubTree certSigmaS1Tbl lst_1285 (A0.setP 0 3) d47 = true := rfl
private def d46_l3 : List DesubTree := d47 :: d46_tl
private theorem d46_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1285 A0 0 F 3 d46_l3 = true := checkDesubChildren_cons_of d47_ok d46_tl_ok
private def d48 : DesubTree := (DR 0)
private theorem d48_ok : checkDesubTree certSigmaS1Tbl lst_1285 (A0.setP 0 2) d48 = true := rfl
private def d46_l2 : List DesubTree := d48 :: d46_l3
private theorem d46_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1285 A0 0 F 2 d46_l2 = true := checkDesubChildren_cons_of d48_ok d46_l3_ok
private def d49 : DesubTree := (BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4)])
private theorem d49_ok : checkDesubTree certSigmaS1Tbl lst_1285 (A0.setP 0 1) d49 = true := rfl
private def d46_l1 : List DesubTree := d49 :: d46_l2
private theorem d46_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1285 A0 0 F 1 d46_l1 = true := checkDesubChildren_cons_of d49_ok d46_l2_ok
private def d50 : DesubTree := (DR 0)
private theorem d50_ok : checkDesubTree certSigmaS1Tbl lst_1285 (A0.setP 0 0) d50 = true := rfl
private def d46_l0 : List DesubTree := d50 :: d46_l1
private theorem d46_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1285 A0 0 F 0 d46_l0 = true := checkDesubChildren_cons_of d50_ok d46_l1_ok
private def d46 : DesubTree := BP 0 d46_l0
private theorem d46_ok : checkDesubTree certSigmaS1Tbl lst_1285 A0 d46 = true := checkDesubTree_branchP_of rfl d46_l0_ok
private def t52 : ShortTree := (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (HS (SW 1286 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 4)) (PL 4 0) (PL 2 1)) (PL 2 1))) PF) PF)))
private theorem t52_ok : checkShortTree certSigmaS1Tbl st_1285 1 T [F] t52 = true := rfl
private def h54 : HereWit := (DF 4)
private theorem h54_ok : checkHereWit certSigmaS1Tbl st_1285 1 [T] h54 = true := rfl
private def h56 : HereWit := (HS (SW 1287 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h56_ok : checkHereWit certSigmaS1Tbl st_1285 1 [T,F] h56 = true := rfl
private def h58 : HereWit := (DF 2)
private theorem h58_ok : checkHereWit certSigmaS1Tbl st_1285 1 [T,F,F] h58 = true := rfl
private def t59 : ShortTree := PF
private theorem t59_ok : checkShortTree certSigmaS1Tbl st_1285 1 T [T,F,F,F] t59 = true := rfl
private def h61 : HereWit := (HS (SW 1288 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h61_ok : checkHereWit certSigmaS1Tbl st_1285 1 [T,F,F,T] h61 = true := rfl
private def t62 : ShortTree := (SN (some (DF 2)) (PL 2 1) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SL (DF 6)) PF))) PF) PF)))
private theorem t62_ok : checkShortTree certSigmaS1Tbl st_1285 1 T [T,F,F,T,F] t62 = true := rfl
private def t63 : ShortTree := (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 6)) (SL (DF 2)) (PL 2 1))) PF) PF)) PF) PF)
private theorem t63_ok : checkShortTree certSigmaS1Tbl st_1285 1 T [T,F,F,T,T] t63 = true := rfl
private def t60 : ShortTree := SN (some h61) t62 t63
private theorem t60_ok : checkShortTree certSigmaS1Tbl st_1285 1 T [T,F,F,T] t60 = true := checkShortTree_node_of h61_ok t62_ok t63_ok
private def t57 : ShortTree := SN (some h58) t59 t60
private theorem t57_ok : checkShortTree certSigmaS1Tbl st_1285 1 T [T,F,F] t57 = true := checkShortTree_node_of h58_ok t59_ok t60_ok
private def t64 : ShortTree := (PL 4 0)
private theorem t64_ok : checkShortTree certSigmaS1Tbl st_1285 1 T [T,F,T] t64 = true := rfl
private def t55 : ShortTree := SN (some h56) t57 t64
private theorem t55_ok : checkShortTree certSigmaS1Tbl st_1285 1 T [T,F] t55 = true := checkShortTree_node_of h56_ok t57_ok t64_ok
private def t65 : ShortTree := (PL 4 0)
private theorem t65_ok : checkShortTree certSigmaS1Tbl st_1285 1 T [T,T] t65 = true := rfl
private def t53 : ShortTree := SN (some h54) t55 t65
private theorem t53_ok : checkShortTree certSigmaS1Tbl st_1285 1 T [T] t53 = true := checkShortTree_node_of h54_ok t55_ok t65_ok
private def t51 : ShortTree := SN none t52 t53
private theorem t51_ok : checkShortTree certSigmaS1Tbl st_1285 1 T [] t51 = true := checkShortTree_node_of rfl t52_ok t53_ok
private theorem st_1285_ok : ∃ st mv, certSigmaS1Tbl.get 1285 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1285) (mv := MF 1 T (LD d46) t51) rfl (checkSigmaMove_freeze_of rfl d46_ok t51_ok)

private def sl7 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0)))),
  (MF 0 T (LD (BS 0 [(DL 1),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0)]),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PL 1 0) (SN (some (DF 0)) (SN (some (DF 1)) (PL 3 1) (PL 0 0)) (PL 0 0))))
]
private theorem sl7_ok : checkSigmaMoveSlice certSigmaS1Tbl 1286 sl7 = true := rfl

private def sl8 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 1),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PL 3 1) (SN (some (DF 0)) (PL 1 0) (PL 0 0))))
]
private theorem sl8_ok : checkSigmaMoveSlice certSigmaS1Tbl 1288 sl8 = true := rfl

private def st_1289 : SState := (SS [(SF [0] [] [T] [F,T]),(SF [0,0] [[F,T]] [] [F]),(SF [0,1,0] [[F],[F]] [] [F]),(SF [0,2,0] [[F],[T]] [] [F]),(SF [1] [] [T] [F,T]),(SF [1,0,1] [[F],[F]] [] [F]),(SF [1,1] [[F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T] [T,T])] 1)
private def lst_1289 : SState := ⟨st_1289.frags, setBit4 st_1289.lmask 1⟩
private def d66_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 1 [(DR 4),(DG 6 0),(DR 4),(BS 0 [(DG 2 1),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DG 6 0),(DR 4)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)]
private theorem d66_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1289 A0 0 F 4 d66_tl = true := rfl
private def d67 : DesubTree := (BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0)])
private theorem d67_ok : checkDesubTree certSigmaS1Tbl lst_1289 (A0.setP 0 3) d67 = true := rfl
private def d66_l3 : List DesubTree := d67 :: d66_tl
private theorem d66_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1289 A0 0 F 3 d66_l3 = true := checkDesubChildren_cons_of d67_ok d66_tl_ok
private def d68 : DesubTree := (DR 0)
private theorem d68_ok : checkDesubTree certSigmaS1Tbl lst_1289 (A0.setP 0 2) d68 = true := rfl
private def d66_l2 : List DesubTree := d68 :: d66_l3
private theorem d66_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1289 A0 0 F 2 d66_l2 = true := checkDesubChildren_cons_of d68_ok d66_l3_ok
private def d69 : DesubTree := (BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4)])
private theorem d69_ok : checkDesubTree certSigmaS1Tbl lst_1289 (A0.setP 0 1) d69 = true := rfl
private def d66_l1 : List DesubTree := d69 :: d66_l2
private theorem d66_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1289 A0 0 F 1 d66_l1 = true := checkDesubChildren_cons_of d69_ok d66_l2_ok
private def d70 : DesubTree := (DR 0)
private theorem d70_ok : checkDesubTree certSigmaS1Tbl lst_1289 (A0.setP 0 0) d70 = true := rfl
private def d66_l0 : List DesubTree := d70 :: d66_l1
private theorem d66_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1289 A0 0 F 0 d66_l0 = true := checkDesubChildren_cons_of d70_ok d66_l1_ok
private def d66 : DesubTree := BP 0 d66_l0
private theorem d66_ok : checkDesubTree certSigmaS1Tbl lst_1289 A0 d66 = true := checkDesubTree_branchP_of rfl d66_l0_ok
private def t72 : ShortTree := (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (HS (SW 1290 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 4)) (PL 4 0) (PL 2 1)) (PL 2 1))) PF) PF)))
private theorem t72_ok : checkShortTree certSigmaS1Tbl st_1289 1 T [F] t72 = true := rfl
private def h74 : HereWit := (DF 4)
private theorem h74_ok : checkHereWit certSigmaS1Tbl st_1289 1 [T] h74 = true := rfl
private def h76 : HereWit := (HS (SW 1291 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h76_ok : checkHereWit certSigmaS1Tbl st_1289 1 [T,F] h76 = true := rfl
private def h78 : HereWit := (DF 2)
private theorem h78_ok : checkHereWit certSigmaS1Tbl st_1289 1 [T,F,F] h78 = true := rfl
private def t79 : ShortTree := PF
private theorem t79_ok : checkShortTree certSigmaS1Tbl st_1289 1 T [T,F,F,F] t79 = true := rfl
private def h81 : HereWit := (HS (SW 1292 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h81_ok : checkHereWit certSigmaS1Tbl st_1289 1 [T,F,F,T] h81 = true := rfl
private def t82 : ShortTree := (SN (some (DF 2)) (PL 2 1) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SL (DF 6)) PF))) PF) PF)))
private theorem t82_ok : checkShortTree certSigmaS1Tbl st_1289 1 T [T,F,F,T,F] t82 = true := rfl
private def t83 : ShortTree := (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 6)) (SL (DF 2)) (PL 2 1))) PF) PF)) PF) PF)
private theorem t83_ok : checkShortTree certSigmaS1Tbl st_1289 1 T [T,F,F,T,T] t83 = true := rfl
private def t80 : ShortTree := SN (some h81) t82 t83
private theorem t80_ok : checkShortTree certSigmaS1Tbl st_1289 1 T [T,F,F,T] t80 = true := checkShortTree_node_of h81_ok t82_ok t83_ok
private def t77 : ShortTree := SN (some h78) t79 t80
private theorem t77_ok : checkShortTree certSigmaS1Tbl st_1289 1 T [T,F,F] t77 = true := checkShortTree_node_of h78_ok t79_ok t80_ok
private def t84 : ShortTree := (PL 4 0)
private theorem t84_ok : checkShortTree certSigmaS1Tbl st_1289 1 T [T,F,T] t84 = true := rfl
private def t75 : ShortTree := SN (some h76) t77 t84
private theorem t75_ok : checkShortTree certSigmaS1Tbl st_1289 1 T [T,F] t75 = true := checkShortTree_node_of h76_ok t77_ok t84_ok
private def t85 : ShortTree := (PL 4 0)
private theorem t85_ok : checkShortTree certSigmaS1Tbl st_1289 1 T [T,T] t85 = true := rfl
private def t73 : ShortTree := SN (some h74) t75 t85
private theorem t73_ok : checkShortTree certSigmaS1Tbl st_1289 1 T [T] t73 = true := checkShortTree_node_of h74_ok t75_ok t85_ok
private def t71 : ShortTree := SN none t72 t73
private theorem t71_ok : checkShortTree certSigmaS1Tbl st_1289 1 T [] t71 = true := checkShortTree_node_of rfl t72_ok t73_ok
private theorem st_1289_ok : ∃ st mv, certSigmaS1Tbl.get 1289 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1289) (mv := MF 1 T (LD d66) t71) rfl (checkSigmaMove_freeze_of rfl d66_ok t71_ok)

private def sl9 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0)))),
  (MF 0 T (LD (BS 0 [(DL 1),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(BP 0 [(DR 0),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 0),(DG 2 0),(DR 0)]),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PL 1 0) (SN (some (DF 0)) (SN (some (DF 1)) (PL 3 1) (PL 0 0)) (PL 0 0))))
]
private theorem sl9_ok : checkSigmaMoveSlice certSigmaS1Tbl 1290 sl9 = true := rfl

private def sl10 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 1),(DL 1),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 1),(DL 0),(DL 0),(DL 0)])) (SN none (PL 3 1) (SN (some (DF 0)) (PL 1 0) (PL 0 0))))
]
private theorem sl10_ok : checkSigmaMoveSlice certSigmaS1Tbl 1292 sl10 = true := rfl

private def st_1293 : SState := (SS [(SF [0] [] [T] [T,T]),(SF [0,0] [[T,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[F]] [] [T]),(SF [1] [] [T] [F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T]] [] [F]),(SF [1,2,1] [[F],[F]] [] [F]),(SF [2] [] [T] [F,T])] 1)
private def lst_1293 : SState := ⟨st_1293.frags, setBit4 st_1293.lmask 1⟩
private def d86_tl : List DesubTree := [(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 1 [(DR 4),(DG 6 0),(DR 4),(BS 0 [(DG 2 1),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DR 4),(DR 4),(DG 6 0),(DR 4)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d86_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1293 A0 0 F 3 d86_tl = true := rfl
private def d87_tl : List DesubTree := [(DG 2 0),(DG 2 0),(BP 1 [(DR 4),(BS 0 [(DG 1 0),(DG 2 1),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DG 6 0),(DR 4),(DR 4),(DR 4),(DG 6 0),(DR 4)]),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d87_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1293 (A0.setP 0 2) 1 T 5 d87_tl = true := rfl
private def d88 : DesubTree := (BP 1 [(DR 4),(BS 0 [(DG 1 0),(DG 2 1),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 4),(DG 6 0),(DR 4),(DR 4),(DR 4),(DG 6 0),(DR 4)])
private theorem d88_ok : checkDesubTree certSigmaS1Tbl lst_1293 ((A0.setP 0 2).setS 1 4) d88 = true := rfl
private def d87_l4 : List DesubTree := d88 :: d87_tl
private theorem d87_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1293 (A0.setP 0 2) 1 T 4 d87_l4 = true := checkDesubChildren_cons_of d88_ok d87_tl_ok
private def d89 : DesubTree := (DG 2 0)
private theorem d89_ok : checkDesubTree certSigmaS1Tbl lst_1293 ((A0.setP 0 2).setS 1 3) d89 = true := rfl
private def d87_l3 : List DesubTree := d89 :: d87_l4
private theorem d87_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1293 (A0.setP 0 2) 1 T 3 d87_l3 = true := checkDesubChildren_cons_of d89_ok d87_l4_ok
private def d90 : DesubTree := (DG 2 0)
private theorem d90_ok : checkDesubTree certSigmaS1Tbl lst_1293 ((A0.setP 0 2).setS 1 2) d90 = true := rfl
private def d87_l2 : List DesubTree := d90 :: d87_l3
private theorem d87_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1293 (A0.setP 0 2) 1 T 2 d87_l2 = true := checkDesubChildren_cons_of d90_ok d87_l3_ok
private def d91 : DesubTree := (DG 2 0)
private theorem d91_ok : checkDesubTree certSigmaS1Tbl lst_1293 ((A0.setP 0 2).setS 1 1) d91 = true := rfl
private def d87_l1 : List DesubTree := d91 :: d87_l2
private theorem d87_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1293 (A0.setP 0 2) 1 T 1 d87_l1 = true := checkDesubChildren_cons_of d91_ok d87_l2_ok
private def d92 : DesubTree := (DG 2 0)
private theorem d92_ok : checkDesubTree certSigmaS1Tbl lst_1293 ((A0.setP 0 2).setS 1 0) d92 = true := rfl
private def d87_l0 : List DesubTree := d92 :: d87_l1
private theorem d87_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1293 (A0.setP 0 2) 1 T 0 d87_l0 = true := checkDesubChildren_cons_of d92_ok d87_l1_ok
private def d87 : DesubTree := BS 1 d87_l0
private theorem d87_ok : checkDesubTree certSigmaS1Tbl lst_1293 (A0.setP 0 2) d87 = true := checkDesubTree_branchS_of rfl d87_l0_ok
private def d86_l2 : List DesubTree := d87 :: d86_tl
private theorem d86_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1293 A0 0 F 2 d86_l2 = true := checkDesubChildren_cons_of d87_ok d86_tl_ok
private def d93 : DesubTree := (DR 0)
private theorem d93_ok : checkDesubTree certSigmaS1Tbl lst_1293 (A0.setP 0 1) d93 = true := rfl
private def d86_l1 : List DesubTree := d93 :: d86_l2
private theorem d86_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1293 A0 0 F 1 d86_l1 = true := checkDesubChildren_cons_of d93_ok d86_l2_ok
private def d94 : DesubTree := (DR 0)
private theorem d94_ok : checkDesubTree certSigmaS1Tbl lst_1293 (A0.setP 0 0) d94 = true := rfl
private def d86_l0 : List DesubTree := d94 :: d86_l1
private theorem d86_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1293 A0 0 F 0 d86_l0 = true := checkDesubChildren_cons_of d94_ok d86_l1_ok
private def d86 : DesubTree := BP 0 d86_l0
private theorem d86_ok : checkDesubTree certSigmaS1Tbl lst_1293 A0 d86 = true := checkDesubTree_branchP_of rfl d86_l0_ok
private def t96 : ShortTree := (SN (some (DF 7)) (PL 7 2) (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (SN (some (HD (BS 0 [(DL 4),(DL 4),(DL 0),(DL 0),(DL 4),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 0),(DL 0),(DL 0)]))) (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 2)) (PL 2 1) (PL 7 2)) (PL 7 2))) PF) PF)))
private theorem t96_ok : checkShortTree certSigmaS1Tbl st_1293 1 T [F] t96 = true := rfl
private def h98 : HereWit := (DF 4)
private theorem h98_ok : checkHereWit certSigmaS1Tbl st_1293 1 [T] h98 = true := rfl
private def h100 : HereWit := (HD (BS 0 [(DL 4),(DL 4),(DL 0),(DL 0),(DL 4),(DL 0),(BP 0 [(DR 0),(DR 0),(DG 1 0),(DR 0),(DG 1 0),(DR 0),(DR 0),(DR 0),(DR 0)]),(DL 4),(DL 0),(DL 0),(DL 0)]))
private theorem h100_ok : checkHereWit certSigmaS1Tbl st_1293 1 [T,F] h100 = true := rfl
private def h102 : HereWit := (DF 2)
private theorem h102_ok : checkHereWit certSigmaS1Tbl st_1293 1 [T,F,F] h102 = true := rfl
private def t103 : ShortTree := PF
private theorem t103_ok : checkShortTree certSigmaS1Tbl st_1293 1 T [T,F,F,F] t103 = true := rfl
private def h105 : HereWit := (HD (BS 0 [(DL 4),(DL 4),(DL 0),(DL 0),(DL 4),(DL 0),(DL 4),(DL 4),(DL 0),(DL 0),(DL 0)]))
private theorem h105_ok : checkHereWit certSigmaS1Tbl st_1293 1 [T,F,F,T] h105 = true := rfl
private def t106 : ShortTree := (SN (some (DF 7)) (PL 7 2) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (SL (DF 6)) PF))) PF) PF)))
private theorem t106_ok : checkShortTree certSigmaS1Tbl st_1293 1 T [T,F,F,T,F] t106 = true := rfl
private def t107 : ShortTree := (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 6)) (SL (DF 2)) (PL 7 2))) PF) PF)) PF) PF)
private theorem t107_ok : checkShortTree certSigmaS1Tbl st_1293 1 T [T,F,F,T,T] t107 = true := rfl
private def t104 : ShortTree := SN (some h105) t106 t107
private theorem t104_ok : checkShortTree certSigmaS1Tbl st_1293 1 T [T,F,F,T] t104 = true := checkShortTree_node_of h105_ok t106_ok t107_ok
private def t101 : ShortTree := SN (some h102) t103 t104
private theorem t101_ok : checkShortTree certSigmaS1Tbl st_1293 1 T [T,F,F] t101 = true := checkShortTree_node_of h102_ok t103_ok t104_ok
private def t108 : ShortTree := (PL 2 1)
private theorem t108_ok : checkShortTree certSigmaS1Tbl st_1293 1 T [T,F,T] t108 = true := rfl
private def t99 : ShortTree := SN (some h100) t101 t108
private theorem t99_ok : checkShortTree certSigmaS1Tbl st_1293 1 T [T,F] t99 = true := checkShortTree_node_of h100_ok t101_ok t108_ok
private def t109 : ShortTree := (PL 2 1)
private theorem t109_ok : checkShortTree certSigmaS1Tbl st_1293 1 T [T,T] t109 = true := rfl
private def t97 : ShortTree := SN (some h98) t99 t109
private theorem t97_ok : checkShortTree certSigmaS1Tbl st_1293 1 T [T] t97 = true := checkShortTree_node_of h98_ok t99_ok t109_ok
private def t95 : ShortTree := SN none t96 t97
private theorem t95_ok : checkShortTree certSigmaS1Tbl st_1293 1 T [] t95 = true := checkShortTree_node_of rfl t96_ok t97_ok
private theorem st_1293_ok : ∃ st mv, certSigmaS1Tbl.get 1293 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1293) (mv := MF 1 T (LD d86) t95) rfl (checkSigmaMove_freeze_of rfl d86_ok t95_ok)

private def st_1294 : SState := (SS [(SF [0] [] [T] [T,T]),(SF [0,0] [[T,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T] [F,T]),(SF [1,0,1] [[F],[T]] [] [F]),(SF [1,1] [[F,T]] [] [F]),(SF [1,2,1] [[F],[T]] [] [F]),(SF [2] [] [T] [T,T])] 1)
private def lst_1294 : SState := ⟨st_1294.frags, setBit4 st_1294.lmask 2⟩
private def d110_tl : List DesubTree := [(DR 0),(BS 0 [(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DR 8),(DG 3 1),(DG 3 1),(DR 8)]),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d110_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1294 A0 0 F 3 d110_tl = true := rfl
private def d111 : DesubTree := (BS 0 [(DG 1 0),(BP 2 [(DG 3 1),(DG 3 1),(DG 3 1),(DR 8),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1),(DG 3 1)]),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)])
private theorem d111_ok : checkDesubTree certSigmaS1Tbl lst_1294 (A0.setP 0 2) d111 = true := rfl
private def d110_l2 : List DesubTree := d111 :: d110_tl
private theorem d110_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1294 A0 0 F 2 d110_l2 = true := checkDesubChildren_cons_of d111_ok d110_tl_ok
private def d112 : DesubTree := (DR 0)
private theorem d112_ok : checkDesubTree certSigmaS1Tbl lst_1294 (A0.setP 0 1) d112 = true := rfl
private def d110_l1 : List DesubTree := d112 :: d110_l2
private theorem d110_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1294 A0 0 F 1 d110_l1 = true := checkDesubChildren_cons_of d112_ok d110_l2_ok
private def d113 : DesubTree := (DR 0)
private theorem d113_ok : checkDesubTree certSigmaS1Tbl lst_1294 (A0.setP 0 0) d113 = true := rfl
private def d110_l0 : List DesubTree := d113 :: d110_l1
private theorem d110_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1294 A0 0 F 0 d110_l0 = true := checkDesubChildren_cons_of d113_ok d110_l1_ok
private def d110 : DesubTree := BP 0 d110_l0
private theorem d110_ok : checkDesubTree certSigmaS1Tbl lst_1294 A0 d110 = true := checkDesubTree_branchP_of rfl d110_l0_ok
private def h116 : HereWit := (HS (SW 2747 1 0 0 0 [4,7,6,5,0,2,3,1]))
private theorem h116_ok : checkHereWit certSigmaS1Tbl st_1294 2 [F] h116 = true := rfl
private def t117 : ShortTree := (PL 7 1)
private theorem t117_ok : checkShortTree certSigmaS1Tbl st_1294 2 T [F,F] t117 = true := rfl
private def h119 : HereWit := (DF 8)
private theorem h119_ok : checkHereWit certSigmaS1Tbl st_1294 2 [F,T] h119 = true := rfl
private def t120 : ShortTree := (PL 3 1)
private theorem t120_ok : checkShortTree certSigmaS1Tbl st_1294 2 T [F,T,F] t120 = true := rfl
private def h122 : HereWit := (DF 3)
private theorem h122_ok : checkHereWit certSigmaS1Tbl st_1294 2 [F,T,T] h122 = true := rfl
private def h124 : HereWit := (DF 3)
private theorem h124_ok : checkHereWit certSigmaS1Tbl st_1294 2 [F,T,T,F] h124 = true := rfl
private def t125 : ShortTree := (SN (some (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DG 3 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 3 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]))) PF (SN (some (DF 7)) (SN (some (DF 7)) (PL 3 1) (PL 7 1)) (PL 7 1)))
private theorem t125_ok : checkShortTree certSigmaS1Tbl st_1294 2 T [F,T,T,F,F] t125 = true := rfl
private def t126 : ShortTree := PF
private theorem t126_ok : checkShortTree certSigmaS1Tbl st_1294 2 T [F,T,T,F,T] t126 = true := rfl
private def t123 : ShortTree := SN (some h124) t125 t126
private theorem t123_ok : checkShortTree certSigmaS1Tbl st_1294 2 T [F,T,T,F] t123 = true := checkShortTree_node_of h124_ok t125_ok t126_ok
private def t127 : ShortTree := PF
private theorem t127_ok : checkShortTree certSigmaS1Tbl st_1294 2 T [F,T,T,T] t127 = true := rfl
private def t121 : ShortTree := SN (some h122) t123 t127
private theorem t121_ok : checkShortTree certSigmaS1Tbl st_1294 2 T [F,T,T] t121 = true := checkShortTree_node_of h122_ok t123_ok t127_ok
private def t118 : ShortTree := SN (some h119) t120 t121
private theorem t118_ok : checkShortTree certSigmaS1Tbl st_1294 2 T [F,T] t118 = true := checkShortTree_node_of h119_ok t120_ok t121_ok
private def t115 : ShortTree := SN (some h116) t117 t118
private theorem t115_ok : checkShortTree certSigmaS1Tbl st_1294 2 T [F] t115 = true := checkShortTree_node_of h116_ok t117_ok t118_ok
private def h129 : HereWit := (DF 3)
private theorem h129_ok : checkHereWit certSigmaS1Tbl st_1294 2 [T] h129 = true := rfl
private def h131 : HereWit := (DF 3)
private theorem h131_ok : checkHereWit certSigmaS1Tbl st_1294 2 [T,F] h131 = true := rfl
private def h133 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DG 3 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 3 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h133_ok : checkHereWit certSigmaS1Tbl st_1294 2 [T,F,F] h133 = true := rfl
private def t134 : ShortTree := PF
private theorem t134_ok : checkShortTree certSigmaS1Tbl st_1294 2 T [T,F,F,F] t134 = true := rfl
private def h136 : HereWit := (DF 8)
private theorem h136_ok : checkHereWit certSigmaS1Tbl st_1294 2 [T,F,F,T] h136 = true := rfl
private def h138 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DG 3 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 3 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h138_ok : checkHereWit certSigmaS1Tbl st_1294 2 [T,F,F,T,F] h138 = true := rfl
private def t139 : ShortTree := (PL 7 1)
private theorem t139_ok : checkShortTree certSigmaS1Tbl st_1294 2 T [T,F,F,T,F,F] t139 = true := rfl
private def h141 : HereWit := (DF 8)
private theorem h141_ok : checkHereWit certSigmaS1Tbl st_1294 2 [T,F,F,T,F,T] h141 = true := rfl
private def t142 : ShortTree := PF
private theorem t142_ok : checkShortTree certSigmaS1Tbl st_1294 2 T [T,F,F,T,F,T,F] t142 = true := rfl
private def h144 : HereWit := (DF 3)
private theorem h144_ok : checkHereWit certSigmaS1Tbl st_1294 2 [T,F,F,T,F,T,T] h144 = true := rfl
private def h146 : HereWit := (DF 3)
private theorem h146_ok : checkHereWit certSigmaS1Tbl st_1294 2 [T,F,F,T,F,T,T,F] h146 = true := rfl
private def t147 : ShortTree := (SN (some (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DG 3 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 3 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]))) PF (SN (some (DF 8)) (PL 3 1) (SN (some (DF 3)) (SL (DF 3)) PF)))
private theorem t147_ok : checkShortTree certSigmaS1Tbl st_1294 2 T [T,F,F,T,F,T,T,F,F] t147 = true := rfl
private def t148 : ShortTree := PF
private theorem t148_ok : checkShortTree certSigmaS1Tbl st_1294 2 T [T,F,F,T,F,T,T,F,T] t148 = true := rfl
private def t145 : ShortTree := SN (some h146) t147 t148
private theorem t145_ok : checkShortTree certSigmaS1Tbl st_1294 2 T [T,F,F,T,F,T,T,F] t145 = true := checkShortTree_node_of h146_ok t147_ok t148_ok
private def t149 : ShortTree := PF
private theorem t149_ok : checkShortTree certSigmaS1Tbl st_1294 2 T [T,F,F,T,F,T,T,T] t149 = true := rfl
private def t143 : ShortTree := SN (some h144) t145 t149
private theorem t143_ok : checkShortTree certSigmaS1Tbl st_1294 2 T [T,F,F,T,F,T,T] t143 = true := checkShortTree_node_of h144_ok t145_ok t149_ok
private def t140 : ShortTree := SN (some h141) t142 t143
private theorem t140_ok : checkShortTree certSigmaS1Tbl st_1294 2 T [T,F,F,T,F,T] t140 = true := checkShortTree_node_of h141_ok t142_ok t143_ok
private def t137 : ShortTree := SN (some h138) t139 t140
private theorem t137_ok : checkShortTree certSigmaS1Tbl st_1294 2 T [T,F,F,T,F] t137 = true := checkShortTree_node_of h138_ok t139_ok t140_ok
private def h151 : HereWit := (DF 3)
private theorem h151_ok : checkHereWit certSigmaS1Tbl st_1294 2 [T,F,F,T,T] h151 = true := rfl
private def h153 : HereWit := (DF 3)
private theorem h153_ok : checkHereWit certSigmaS1Tbl st_1294 2 [T,F,F,T,T,F] h153 = true := rfl
private def h155 : HereWit := (DF 8)
private theorem h155_ok : checkHereWit certSigmaS1Tbl st_1294 2 [T,F,F,T,T,F,F] h155 = true := rfl
private def t156 : ShortTree := PF
private theorem t156_ok : checkShortTree certSigmaS1Tbl st_1294 2 T [T,F,F,T,T,F,F,F] t156 = true := rfl
private def h158 : HereWit := (DF 3)
private theorem h158_ok : checkHereWit certSigmaS1Tbl st_1294 2 [T,F,F,T,T,F,F,T] h158 = true := rfl
private def h160 : HereWit := (DF 3)
private theorem h160_ok : checkHereWit certSigmaS1Tbl st_1294 2 [T,F,F,T,T,F,F,T,F] h160 = true := rfl
private def h162 : HereWit := (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DG 3 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 3 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]))
private theorem h162_ok : checkHereWit certSigmaS1Tbl st_1294 2 [T,F,F,T,T,F,F,T,F,F] h162 = true := rfl
private def t163 : ShortTree := PF
private theorem t163_ok : checkShortTree certSigmaS1Tbl st_1294 2 T [T,F,F,T,T,F,F,T,F,F,F] t163 = true := rfl
private def t164 : ShortTree := (SN (some (DF 7)) (SL (HD (BP 0 [(DR 0),(DR 0),(BS 0 [(DG 1 0),(DG 3 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(BS 0 [(DG 3 0),(DG 1 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DG 1 0),(DL 0),(DL 0),(DL 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]))) (PL 7 1))
private theorem t164_ok : checkShortTree certSigmaS1Tbl st_1294 2 T [T,F,F,T,T,F,F,T,F,F,T] t164 = true := rfl
private def t161 : ShortTree := SN (some h162) t163 t164
private theorem t161_ok : checkShortTree certSigmaS1Tbl st_1294 2 T [T,F,F,T,T,F,F,T,F,F] t161 = true := checkShortTree_node_of h162_ok t163_ok t164_ok
private def t165 : ShortTree := PF
private theorem t165_ok : checkShortTree certSigmaS1Tbl st_1294 2 T [T,F,F,T,T,F,F,T,F,T] t165 = true := rfl
private def t159 : ShortTree := SN (some h160) t161 t165
private theorem t159_ok : checkShortTree certSigmaS1Tbl st_1294 2 T [T,F,F,T,T,F,F,T,F] t159 = true := checkShortTree_node_of h160_ok t161_ok t165_ok
private def t166 : ShortTree := PF
private theorem t166_ok : checkShortTree certSigmaS1Tbl st_1294 2 T [T,F,F,T,T,F,F,T,T] t166 = true := rfl
private def t157 : ShortTree := SN (some h158) t159 t166
private theorem t157_ok : checkShortTree certSigmaS1Tbl st_1294 2 T [T,F,F,T,T,F,F,T] t157 = true := checkShortTree_node_of h158_ok t159_ok t166_ok
private def t154 : ShortTree := SN (some h155) t156 t157
private theorem t154_ok : checkShortTree certSigmaS1Tbl st_1294 2 T [T,F,F,T,T,F,F] t154 = true := checkShortTree_node_of h155_ok t156_ok t157_ok
private def t167 : ShortTree := PF
private theorem t167_ok : checkShortTree certSigmaS1Tbl st_1294 2 T [T,F,F,T,T,F,T] t167 = true := rfl
private def t152 : ShortTree := SN (some h153) t154 t167
private theorem t152_ok : checkShortTree certSigmaS1Tbl st_1294 2 T [T,F,F,T,T,F] t152 = true := checkShortTree_node_of h153_ok t154_ok t167_ok
private def t168 : ShortTree := PF
private theorem t168_ok : checkShortTree certSigmaS1Tbl st_1294 2 T [T,F,F,T,T,T] t168 = true := rfl
private def t150 : ShortTree := SN (some h151) t152 t168
private theorem t150_ok : checkShortTree certSigmaS1Tbl st_1294 2 T [T,F,F,T,T] t150 = true := checkShortTree_node_of h151_ok t152_ok t168_ok
private def t135 : ShortTree := SN (some h136) t137 t150
private theorem t135_ok : checkShortTree certSigmaS1Tbl st_1294 2 T [T,F,F,T] t135 = true := checkShortTree_node_of h136_ok t137_ok t150_ok
private def t132 : ShortTree := SN (some h133) t134 t135
private theorem t132_ok : checkShortTree certSigmaS1Tbl st_1294 2 T [T,F,F] t132 = true := checkShortTree_node_of h133_ok t134_ok t135_ok
private def t169 : ShortTree := (PL 3 1)
private theorem t169_ok : checkShortTree certSigmaS1Tbl st_1294 2 T [T,F,T] t169 = true := rfl
private def t130 : ShortTree := SN (some h131) t132 t169
private theorem t130_ok : checkShortTree certSigmaS1Tbl st_1294 2 T [T,F] t130 = true := checkShortTree_node_of h131_ok t132_ok t169_ok
private def t170 : ShortTree := (PL 3 1)
private theorem t170_ok : checkShortTree certSigmaS1Tbl st_1294 2 T [T,T] t170 = true := rfl
private def t128 : ShortTree := SN (some h129) t130 t170
private theorem t128_ok : checkShortTree certSigmaS1Tbl st_1294 2 T [T] t128 = true := checkShortTree_node_of h129_ok t130_ok t170_ok
private def t114 : ShortTree := SN none t115 t128
private theorem t114_ok : checkShortTree certSigmaS1Tbl st_1294 2 T [] t114 = true := checkShortTree_node_of rfl t115_ok t128_ok
private theorem st_1294_ok : ∃ st mv, certSigmaS1Tbl.get 1294 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1294) (mv := MF 2 T (LD d110) t114) rfl (checkSigmaMove_freeze_of rfl d110_ok t114_ok)

private def st_1295 : SState := (SS [(SF [0] [] [T] [T,T]),(SF [0,0] [[T,T]] [] [T]),(SF [0,1,0] [[T],[F]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T] [F,T]),(SF [2] [] [T] [T,T]),(SF [2,0,2] [[T],[T]] [] [T]),(SF [2,1,2] [[T],[F]] [] [T]),(SF [2,2] [[T,T]] [] [T])] 1)
private def lst_1295 : SState := ⟨st_1295.frags, setBit4 st_1295.lmask 2⟩
private def d171_tl : List DesubTree := [(DR 0),(BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 2 [(DR 5),(DR 5),(DG 8 0),(DR 5),(DG 8 0),(DR 5),(DR 5),(DR 5),(DR 5)]),(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d171_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1295 A0 0 F 3 d171_tl = true := rfl
private def d172 : DesubTree := (BS 2 [(DG 3 0),(DG 3 0),(DG 3 0),(DG 3 0),(BP 2 [(DR 5),(DR 5),(DG 8 0),(DR 5),(DG 8 0),(DR 5),(DR 5),(DR 5),(DR 5)]),(DG 3 0),(DG 3 0),(BP 2 [(DR 5),(DR 5),(DG 8 0),(DR 5),(DG 8 0),(DR 5),(DR 5),(DR 5),(DR 5)]),(DG 3 0),(DG 3 0),(DG 3 0)])
private theorem d172_ok : checkDesubTree certSigmaS1Tbl lst_1295 (A0.setP 0 2) d172 = true := rfl
private def d171_l2 : List DesubTree := d172 :: d171_tl
private theorem d171_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1295 A0 0 F 2 d171_l2 = true := checkDesubChildren_cons_of d172_ok d171_tl_ok
private def d173 : DesubTree := (DR 0)
private theorem d173_ok : checkDesubTree certSigmaS1Tbl lst_1295 (A0.setP 0 1) d173 = true := rfl
private def d171_l1 : List DesubTree := d173 :: d171_l2
private theorem d171_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1295 A0 0 F 1 d171_l1 = true := checkDesubChildren_cons_of d173_ok d171_l2_ok
private def d174 : DesubTree := (DR 0)
private theorem d174_ok : checkDesubTree certSigmaS1Tbl lst_1295 (A0.setP 0 0) d174 = true := rfl
private def d171_l0 : List DesubTree := d174 :: d171_l1
private theorem d171_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1295 A0 0 F 0 d171_l0 = true := checkDesubChildren_cons_of d174_ok d171_l1_ok
private def d171 : DesubTree := BP 0 d171_l0
private theorem d171_ok : checkDesubTree certSigmaS1Tbl lst_1295 A0 d171 = true := checkDesubTree_branchP_of rfl d171_l0_ok
private def t175 : ShortTree := (SN none (SN (some (DF 8)) (PL 7 2) (PL 8 1)) (PL 8 1))
private theorem t175_ok : checkShortTree certSigmaS1Tbl st_1295 2 T [] t175 = true := rfl
private theorem st_1295_ok : ∃ st mv, certSigmaS1Tbl.get 1295 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1295) (mv := MF 2 T (LD d171) t175) rfl (checkSigmaMove_freeze_of rfl d171_ok t175_ok)

private def st_1296 : SState := (SS [(SF [0] [] [T] [T,T]),(SF [0,0] [[T,T]] [] [T]),(SF [0,1,0] [[T],[T]] [] [T]),(SF [0,2,0] [[T],[T]] [] [T]),(SF [1] [] [T] [T,T]),(SF [1,0,1] [[T],[T]] [] [T]),(SF [1,1] [[T,T]] [] [T]),(SF [1,2,1] [[T],[T]] [] [T]),(SF [2] [] [T] [T,T])] 1)
private def lst_1296 : SState := ⟨st_1296.frags, setBit4 st_1296.lmask 1⟩
private def d176_tl : List DesubTree := [(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 1 [(DR 4),(DR 4),(DG 6 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d176_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1296 A0 0 F 3 d176_tl = true := rfl
private def d177 : DesubTree := (BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(BP 1 [(DR 4),(DR 4),(DG 6 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 2 0),(DG 2 0),(BP 1 [(DR 4),(DR 4),(DG 6 0),(DR 4),(DG 6 0),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 2 0),(DG 2 0),(DG 2 0)])
private theorem d177_ok : checkDesubTree certSigmaS1Tbl lst_1296 (A0.setP 0 2) d177 = true := rfl
private def d176_l2 : List DesubTree := d177 :: d176_tl
private theorem d176_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1296 A0 0 F 2 d176_l2 = true := checkDesubChildren_cons_of d177_ok d176_tl_ok
private def d178 : DesubTree := (DR 0)
private theorem d178_ok : checkDesubTree certSigmaS1Tbl lst_1296 (A0.setP 0 1) d178 = true := rfl
private def d176_l1 : List DesubTree := d178 :: d176_l2
private theorem d176_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1296 A0 0 F 1 d176_l1 = true := checkDesubChildren_cons_of d178_ok d176_l2_ok
private def d179 : DesubTree := (DR 0)
private theorem d179_ok : checkDesubTree certSigmaS1Tbl lst_1296 (A0.setP 0 0) d179 = true := rfl
private def d176_l0 : List DesubTree := d179 :: d176_l1
private theorem d176_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1296 A0 0 F 0 d176_l0 = true := checkDesubChildren_cons_of d179_ok d176_l1_ok
private def d176 : DesubTree := BP 0 d176_l0
private theorem d176_ok : checkDesubTree certSigmaS1Tbl lst_1296 A0 d176 = true := checkDesubTree_branchP_of rfl d176_l0_ok
private def h182 : HereWit := (DF 6)
private theorem h182_ok : checkHereWit certSigmaS1Tbl st_1296 1 [F] h182 = true := rfl
private def h184 : HereWit := (HS (SW 1297 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h184_ok : checkHereWit certSigmaS1Tbl st_1296 1 [F,F] h184 = true := rfl
private def t185 : ShortTree := PF
private theorem t185_ok : checkShortTree certSigmaS1Tbl st_1296 1 T [F,F,F] t185 = true := rfl
private def h187 : HereWit := (DF 4)
private theorem h187_ok : checkHereWit certSigmaS1Tbl st_1296 1 [F,F,T] h187 = true := rfl
private def h189 : HereWit := (HS (SW 1298 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h189_ok : checkHereWit certSigmaS1Tbl st_1296 1 [F,F,T,F] h189 = true := rfl
private def t190 : ShortTree := (SN (some (HS (SW 1299 0 2 0 0 [4,0,2,1,3,5,6]))) PF (SN (some (DF 4)) (SN (some (DF 6)) PF (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SL (DF 4))) PF) PF))) (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 4)) PF) PF)) PF) PF)))
private theorem t190_ok : checkShortTree certSigmaS1Tbl st_1296 1 T [F,F,T,F,F] t190 = true := rfl
private def t191 : ShortTree := (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 4)) (PL 6 1) (SN (some (DF 2)) (SN (some (DF 2)) (SL (DF 4)) PF) PF))) PF) PF))
private theorem t191_ok : checkShortTree certSigmaS1Tbl st_1296 1 T [F,F,T,F,T] t191 = true := rfl
private def t188 : ShortTree := SN (some h189) t190 t191
private theorem t188_ok : checkShortTree certSigmaS1Tbl st_1296 1 T [F,F,T,F] t188 = true := checkShortTree_node_of h189_ok t190_ok t191_ok
private def t192 : ShortTree := (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 4)) PF (SN (some (DF 2)) (SN (some (DF 2)) (SN (some (DF 6)) PF (SN (some (DF 4)) (SN (some (DF 6)) PF (SL (DF 4))) (SN (some (DF 2)) (SL (DF 2)) PF))) PF) PF)) PF) PF)
private theorem t192_ok : checkShortTree certSigmaS1Tbl st_1296 1 T [F,F,T,T] t192 = true := rfl
private def t186 : ShortTree := SN (some h187) t188 t192
private theorem t186_ok : checkShortTree certSigmaS1Tbl st_1296 1 T [F,F,T] t186 = true := checkShortTree_node_of h187_ok t188_ok t192_ok
private def t183 : ShortTree := SN (some h184) t185 t186
private theorem t183_ok : checkShortTree certSigmaS1Tbl st_1296 1 T [F,F] t183 = true := checkShortTree_node_of h184_ok t185_ok t186_ok
private def t193 : ShortTree := (PL 6 1)
private theorem t193_ok : checkShortTree certSigmaS1Tbl st_1296 1 T [F,T] t193 = true := rfl
private def t181 : ShortTree := SN (some h182) t183 t193
private theorem t181_ok : checkShortTree certSigmaS1Tbl st_1296 1 T [F] t181 = true := checkShortTree_node_of h182_ok t183_ok t193_ok
private def t194 : ShortTree := (PL 6 1)
private theorem t194_ok : checkShortTree certSigmaS1Tbl st_1296 1 T [T] t194 = true := rfl
private def t180 : ShortTree := SN none t181 t194
private theorem t180_ok : checkShortTree certSigmaS1Tbl st_1296 1 T [] t180 = true := checkShortTree_node_of rfl t181_ok t194_ok
private theorem st_1296_ok : ∃ st mv, certSigmaS1Tbl.get 1296 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1296) (mv := MF 1 T (LD d176) t180) rfl (checkSigmaMove_freeze_of rfl d176_ok t180_ok)

private def sl11 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)])) (SN none (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 3)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0))),
  (MF 0 T (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0),(DR 1)])) (SN none (PL 0 0) (PL 3 1))),
  (MF 0 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) (SN none (PR 0 0) (PR 1 0)))
]
private theorem sl11_ok : checkSigmaMoveSlice certSigmaS1Tbl 1297 sl11 = true := rfl

private def st_1300 : SState := (SS [(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [0,3,0] [[F],[F]] [F] []),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [1,3,1] [[F],[F]] [F] []),(SF [2,0,2] [[F],[F]] [F] []),(SF [2,1,2] [[F],[F]] [F] []),(SF [2,3,2] [[F],[F]] [F] [])] 3)
private def h197 : HereWit := (DF 1)
private theorem h197_ok : checkHereWit certSigmaS1Tbl st_1300 2 [F] h197 = true := rfl
private def t198 : ShortTree := (PR 1 2)
private theorem t198_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [F,F] t198 = true := rfl
private def h200 : HereWit := (HS (SW 696 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h200_ok : checkHereWit certSigmaS1Tbl st_1300 2 [T,F] h200 = true := rfl
private def h202 : HereWit := (HS (SW 697 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h202_ok : checkHereWit certSigmaS1Tbl st_1300 2 [F,T,F] h202 = true := rfl
private def h204 : HereWit := (DF 1)
private theorem h204_ok : checkHereWit certSigmaS1Tbl st_1300 2 [F,F,T,F] h204 = true := rfl
private def t205 : ShortTree := PF
private theorem t205_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [F,F,F,T,F] t205 = true := rfl
private def h207 : HereWit := (DF 1)
private theorem h207_ok : checkHereWit certSigmaS1Tbl st_1300 2 [T,F,F,T,F] h207 = true := rfl
private def t208 : ShortTree := (PR 1 2)
private theorem t208_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [F,T,F,F,T,F] t208 = true := rfl
private def t209 : ShortTree := (SN (some (HS (SW 698 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 699 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (DF 1)) PF (SN (some (HS (SW 700 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 701 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (DF 1)) PF (SL (DF 1))) PF) (SN (some (HS (SW 702 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (DF 1)) PF (SL (HS (SW 703 0 1 3 0 [6,1,0,2,7,3,4,5,8])))) PF))) (PR 1 2)) PF)
private theorem t209_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [T,T,F,F,T,F] t209 = true := rfl
private def t206 : ShortTree := SN (some h207) t208 t209
private theorem t206_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [T,F,F,T,F] t206 = true := checkShortTree_node_of h207_ok t208_ok t209_ok
private def t203 : ShortTree := SN (some h204) t205 t206
private theorem t203_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [F,F,T,F] t203 = true := checkShortTree_node_of h204_ok t205_ok t206_ok
private def t210 : ShortTree := PF
private theorem t210_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [T,F,T,F] t210 = true := rfl
private def t201 : ShortTree := SN (some h202) t203 t210
private theorem t201_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [F,T,F] t201 = true := checkShortTree_node_of h202_ok t203_ok t210_ok
private def h212 : HereWit := (HS (SW 704 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h212_ok : checkHereWit certSigmaS1Tbl st_1300 2 [T,T,F] h212 = true := rfl
private def h214 : HereWit := (HS (SW 705 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h214_ok : checkHereWit certSigmaS1Tbl st_1300 2 [F,T,T,F] h214 = true := rfl
private def h216 : HereWit := (DF 1)
private theorem h216_ok : checkHereWit certSigmaS1Tbl st_1300 2 [F,F,T,T,F] h216 = true := rfl
private def t217 : ShortTree := PF
private theorem t217_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [F,F,F,T,T,F] t217 = true := rfl
private def h219 : HereWit := (HS (SW 706 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h219_ok : checkHereWit certSigmaS1Tbl st_1300 2 [T,F,F,T,T,F] h219 = true := rfl
private def t220 : ShortTree := (SN (some (HS (SW 707 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (DF 1)) PF (SN (some (DF 1)) PF (SN (some (HS (SW 708 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 709 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SL (DF 1)) PF) PF))) PF)
private theorem t220_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [F,T,F,F,T,T,F] t220 = true := rfl
private def t221 : ShortTree := (SN (some (HS (SW 710 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (DF 1)) PF (SN (some (HS (SW 711 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 712 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (DF 1)) PF (SL (HS (SW 713 0 1 3 0 [6,1,0,2,7,3,4,5,8])))) PF) PF)) PF)
private theorem t221_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [T,T,F,F,T,T,F] t221 = true := rfl
private def t218 : ShortTree := SN (some h219) t220 t221
private theorem t218_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [T,F,F,T,T,F] t218 = true := checkShortTree_node_of h219_ok t220_ok t221_ok
private def t215 : ShortTree := SN (some h216) t217 t218
private theorem t215_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [F,F,T,T,F] t215 = true := checkShortTree_node_of h216_ok t217_ok t218_ok
private def h223 : HereWit := (HS (SW 714 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h223_ok : checkHereWit certSigmaS1Tbl st_1300 2 [T,F,T,T,F] h223 = true := rfl
private def h225 : HereWit := (HS (SW 715 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h225_ok : checkHereWit certSigmaS1Tbl st_1300 2 [F,T,F,T,T,F] h225 = true := rfl
private def t226 : ShortTree := (SN (some (DF 1)) PF (SN (some (HS (SW 716 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 717 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (DF 1)) PF (SN (some (DF 1)) PF (SL (HS (SW 718 0 1 3 0 [6,1,0,2,7,3,4,5,8]))))) PF) (SN (some (HS (SW 719 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (DF 1)) PF (SN (some (HS (SW 720 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SL (HS (SW 721 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF)) PF)))
private theorem t226_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [F,F,T,F,T,T,F] t226 = true := rfl
private def t227 : ShortTree := PF
private theorem t227_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [T,F,T,F,T,T,F] t227 = true := rfl
private def t224 : ShortTree := SN (some h225) t226 t227
private theorem t224_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [F,T,F,T,T,F] t224 = true := checkShortTree_node_of h225_ok t226_ok t227_ok
private def t228 : ShortTree := PF
private theorem t228_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [T,T,F,T,T,F] t228 = true := rfl
private def t222 : ShortTree := SN (some h223) t224 t228
private theorem t222_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [T,F,T,T,F] t222 = true := checkShortTree_node_of h223_ok t224_ok t228_ok
private def t213 : ShortTree := SN (some h214) t215 t222
private theorem t213_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [F,T,T,F] t213 = true := checkShortTree_node_of h214_ok t215_ok t222_ok
private def t229 : ShortTree := PF
private theorem t229_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [T,T,T,F] t229 = true := rfl
private def t211 : ShortTree := SN (some h212) t213 t229
private theorem t211_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [T,T,F] t211 = true := checkShortTree_node_of h212_ok t213_ok t229_ok
private def t199 : ShortTree := SN (some h200) t201 t211
private theorem t199_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [T,F] t199 = true := checkShortTree_node_of h200_ok t201_ok t211_ok
private def t196 : ShortTree := SN (some h197) t198 t199
private theorem t196_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [F] t196 = true := checkShortTree_node_of h197_ok t198_ok t199_ok
private def h231 : HereWit := (HS (SW 722 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h231_ok : checkHereWit certSigmaS1Tbl st_1300 2 [T] h231 = true := rfl
private def h233 : HereWit := (HS (SW 723 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h233_ok : checkHereWit certSigmaS1Tbl st_1300 2 [F,T] h233 = true := rfl
private def h235 : HereWit := (DF 1)
private theorem h235_ok : checkHereWit certSigmaS1Tbl st_1300 2 [F,F,T] h235 = true := rfl
private def t236 : ShortTree := PF
private theorem t236_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [F,F,F,T] t236 = true := rfl
private def h238 : HereWit := (HS (SW 724 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h238_ok : checkHereWit certSigmaS1Tbl st_1300 2 [T,F,F,T] h238 = true := rfl
private def t239 : ShortTree := (SN (some (HS (SW 725 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (DF 1)) PF (SN (some (DF 1)) PF (SN (some (HS (SW 726 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 727 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (DF 1)) PF (SN (some (HS (SW 728 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SL (HS (SW 729 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SL (HS (SW 730 0 1 3 0 [6,1,0,2,7,3,4,5,8]))))) PF) PF))) PF)
private theorem t239_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [F,T,F,F,T] t239 = true := rfl
private def h241 : HereWit := (HS (SW 731 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h241_ok : checkHereWit certSigmaS1Tbl st_1300 2 [T,T,F,F,T] h241 = true := rfl
private def h243 : HereWit := (HS (SW 732 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h243_ok : checkHereWit certSigmaS1Tbl st_1300 2 [F,T,T,F,F,T] h243 = true := rfl
private def t244 : ShortTree := (SN (some (DF 1)) PF (SN (some (HS (SW 733 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 734 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (DF 1)) PF (SN (some (DF 1)) PF (SL (HS (SW 735 0 1 3 0 [6,1,0,2,7,3,4,5,8]))))) PF) (SN (some (HS (SW 736 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (DF 1)) PF (SN (some (HS (SW 737 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SL (HS (SW 738 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF)) PF)))
private theorem t244_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [F,F,T,T,F,F,T] t244 = true := rfl
private def t245 : ShortTree := (SN (some (HS (SW 739 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 740 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (DF 1)) PF (SN (some (HS (SW 741 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 742 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SL (DF 1)) PF) (PR 1 2))) PF) PF)
private theorem t245_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [T,F,T,T,F,F,T] t245 = true := rfl
private def t242 : ShortTree := SN (some h243) t244 t245
private theorem t242_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [F,T,T,F,F,T] t242 = true := checkShortTree_node_of h243_ok t244_ok t245_ok
private def t246 : ShortTree := PF
private theorem t246_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [T,T,T,F,F,T] t246 = true := rfl
private def t240 : ShortTree := SN (some h241) t242 t246
private theorem t240_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [T,T,F,F,T] t240 = true := checkShortTree_node_of h241_ok t242_ok t246_ok
private def t237 : ShortTree := SN (some h238) t239 t240
private theorem t237_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [T,F,F,T] t237 = true := checkShortTree_node_of h238_ok t239_ok t240_ok
private def t234 : ShortTree := SN (some h235) t236 t237
private theorem t234_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [F,F,T] t234 = true := checkShortTree_node_of h235_ok t236_ok t237_ok
private def t247 : ShortTree := (PR 1 2)
private theorem t247_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [T,F,T] t247 = true := rfl
private def t232 : ShortTree := SN (some h233) t234 t247
private theorem t232_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [F,T] t232 = true := checkShortTree_node_of h233_ok t234_ok t247_ok
private def h249 : HereWit := (HS (SW 743 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h249_ok : checkHereWit certSigmaS1Tbl st_1300 2 [T,T] h249 = true := rfl
private def h251 : HereWit := (HS (SW 744 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h251_ok : checkHereWit certSigmaS1Tbl st_1300 2 [F,T,T] h251 = true := rfl
private def h253 : HereWit := (DF 1)
private theorem h253_ok : checkHereWit certSigmaS1Tbl st_1300 2 [F,F,T,T] h253 = true := rfl
private def t254 : ShortTree := PF
private theorem t254_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [F,F,F,T,T] t254 = true := rfl
private def h256 : HereWit := (HS (SW 745 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h256_ok : checkHereWit certSigmaS1Tbl st_1300 2 [T,F,F,T,T] h256 = true := rfl
private def t257 : ShortTree := (SN (some (HS (SW 746 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (DF 1)) PF (SN (some (DF 1)) PF (SN (some (HS (SW 747 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 748 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (DF 1)) PF (SL (DF 1))) PF) PF))) PF)
private theorem t257_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [F,T,F,F,T,T] t257 = true := rfl
private def t258 : ShortTree := (SN (some (HS (SW 749 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (DF 1)) PF (SN (some (HS (SW 750 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 751 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (DF 1)) PF (SN (some (HS (SW 752 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SL (HS (SW 753 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SL (HS (SW 754 0 1 3 0 [6,1,0,2,7,3,4,5,8]))))) PF) PF)) PF)
private theorem t258_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [T,T,F,F,T,T] t258 = true := rfl
private def t255 : ShortTree := SN (some h256) t257 t258
private theorem t255_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [T,F,F,T,T] t255 = true := checkShortTree_node_of h256_ok t257_ok t258_ok
private def t252 : ShortTree := SN (some h253) t254 t255
private theorem t252_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [F,F,T,T] t252 = true := checkShortTree_node_of h253_ok t254_ok t255_ok
private def h260 : HereWit := (HS (SW 755 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h260_ok : checkHereWit certSigmaS1Tbl st_1300 2 [T,F,T,T] h260 = true := rfl
private def h262 : HereWit := (HS (SW 756 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h262_ok : checkHereWit certSigmaS1Tbl st_1300 2 [F,T,F,T,T] h262 = true := rfl
private def h264 : HereWit := (DF 1)
private theorem h264_ok : checkHereWit certSigmaS1Tbl st_1300 2 [F,F,T,F,T,T] h264 = true := rfl
private def t265 : ShortTree := PF
private theorem t265_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [F,F,F,T,F,T,T] t265 = true := rfl
private def h267 : HereWit := (HS (SW 757 0 1 3 0 [6,1,0,2,7,3,4,5,8]))
private theorem h267_ok : checkHereWit certSigmaS1Tbl st_1300 2 [T,F,F,T,F,T,T] h267 = true := rfl
private def t268 : ShortTree := (SN (some (HS (SW 758 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (DF 1)) PF (SN (some (DF 1)) PF (SN (some (HS (SW 759 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SL (HS (SW 760 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) PF))) PF)
private theorem t268_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [F,T,F,F,T,F,T,T] t268 = true := rfl
private def t269 : ShortTree := (SN (some (HS (SW 761 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (DF 1)) PF (SN (some (HS (SW 762 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SN (some (HS (SW 763 0 1 3 0 [6,1,0,2,7,3,4,5,8]))) (SL (DF 1)) PF) PF)) PF)
private theorem t269_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [T,T,F,F,T,F,T,T] t269 = true := rfl
private def t266 : ShortTree := SN (some h267) t268 t269
private theorem t266_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [T,F,F,T,F,T,T] t266 = true := checkShortTree_node_of h267_ok t268_ok t269_ok
private def t263 : ShortTree := SN (some h264) t265 t266
private theorem t263_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [F,F,T,F,T,T] t263 = true := checkShortTree_node_of h264_ok t265_ok t266_ok
private def t270 : ShortTree := PF
private theorem t270_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [T,F,T,F,T,T] t270 = true := rfl
private def t261 : ShortTree := SN (some h262) t263 t270
private theorem t261_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [F,T,F,T,T] t261 = true := checkShortTree_node_of h262_ok t263_ok t270_ok
private def t271 : ShortTree := PF
private theorem t271_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [T,T,F,T,T] t271 = true := rfl
private def t259 : ShortTree := SN (some h260) t261 t271
private theorem t259_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [T,F,T,T] t259 = true := checkShortTree_node_of h260_ok t261_ok t271_ok
private def t250 : ShortTree := SN (some h251) t252 t259
private theorem t250_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [F,T,T] t250 = true := checkShortTree_node_of h251_ok t252_ok t259_ok
private def t272 : ShortTree := PF
private theorem t272_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [T,T,T] t272 = true := rfl
private def t248 : ShortTree := SN (some h249) t250 t272
private theorem t248_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [T,T] t248 = true := checkShortTree_node_of h249_ok t250_ok t272_ok
private def t230 : ShortTree := SN (some h231) t232 t248
private theorem t230_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [T] t230 = true := checkShortTree_node_of h231_ok t232_ok t248_ok
private def t195 : ShortTree := SN none t196 t230
private theorem t195_ok : checkShortTree certSigmaS1Tbl st_1300 2 F [] t195 = true := checkShortTree_node_of rfl t196_ok t230_ok
private theorem st_1300_ok : ∃ st mv, certSigmaS1Tbl.get 1300 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1300) (mv := MF 2 F (LS (SW 1926 0 1 2 3 [0,1,2,3,4,5,6,7,8])) t195) rfl (checkSigmaMove_freeze_of rfl rfl t195_ok)

private def st_1301 : SState := (SS [(SF [0] [] [F,T,F,F] [F,T,F]),(SF [0,0] [[F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,F] [F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,F] [F,T,F])] 1)
private def lst_1301 : SState := ⟨st_1301.frags, setBit4 st_1301.lmask 1⟩
private def d273_tl : List DesubTree := [(DL 0),(DL 0),(BP 1 [(DG 2 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(BP 1 [(DG 2 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])]
private theorem d273_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1301 A0 0 T 6 d273_tl = true := rfl
private def d274 : DesubTree := (DL 0)
private theorem d274_ok : checkDesubTree certSigmaS1Tbl lst_1301 (A0.setS 0 5) d274 = true := rfl
private def d273_l5 : List DesubTree := d274 :: d273_tl
private theorem d273_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1301 A0 0 T 5 d273_l5 = true := checkDesubChildren_cons_of d274_ok d273_tl_ok
private def d275 : DesubTree := (DL 0)
private theorem d275_ok : checkDesubTree certSigmaS1Tbl lst_1301 (A0.setS 0 4) d275 = true := rfl
private def d273_l4 : List DesubTree := d275 :: d273_l5
private theorem d273_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1301 A0 0 T 4 d273_l4 = true := checkDesubChildren_cons_of d275_ok d273_l5_ok
private def d276 : DesubTree := (DL 0)
private theorem d276_ok : checkDesubTree certSigmaS1Tbl lst_1301 (A0.setS 0 3) d276 = true := rfl
private def d273_l3 : List DesubTree := d276 :: d273_l4
private theorem d273_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1301 A0 0 T 3 d273_l3 = true := checkDesubChildren_cons_of d276_ok d273_l4_ok
private def d277 : DesubTree := (DL 0)
private theorem d277_ok : checkDesubTree certSigmaS1Tbl lst_1301 (A0.setS 0 2) d277 = true := rfl
private def d273_l2 : List DesubTree := d277 :: d273_l3
private theorem d273_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1301 A0 0 T 2 d273_l2 = true := checkDesubChildren_cons_of d277_ok d273_l3_ok
private def d278 : DesubTree := (DL 0)
private theorem d278_ok : checkDesubTree certSigmaS1Tbl lst_1301 (A0.setS 0 1) d278 = true := rfl
private def d273_l1 : List DesubTree := d278 :: d273_l2
private theorem d273_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1301 A0 0 T 1 d273_l1 = true := checkDesubChildren_cons_of d278_ok d273_l2_ok
private def d279 : DesubTree := (DL 0)
private theorem d279_ok : checkDesubTree certSigmaS1Tbl lst_1301 (A0.setS 0 0) d279 = true := rfl
private def d273_l0 : List DesubTree := d279 :: d273_l1
private theorem d273_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1301 A0 0 T 0 d273_l0 = true := checkDesubChildren_cons_of d279_ok d273_l1_ok
private def d273 : DesubTree := BS 0 d273_l0
private theorem d273_ok : checkDesubTree certSigmaS1Tbl lst_1301 A0 d273 = true := checkDesubTree_branchS_of rfl d273_l0_ok
private def h282 : HereWit := (DF 2)
private theorem h282_ok : checkHereWit certSigmaS1Tbl st_1301 1 [F] h282 = true := rfl
private def t283 : ShortTree := (PR 2 2)
private theorem t283_ok : checkShortTree certSigmaS1Tbl st_1301 1 F [F,F] t283 = true := rfl
private def h285 : HereWit := (DF 4)
private theorem h285_ok : checkHereWit certSigmaS1Tbl st_1301 1 [T,F] h285 = true := rfl
private def t286 : ShortTree := (PR 6 1)
private theorem t286_ok : checkShortTree certSigmaS1Tbl st_1301 1 F [F,T,F] t286 = true := rfl
private def h288 : HereWit := (HS (SW 1302 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h288_ok : checkHereWit certSigmaS1Tbl st_1301 1 [T,T,F] h288 = true := rfl
private def t289 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) PF))) PF) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (HS (SW 1303 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF))) (PR 6 1))
private theorem t289_ok : checkShortTree certSigmaS1Tbl st_1301 1 F [F,T,T,F] t289 = true := rfl
private def t290 : ShortTree := PF
private theorem t290_ok : checkShortTree certSigmaS1Tbl st_1301 1 F [T,T,T,F] t290 = true := rfl
private def t287 : ShortTree := SN (some h288) t289 t290
private theorem t287_ok : checkShortTree certSigmaS1Tbl st_1301 1 F [T,T,F] t287 = true := checkShortTree_node_of h288_ok t289_ok t290_ok
private def t284 : ShortTree := SN (some h285) t286 t287
private theorem t284_ok : checkShortTree certSigmaS1Tbl st_1301 1 F [T,F] t284 = true := checkShortTree_node_of h285_ok t286_ok t287_ok
private def t281 : ShortTree := SN (some h282) t283 t284
private theorem t281_ok : checkShortTree certSigmaS1Tbl st_1301 1 F [F] t281 = true := checkShortTree_node_of h282_ok t283_ok t284_ok
private def t291 : ShortTree := (PR 4 0)
private theorem t291_ok : checkShortTree certSigmaS1Tbl st_1301 1 F [T] t291 = true := rfl
private def t280 : ShortTree := SN none t281 t291
private theorem t280_ok : checkShortTree certSigmaS1Tbl st_1301 1 F [] t280 = true := checkShortTree_node_of rfl t281_ok t291_ok
private theorem st_1301_ok : ∃ st mv, certSigmaS1Tbl.get 1301 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1301) (mv := MF 1 F (LD d273) t280) rfl (checkSigmaMove_freeze_of rfl d273_ok t280_ok)

private def sl12 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 0),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 2 0),(DL 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0)])) (SN none (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (PR 2 1) (SN (some (DF 1)) (SN (some (DF 0)) (PR 1 0) (PR 2 1)) PF))) (PR 0 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))))
]
private theorem sl12_ok : checkSigmaMoveSlice certSigmaS1Tbl 1302 sl12 = true := rfl

private def st_1304 : SState := (SS [(SF [0] [] [F,F,T,F,F] [F,F,T,F]),(SF [0,0] [[F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,F] [F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,F] [F,F,T,F])] 1)
private def t293 : ShortTree := (PR 4 0)
private theorem t293_ok : checkShortTree certSigmaS1Tbl st_1304 1 F [F] t293 = true := rfl
private def h295 : HereWit := (DF 4)
private theorem h295_ok : checkHereWit certSigmaS1Tbl st_1304 1 [T] h295 = true := rfl
private def t296 : ShortTree := (PR 6 1)
private theorem t296_ok : checkShortTree certSigmaS1Tbl st_1304 1 F [F,T] t296 = true := rfl
private def h298 : HereWit := (HS (SW 1305 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h298_ok : checkHereWit certSigmaS1Tbl st_1304 1 [T,T] h298 = true := rfl
private def h300 : HereWit := (DF 4)
private theorem h300_ok : checkHereWit certSigmaS1Tbl st_1304 1 [F,T,T] h300 = true := rfl
private def h302 : HereWit := (DF 2)
private theorem h302_ok : checkHereWit certSigmaS1Tbl st_1304 1 [F,F,T,T] h302 = true := rfl
private def t303 : ShortTree := PF
private theorem t303_ok : checkShortTree certSigmaS1Tbl st_1304 1 F [F,F,F,T,T] t303 = true := rfl
private def h305 : HereWit := (DF 4)
private theorem h305_ok : checkHereWit certSigmaS1Tbl st_1304 1 [T,F,F,T,T] h305 = true := rfl
private def t306 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 2))) PF) PF))) PF)
private theorem t306_ok : checkShortTree certSigmaS1Tbl st_1304 1 F [F,T,F,F,T,T] t306 = true := rfl
private def t307 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (HS (SW 1306 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF)) PF)
private theorem t307_ok : checkShortTree certSigmaS1Tbl st_1304 1 F [T,T,F,F,T,T] t307 = true := rfl
private def t304 : ShortTree := SN (some h305) t306 t307
private theorem t304_ok : checkShortTree certSigmaS1Tbl st_1304 1 F [T,F,F,T,T] t304 = true := checkShortTree_node_of h305_ok t306_ok t307_ok
private def t301 : ShortTree := SN (some h302) t303 t304
private theorem t301_ok : checkShortTree certSigmaS1Tbl st_1304 1 F [F,F,T,T] t301 = true := checkShortTree_node_of h302_ok t303_ok t304_ok
private def t308 : ShortTree := (PR 6 1)
private theorem t308_ok : checkShortTree certSigmaS1Tbl st_1304 1 F [T,F,T,T] t308 = true := rfl
private def t299 : ShortTree := SN (some h300) t301 t308
private theorem t299_ok : checkShortTree certSigmaS1Tbl st_1304 1 F [F,T,T] t299 = true := checkShortTree_node_of h300_ok t301_ok t308_ok
private def t309 : ShortTree := PF
private theorem t309_ok : checkShortTree certSigmaS1Tbl st_1304 1 F [T,T,T] t309 = true := rfl
private def t297 : ShortTree := SN (some h298) t299 t309
private theorem t297_ok : checkShortTree certSigmaS1Tbl st_1304 1 F [T,T] t297 = true := checkShortTree_node_of h298_ok t299_ok t309_ok
private def t294 : ShortTree := SN (some h295) t296 t297
private theorem t294_ok : checkShortTree certSigmaS1Tbl st_1304 1 F [T] t294 = true := checkShortTree_node_of h295_ok t296_ok t297_ok
private def t292 : ShortTree := SN none t293 t294
private theorem t292_ok : checkShortTree certSigmaS1Tbl st_1304 1 F [] t292 = true := checkShortTree_node_of rfl t293_ok t294_ok
private theorem st_1304_ok : ∃ st mv, certSigmaS1Tbl.get 1304 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1304) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])) t292) rfl (checkSigmaMove_freeze_of rfl rfl t292_ok)

private def sl13 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl13_ok : checkSigmaMoveSlice certSigmaS1Tbl 1305 sl13 = true := rfl

private def st_1307 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F])] 1)
private def h312 : HereWit := (DF 2)
private theorem h312_ok : checkHereWit certSigmaS1Tbl st_1307 1 [F] h312 = true := rfl
private def t313 : ShortTree := (PR 2 2)
private theorem t313_ok : checkShortTree certSigmaS1Tbl st_1307 1 F [F,F] t313 = true := rfl
private def h315 : HereWit := (DF 4)
private theorem h315_ok : checkHereWit certSigmaS1Tbl st_1307 1 [T,F] h315 = true := rfl
private def t316 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 6))) PF))) (PR 2 2)) PF))) PF)
private theorem t316_ok : checkShortTree certSigmaS1Tbl st_1307 1 F [F,T,F] t316 = true := rfl
private def t317 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (HS (SW 1308 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (DF 4)))) PF) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (HS (SW 1309 0 2 0 0 [4,0,2,1,3,5,6]))) (SL (DF 4)) PF)) PF))) PF) PF)) PF)
private theorem t317_ok : checkShortTree certSigmaS1Tbl st_1307 1 F [T,T,F] t317 = true := rfl
private def t314 : ShortTree := SN (some h315) t316 t317
private theorem t314_ok : checkShortTree certSigmaS1Tbl st_1307 1 F [T,F] t314 = true := checkShortTree_node_of h315_ok t316_ok t317_ok
private def t311 : ShortTree := SN (some h312) t313 t314
private theorem t311_ok : checkShortTree certSigmaS1Tbl st_1307 1 F [F] t311 = true := checkShortTree_node_of h312_ok t313_ok t314_ok
private def t318 : ShortTree := (PR 6 1)
private theorem t318_ok : checkShortTree certSigmaS1Tbl st_1307 1 F [T] t318 = true := rfl
private def t310 : ShortTree := SN none t311 t318
private theorem t310_ok : checkShortTree certSigmaS1Tbl st_1307 1 F [] t310 = true := checkShortTree_node_of rfl t311_ok t318_ok
private theorem st_1307_ok : ∃ st mv, certSigmaS1Tbl.get 1307 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1307) (mv := MF 1 F (LS (SW 1927 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t310) rfl (checkSigmaMove_freeze_of rfl rfl t310_ok)

private def st_1308 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F,F] [F,T,T,F,F,T,F])] 0)
private def h321 : HereWit := (DF 0)
private theorem h321_ok : checkHereWit certSigmaS1Tbl st_1308 0 [F] h321 = true := rfl
private def t322 : ShortTree := (PR 0 0)
private theorem t322_ok : checkShortTree certSigmaS1Tbl st_1308 0 F [F,F] t322 = true := rfl
private def h324 : HereWit := (DF 0)
private theorem h324_ok : checkHereWit certSigmaS1Tbl st_1308 0 [T,F] h324 = true := rfl
private def t325 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 3))) PF))) (PR 0 0)) PF))) PF)
private theorem t325_ok : checkShortTree certSigmaS1Tbl st_1308 0 F [F,T,F] t325 = true := rfl
private def t326 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 1)))) PF) (PR 0 0))) PF) PF)) PF)
private theorem t326_ok : checkShortTree certSigmaS1Tbl st_1308 0 F [T,T,F] t326 = true := rfl
private def t323 : ShortTree := SN (some h324) t325 t326
private theorem t323_ok : checkShortTree certSigmaS1Tbl st_1308 0 F [T,F] t323 = true := checkShortTree_node_of h324_ok t325_ok t326_ok
private def t320 : ShortTree := SN (some h321) t322 t323
private theorem t320_ok : checkShortTree certSigmaS1Tbl st_1308 0 F [F] t320 = true := checkShortTree_node_of h321_ok t322_ok t323_ok
private def t327 : ShortTree := (PR 0 0)
private theorem t327_ok : checkShortTree certSigmaS1Tbl st_1308 0 F [T] t327 = true := rfl
private def t319 : ShortTree := SN none t320 t327
private theorem t319_ok : checkShortTree certSigmaS1Tbl st_1308 0 F [] t319 = true := checkShortTree_node_of rfl t320_ok t327_ok
private theorem st_1308_ok : ∃ st mv, certSigmaS1Tbl.get 1308 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1308) (mv := MF 0 F (LS (SW 1928 0 1 0 0 [0,1,2,3,4,5,6])) t319) rfl (checkSigmaMove_freeze_of rfl rfl t319_ok)

private def sl14 : List SigmaMove := [
  (MF 0 T (LS (SW 1929 0 1 0 0 [0,1,2,3,4,5,6])) (SN none (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF))) (PL 1 0))) (PL 0 0)) (PL 0 0))) PF) PF))))
]
private theorem sl14_ok : checkSigmaMoveSlice certSigmaS1Tbl 1309 sl14 = true := rfl

private def st_1310 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F] [F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F,T,F,F] [F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,T,F,F,T,F,F] [F,F,T,T,F,F,T,F])] 1)
private def t329 : ShortTree := (PL 4 0)
private theorem t329_ok : checkShortTree certSigmaS1Tbl st_1310 1 T [F] t329 = true := rfl
private def h331 : HereWit := (DF 4)
private theorem h331_ok : checkHereWit certSigmaS1Tbl st_1310 1 [T] h331 = true := rfl
private def h333 : HereWit := (DF 4)
private theorem h333_ok : checkHereWit certSigmaS1Tbl st_1310 1 [T,F] h333 = true := rfl
private def t334 : ShortTree := (PL 4 0)
private theorem t334_ok : checkShortTree certSigmaS1Tbl st_1310 1 T [T,F,F] t334 = true := rfl
private def h336 : HereWit := (DF 2)
private theorem h336_ok : checkHereWit certSigmaS1Tbl st_1310 1 [T,F,T] h336 = true := rfl
private def t337 : ShortTree := PF
private theorem t337_ok : checkShortTree certSigmaS1Tbl st_1310 1 T [T,F,T,F] t337 = true := rfl
private def t338 : ShortTree := (SN (some (HS (SW 1311 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (HS (SW 1312 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SL (DF 2)) PF) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 6)) (SL (DF 4)) PF)) PF) PF))) PF) PF)
private theorem t338_ok : checkShortTree certSigmaS1Tbl st_1310 1 T [T,F,T,T] t338 = true := rfl
private def t335 : ShortTree := SN (some h336) t337 t338
private theorem t335_ok : checkShortTree certSigmaS1Tbl st_1310 1 T [T,F,T] t335 = true := checkShortTree_node_of h336_ok t337_ok t338_ok
private def t332 : ShortTree := SN (some h333) t334 t335
private theorem t332_ok : checkShortTree certSigmaS1Tbl st_1310 1 T [T,F] t332 = true := checkShortTree_node_of h333_ok t334_ok t335_ok
private def t339 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 4)) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) PF) PF)
private theorem t339_ok : checkShortTree certSigmaS1Tbl st_1310 1 T [T,T] t339 = true := rfl
private def t330 : ShortTree := SN (some h331) t332 t339
private theorem t330_ok : checkShortTree certSigmaS1Tbl st_1310 1 T [T] t330 = true := checkShortTree_node_of h331_ok t332_ok t339_ok
private def t328 : ShortTree := SN none t329 t330
private theorem t328_ok : checkShortTree certSigmaS1Tbl st_1310 1 T [] t328 = true := checkShortTree_node_of rfl t329_ok t330_ok
private theorem st_1310_ok : ∃ st mv, certSigmaS1Tbl.get 1310 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1310) (mv := MF 1 T (LD (BP 0 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t328) rfl (checkSigmaMove_freeze_of rfl rfl t328_ok)

private def sl15 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl15_ok : checkSigmaMoveSlice certSigmaS1Tbl 1311 sl15 = true := rfl

private def st_1313 : SState := (SS [(SF [0] [] [F,T,F,F,T,T,F,F,T,F,F] [F,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,F,T,T,F,F,T,F,F] [F,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,F,T,T,F,F,T,F,F] [F,T,F,F,T,T,F,F,T,F])] 1)
private def t340 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) PF))) (PL 4 0))) PF) PF))) (PL 4 0)))
private theorem t340_ok : checkShortTree certSigmaS1Tbl st_1313 1 T [] t340 = true := rfl
private theorem st_1313_ok : ∃ st mv, certSigmaS1Tbl.get 1313 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1313) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0)])) t340) rfl (checkSigmaMove_freeze_of rfl rfl t340_ok)

private def st_1314 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,T,F,F,T,F,F] [F,F,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,F,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,F,T,T,F,F,T,F,F] [F,F,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,F,T,T,F,F,T,F,F] [F,F,T,F,F,T,T,F,F,T,F])] 1)
private def t341 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) PF))) (PL 4 0))) PF) PF))) (PL 4 0)))
private theorem t341_ok : checkShortTree certSigmaS1Tbl st_1314 1 T [] t341 = true := rfl
private theorem st_1314_ok : ∃ st mv, certSigmaS1Tbl.get 1314 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1314) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0)])) t341) rfl (checkSigmaMove_freeze_of rfl rfl t341_ok)

private def st_1315 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F] [F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F] [F,T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F] [F,T,T,F,F,T,T,F,F,T,F])] 1)
private def t343 : ShortTree := (PR 4 0)
private theorem t343_ok : checkShortTree certSigmaS1Tbl st_1315 1 F [F] t343 = true := rfl
private def h345 : HereWit := (HS (SW 1316 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h345_ok : checkHereWit certSigmaS1Tbl st_1315 1 [T] h345 = true := rfl
private def h347 : HereWit := (DF 4)
private theorem h347_ok : checkHereWit certSigmaS1Tbl st_1315 1 [F,T] h347 = true := rfl
private def h349 : HereWit := (DF 2)
private theorem h349_ok : checkHereWit certSigmaS1Tbl st_1315 1 [F,F,T] h349 = true := rfl
private def t350 : ShortTree := PF
private theorem t350_ok : checkShortTree certSigmaS1Tbl st_1315 1 F [F,F,F,T] t350 = true := rfl
private def h352 : HereWit := (DF 4)
private theorem h352_ok : checkHereWit certSigmaS1Tbl st_1315 1 [T,F,F,T] h352 = true := rfl
private def t353 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SL (DF 4)))) PF) PF))) PF)
private theorem t353_ok : checkShortTree certSigmaS1Tbl st_1315 1 F [F,T,F,F,T] t353 = true := rfl
private def t354 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (HS (SW 1317 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) (PR 2 2))) PF) PF)) PF)
private theorem t354_ok : checkShortTree certSigmaS1Tbl st_1315 1 F [T,T,F,F,T] t354 = true := rfl
private def t351 : ShortTree := SN (some h352) t353 t354
private theorem t351_ok : checkShortTree certSigmaS1Tbl st_1315 1 F [T,F,F,T] t351 = true := checkShortTree_node_of h352_ok t353_ok t354_ok
private def t348 : ShortTree := SN (some h349) t350 t351
private theorem t348_ok : checkShortTree certSigmaS1Tbl st_1315 1 F [F,F,T] t348 = true := checkShortTree_node_of h349_ok t350_ok t351_ok
private def t355 : ShortTree := (PR 2 2)
private theorem t355_ok : checkShortTree certSigmaS1Tbl st_1315 1 F [T,F,T] t355 = true := rfl
private def t346 : ShortTree := SN (some h347) t348 t355
private theorem t346_ok : checkShortTree certSigmaS1Tbl st_1315 1 F [F,T] t346 = true := checkShortTree_node_of h347_ok t348_ok t355_ok
private def t356 : ShortTree := (PR 4 0)
private theorem t356_ok : checkShortTree certSigmaS1Tbl st_1315 1 F [T,T] t356 = true := rfl
private def t344 : ShortTree := SN (some h345) t346 t356
private theorem t344_ok : checkShortTree certSigmaS1Tbl st_1315 1 F [T] t344 = true := checkShortTree_node_of h345_ok t346_ok t356_ok
private def t342 : ShortTree := SN none t343 t344
private theorem t342_ok : checkShortTree certSigmaS1Tbl st_1315 1 F [] t342 = true := checkShortTree_node_of rfl t343_ok t344_ok
private theorem st_1315_ok : ∃ st mv, certSigmaS1Tbl.get 1315 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1315) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t342) rfl (checkSigmaMove_freeze_of rfl rfl t342_ok)

private def sl16 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PR 1 0) (PR 2 1))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PR 1 0) (PR 0 0)))
]
private theorem sl16_ok : checkSigmaMoveSlice certSigmaS1Tbl 1316 sl16 = true := rfl

private def st_1318 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F])] 1)
private def h359 : HereWit := (DF 2)
private theorem h359_ok : checkHereWit certSigmaS1Tbl st_1318 1 [F] h359 = true := rfl
private def t360 : ShortTree := (PR 2 2)
private theorem t360_ok : checkShortTree certSigmaS1Tbl st_1318 1 F [F,F] t360 = true := rfl
private def h362 : HereWit := (DF 4)
private theorem h362_ok : checkHereWit certSigmaS1Tbl st_1318 1 [T,F] h362 = true := rfl
private def t363 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF))) (PR 2 2)) PF))) PF)
private theorem t363_ok : checkShortTree certSigmaS1Tbl st_1318 1 F [F,T,F] t363 = true := rfl
private def t364 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (HS (SW 1319 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (HS (SW 1320 0 2 0 0 [0,4,1,2,3,6,5]))))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t364_ok : checkShortTree certSigmaS1Tbl st_1318 1 F [T,T,F] t364 = true := rfl
private def t361 : ShortTree := SN (some h362) t363 t364
private theorem t361_ok : checkShortTree certSigmaS1Tbl st_1318 1 F [T,F] t361 = true := checkShortTree_node_of h362_ok t363_ok t364_ok
private def t358 : ShortTree := SN (some h359) t360 t361
private theorem t358_ok : checkShortTree certSigmaS1Tbl st_1318 1 F [F] t358 = true := checkShortTree_node_of h359_ok t360_ok t361_ok
private def t365 : ShortTree := (PR 4 0)
private theorem t365_ok : checkShortTree certSigmaS1Tbl st_1318 1 F [T] t365 = true := rfl
private def t357 : ShortTree := SN none t358 t365
private theorem t357_ok : checkShortTree certSigmaS1Tbl st_1318 1 F [] t357 = true := checkShortTree_node_of rfl t358_ok t365_ok
private theorem st_1318_ok : ∃ st mv, certSigmaS1Tbl.get 1318 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1318) (mv := MF 1 F (LS (SW 1930 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t357) rfl (checkSigmaMove_freeze_of rfl rfl t357_ok)

private def st_1319 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [F] []),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F])] 0)
private def h368 : HereWit := (DF 0)
private theorem h368_ok : checkHereWit certSigmaS1Tbl st_1319 0 [F] h368 = true := rfl
private def t369 : ShortTree := (PR 0 0)
private theorem t369_ok : checkShortTree certSigmaS1Tbl st_1319 0 F [F,F] t369 = true := rfl
private def h371 : HereWit := (DF 0)
private theorem h371_ok : checkHereWit certSigmaS1Tbl st_1319 0 [T,F] h371 = true := rfl
private def t372 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF))) (PR 0 0)) PF))) PF)
private theorem t372_ok : checkShortTree certSigmaS1Tbl st_1319 0 F [F,T,F] t372 = true := rfl
private def t373 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (HS (SW 1932 1 0 0 0 [1,2,0]))))) PF) (PR 0 0))) PF) PF)) PF)
private theorem t373_ok : checkShortTree certSigmaS1Tbl st_1319 0 F [T,T,F] t373 = true := rfl
private def t370 : ShortTree := SN (some h371) t372 t373
private theorem t370_ok : checkShortTree certSigmaS1Tbl st_1319 0 F [T,F] t370 = true := checkShortTree_node_of h371_ok t372_ok t373_ok
private def t367 : ShortTree := SN (some h368) t369 t370
private theorem t367_ok : checkShortTree certSigmaS1Tbl st_1319 0 F [F] t367 = true := checkShortTree_node_of h368_ok t369_ok t370_ok
private def t374 : ShortTree := (PR 0 0)
private theorem t374_ok : checkShortTree certSigmaS1Tbl st_1319 0 F [T] t374 = true := rfl
private def t366 : ShortTree := SN none t367 t374
private theorem t366_ok : checkShortTree certSigmaS1Tbl st_1319 0 F [] t366 = true := checkShortTree_node_of rfl t367_ok t374_ok
private theorem st_1319_ok : ∃ st mv, certSigmaS1Tbl.get 1319 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1319) (mv := MF 0 F (LS (SW 1931 0 1 0 0 [0,1,2,3,4,5,6])) t366) rfl (checkSigmaMove_freeze_of rfl rfl t366_ok)

private def st_1320 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F,F] [F,T,F,T,T,F,F,T,T,F,F,T,F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F])] 0)
private def h377 : HereWit := (DF 0)
private theorem h377_ok : checkHereWit certSigmaS1Tbl st_1320 0 [F] h377 = true := rfl
private def t378 : ShortTree := (PR 0 0)
private theorem t378_ok : checkShortTree certSigmaS1Tbl st_1320 0 F [F,F] t378 = true := rfl
private def h380 : HereWit := (DF 0)
private theorem h380_ok : checkHereWit certSigmaS1Tbl st_1320 0 [T,F] h380 = true := rfl
private def t381 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 0))) PF))) (PR 0 0)) PF))) PF)
private theorem t381_ok : checkShortTree certSigmaS1Tbl st_1320 0 F [F,T,F] t381 = true := rfl
private def t382 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (HS (SW 1932 1 0 0 0 [0,1,2]))) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (PR 0 0))) PF) PF)) PF)
private theorem t382_ok : checkShortTree certSigmaS1Tbl st_1320 0 F [T,T,F] t382 = true := rfl
private def t379 : ShortTree := SN (some h380) t381 t382
private theorem t379_ok : checkShortTree certSigmaS1Tbl st_1320 0 F [T,F] t379 = true := checkShortTree_node_of h380_ok t381_ok t382_ok
private def t376 : ShortTree := SN (some h377) t378 t379
private theorem t376_ok : checkShortTree certSigmaS1Tbl st_1320 0 F [F] t376 = true := checkShortTree_node_of h377_ok t378_ok t379_ok
private def t383 : ShortTree := (PR 0 0)
private theorem t383_ok : checkShortTree certSigmaS1Tbl st_1320 0 F [T] t383 = true := rfl
private def t375 : ShortTree := SN none t376 t383
private theorem t375_ok : checkShortTree certSigmaS1Tbl st_1320 0 F [] t375 = true := checkShortTree_node_of rfl t376_ok t383_ok
private theorem st_1320_ok : ∃ st mv, certSigmaS1Tbl.get 1320 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1320) (mv := MF 0 F (LS (SW 1933 0 1 0 0 [0,1,2,3,4,5,6])) t375) rfl (checkSigmaMove_freeze_of rfl rfl t375_ok)

private def st_1321 : SState := (SS [(SF [0] [] [F,T,T,F,F] [F,T,T,F]),(SF [0,0] [[F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F] [F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F] [F,T,T,F])] 1)
private def lst_1321 : SState := ⟨st_1321.frags, setBit4 st_1321.lmask 1⟩
private def d384_tl : List DesubTree := [(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)]
private theorem d384_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1321 A0 0 F 2 d384_tl = true := rfl
private def d385_tl : List DesubTree := [(DG 2 0),(DG 2 0),(BP 1 [(DR 4),(DG 6 0),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 2 1),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)]),(DG 2 0),(BP 1 [(DR 4),(DG 6 0),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DG 2 1),(DL 0),(DG 1 0),(DL 0),(DG 1 0)]),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4)])]
private theorem d385_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1321 (A0.setP 0 1) 1 T 6 d385_tl = true := rfl
private def d386 : DesubTree := (DG 2 0)
private theorem d386_ok : checkDesubTree certSigmaS1Tbl lst_1321 ((A0.setP 0 1).setS 1 5) d386 = true := rfl
private def d385_l5 : List DesubTree := d386 :: d385_tl
private theorem d385_l5_ok : checkDesubChildren certSigmaS1Tbl lst_1321 (A0.setP 0 1) 1 T 5 d385_l5 = true := checkDesubChildren_cons_of d386_ok d385_tl_ok
private def d387 : DesubTree := (DG 2 0)
private theorem d387_ok : checkDesubTree certSigmaS1Tbl lst_1321 ((A0.setP 0 1).setS 1 4) d387 = true := rfl
private def d385_l4 : List DesubTree := d387 :: d385_l5
private theorem d385_l4_ok : checkDesubChildren certSigmaS1Tbl lst_1321 (A0.setP 0 1) 1 T 4 d385_l4 = true := checkDesubChildren_cons_of d387_ok d385_l5_ok
private def d388 : DesubTree := (DG 2 0)
private theorem d388_ok : checkDesubTree certSigmaS1Tbl lst_1321 ((A0.setP 0 1).setS 1 3) d388 = true := rfl
private def d385_l3 : List DesubTree := d388 :: d385_l4
private theorem d385_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1321 (A0.setP 0 1) 1 T 3 d385_l3 = true := checkDesubChildren_cons_of d388_ok d385_l4_ok
private def d389 : DesubTree := (DG 2 0)
private theorem d389_ok : checkDesubTree certSigmaS1Tbl lst_1321 ((A0.setP 0 1).setS 1 2) d389 = true := rfl
private def d385_l2 : List DesubTree := d389 :: d385_l3
private theorem d385_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1321 (A0.setP 0 1) 1 T 2 d385_l2 = true := checkDesubChildren_cons_of d389_ok d385_l3_ok
private def d390 : DesubTree := (DG 2 0)
private theorem d390_ok : checkDesubTree certSigmaS1Tbl lst_1321 ((A0.setP 0 1).setS 1 1) d390 = true := rfl
private def d385_l1 : List DesubTree := d390 :: d385_l2
private theorem d385_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1321 (A0.setP 0 1) 1 T 1 d385_l1 = true := checkDesubChildren_cons_of d390_ok d385_l2_ok
private def d391 : DesubTree := (DG 2 0)
private theorem d391_ok : checkDesubTree certSigmaS1Tbl lst_1321 ((A0.setP 0 1).setS 1 0) d391 = true := rfl
private def d385_l0 : List DesubTree := d391 :: d385_l1
private theorem d385_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1321 (A0.setP 0 1) 1 T 0 d385_l0 = true := checkDesubChildren_cons_of d391_ok d385_l1_ok
private def d385 : DesubTree := BS 1 d385_l0
private theorem d385_ok : checkDesubTree certSigmaS1Tbl lst_1321 (A0.setP 0 1) d385 = true := checkDesubTree_branchS_of rfl d385_l0_ok
private def d384_l1 : List DesubTree := d385 :: d384_tl
private theorem d384_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1321 A0 0 F 1 d384_l1 = true := checkDesubChildren_cons_of d385_ok d384_tl_ok
private def d392 : DesubTree := (DR 0)
private theorem d392_ok : checkDesubTree certSigmaS1Tbl lst_1321 (A0.setP 0 0) d392 = true := rfl
private def d384_l0 : List DesubTree := d392 :: d384_l1
private theorem d384_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1321 A0 0 F 0 d384_l0 = true := checkDesubChildren_cons_of d392_ok d384_l1_ok
private def d384 : DesubTree := BP 0 d384_l0
private theorem d384_ok : checkDesubTree certSigmaS1Tbl lst_1321 A0 d384 = true := checkDesubTree_branchP_of rfl d384_l0_ok
private def t394 : ShortTree := (PL 4 0)
private theorem t394_ok : checkShortTree certSigmaS1Tbl st_1321 1 T [F] t394 = true := rfl
private def h396 : HereWit := (HS (SW 1322 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h396_ok : checkHereWit certSigmaS1Tbl st_1321 1 [T] h396 = true := rfl
private def h398 : HereWit := (HS (SW 1302 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h398_ok : checkHereWit certSigmaS1Tbl st_1321 1 [T,F] h398 = true := rfl
private def h400 : HereWit := (DF 2)
private theorem h400_ok : checkHereWit certSigmaS1Tbl st_1321 1 [T,F,F] h400 = true := rfl
private def t401 : ShortTree := PF
private theorem t401_ok : checkShortTree certSigmaS1Tbl st_1321 1 T [T,F,F,F] t401 = true := rfl
private def h403 : HereWit := (DF 6)
private theorem h403_ok : checkHereWit certSigmaS1Tbl st_1321 1 [T,F,F,T] h403 = true := rfl
private def t404 : ShortTree := (SN (some (DF 2)) (PL 2 1) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 2)) PF (SL (DF 2))) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)))
private theorem t404_ok : checkShortTree certSigmaS1Tbl st_1321 1 T [T,F,F,T,F] t404 = true := rfl
private def t405 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 6)) (SL (DF 2)) (PL 2 1))) PF) PF)) PF) PF)
private theorem t405_ok : checkShortTree certSigmaS1Tbl st_1321 1 T [T,F,F,T,T] t405 = true := rfl
private def t402 : ShortTree := SN (some h403) t404 t405
private theorem t402_ok : checkShortTree certSigmaS1Tbl st_1321 1 T [T,F,F,T] t402 = true := checkShortTree_node_of h403_ok t404_ok t405_ok
private def t399 : ShortTree := SN (some h400) t401 t402
private theorem t399_ok : checkShortTree certSigmaS1Tbl st_1321 1 T [T,F,F] t399 = true := checkShortTree_node_of h400_ok t401_ok t402_ok
private def t406 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 6)) PF)) PF) PF))) PF) PF))
private theorem t406_ok : checkShortTree certSigmaS1Tbl st_1321 1 T [T,F,T] t406 = true := rfl
private def t397 : ShortTree := SN (some h398) t399 t406
private theorem t397_ok : checkShortTree certSigmaS1Tbl st_1321 1 T [T,F] t397 = true := checkShortTree_node_of h398_ok t399_ok t406_ok
private def t407 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (HS (SW 1323 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 6)) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF))) (PL 4 0)) (PL 4 0))) PF) PF)
private theorem t407_ok : checkShortTree certSigmaS1Tbl st_1321 1 T [T,T] t407 = true := rfl
private def t395 : ShortTree := SN (some h396) t397 t407
private theorem t395_ok : checkShortTree certSigmaS1Tbl st_1321 1 T [T] t395 = true := checkShortTree_node_of h396_ok t397_ok t407_ok
private def t393 : ShortTree := SN none t394 t395
private theorem t393_ok : checkShortTree certSigmaS1Tbl st_1321 1 T [] t393 = true := checkShortTree_node_of rfl t394_ok t395_ok
private theorem st_1321_ok : ∃ st mv, certSigmaS1Tbl.get 1321 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1321) (mv := MF 1 T (LD d384) t393) rfl (checkSigmaMove_freeze_of rfl d384_ok t393_ok)

private def sl17 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 1 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) PF) PF))))
]
private theorem sl17_ok : checkSigmaMoveSlice certSigmaS1Tbl 1322 sl17 = true := rfl

private def sl18 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (SN (some (DF 1)) (PL 1 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 1)) (PL 1 0) (PL 0 0)) (PL 0 0))) PF) PF))))
]
private theorem sl18_ok : checkSigmaMoveSlice certSigmaS1Tbl 1323 sl18 = true := rfl

private def st_1324 : SState := (SS [(SF [0] [] [F,F,T,T,F,F] [F,F,T,T,F]),(SF [0,0] [[F,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F] [F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,T,F,F] [F,F,T,T,F])] 1)
private def t409 : ShortTree := (PL 4 0)
private theorem t409_ok : checkShortTree certSigmaS1Tbl st_1324 1 T [F] t409 = true := rfl
private def h411 : HereWit := (HS (SW 1325 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h411_ok : checkHereWit certSigmaS1Tbl st_1324 1 [T] h411 = true := rfl
private def h413 : HereWit := (DF 4)
private theorem h413_ok : checkHereWit certSigmaS1Tbl st_1324 1 [T,F] h413 = true := rfl
private def h415 : HereWit := (DF 2)
private theorem h415_ok : checkHereWit certSigmaS1Tbl st_1324 1 [T,F,F] h415 = true := rfl
private def t416 : ShortTree := PF
private theorem t416_ok : checkShortTree certSigmaS1Tbl st_1324 1 T [T,F,F,F] t416 = true := rfl
private def h418 : HereWit := (DF 4)
private theorem h418_ok : checkHereWit certSigmaS1Tbl st_1324 1 [T,F,F,T] h418 = true := rfl
private def t419 : ShortTree := (SN (some (DF 2)) (PL 2 1) (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 2))) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)))
private theorem t419_ok : checkShortTree certSigmaS1Tbl st_1324 1 T [T,F,F,T,F] t419 = true := rfl
private def t420 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (PL 2 1))) PF) PF)) PF) PF)
private theorem t420_ok : checkShortTree certSigmaS1Tbl st_1324 1 T [T,F,F,T,T] t420 = true := rfl
private def t417 : ShortTree := SN (some h418) t419 t420
private theorem t417_ok : checkShortTree certSigmaS1Tbl st_1324 1 T [T,F,F,T] t417 = true := checkShortTree_node_of h418_ok t419_ok t420_ok
private def t414 : ShortTree := SN (some h415) t416 t417
private theorem t414_ok : checkShortTree certSigmaS1Tbl st_1324 1 T [T,F,F] t414 = true := checkShortTree_node_of h415_ok t416_ok t417_ok
private def t421 : ShortTree := (PL 4 0)
private theorem t421_ok : checkShortTree certSigmaS1Tbl st_1324 1 T [T,F,T] t421 = true := rfl
private def t412 : ShortTree := SN (some h413) t414 t421
private theorem t412_ok : checkShortTree certSigmaS1Tbl st_1324 1 T [T,F] t412 = true := checkShortTree_node_of h413_ok t414_ok t421_ok
private def t422 : ShortTree := (PL 4 0)
private theorem t422_ok : checkShortTree certSigmaS1Tbl st_1324 1 T [T,T] t422 = true := rfl
private def t410 : ShortTree := SN (some h411) t412 t422
private theorem t410_ok : checkShortTree certSigmaS1Tbl st_1324 1 T [T] t410 = true := checkShortTree_node_of h411_ok t412_ok t422_ok
private def t408 : ShortTree := SN none t409 t410
private theorem t408_ok : checkShortTree certSigmaS1Tbl st_1324 1 T [] t408 = true := checkShortTree_node_of rfl t409_ok t410_ok
private theorem st_1324_ok : ∃ st mv, certSigmaS1Tbl.get 1324 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1324) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t408) rfl (checkSigmaMove_freeze_of rfl rfl t408_ok)

private def sl19 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 3 1))),
  (MF 1 T (LS (SW 1934 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) (PL 2 1) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 2))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))))
]
private theorem sl19_ok : checkSigmaMoveSlice certSigmaS1Tbl 1325 sl19 = true := rfl

private def st_1327 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,T,F,F] [F,F,T,F,F,T,T,F]),(SF [0,0] [[F,F,T,F,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,F,T,T,F,F] [F,F,T,F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,F,T,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,F,T,T,F,F] [F,F,T,F,F,T,T,F])] 1)
private def t423 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) (PL 2 1) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 2))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0)))
private theorem t423_ok : checkShortTree certSigmaS1Tbl st_1327 1 T [] t423 = true := rfl
private theorem st_1327_ok : ∃ st mv, certSigmaS1Tbl.get 1327 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1327) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t423) rfl (checkSigmaMove_freeze_of rfl rfl t423_ok)

private def st_1328 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,T,F])] 1)
private def t424 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) (PL 2 1) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 2))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0)))
private theorem t424_ok : checkShortTree certSigmaS1Tbl st_1328 1 T [] t424 = true := rfl
private theorem st_1328_ok : ∃ st mv, certSigmaS1Tbl.get 1328 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1328) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t424) rfl (checkSigmaMove_freeze_of rfl rfl t424_ok)

private def st_1329 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,T,F,F] [F,F,T,T,F,F,T,F,F,T,T,F]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,T,F,F] [F,F,T,T,F,F,T,F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,T,F,F,T,F,F,T,T,F,F] [F,F,T,T,F,F,T,F,F,T,T,F])] 1)
private def t425 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) (PL 2 1) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 2))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0)))
private theorem t425_ok : checkShortTree certSigmaS1Tbl st_1329 1 T [] t425 = true := rfl
private theorem st_1329_ok : ∃ st mv, certSigmaS1Tbl.get 1329 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1329) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t425) rfl (checkSigmaMove_freeze_of rfl rfl t425_ok)

private def st_1330 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F] [F,T,T,F,F,T,T,F]),(SF [0,0] [[F,T,T,F,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F] [F,T,T,F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T,F,F] [F,T,T,F,F,T,T,F])] 1)
private def t427 : ShortTree := (PR 4 0)
private theorem t427_ok : checkShortTree certSigmaS1Tbl st_1330 1 F [F] t427 = true := rfl
private def h429 : HereWit := (DF 4)
private theorem h429_ok : checkHereWit certSigmaS1Tbl st_1330 1 [T] h429 = true := rfl
private def h431 : HereWit := (DF 4)
private theorem h431_ok : checkHereWit certSigmaS1Tbl st_1330 1 [F,T] h431 = true := rfl
private def h433 : HereWit := (DF 2)
private theorem h433_ok : checkHereWit certSigmaS1Tbl st_1330 1 [F,F,T] h433 = true := rfl
private def t434 : ShortTree := PF
private theorem t434_ok : checkShortTree certSigmaS1Tbl st_1330 1 F [F,F,F,T] t434 = true := rfl
private def h436 : HereWit := (HS (SW 1331 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h436_ok : checkHereWit certSigmaS1Tbl st_1330 1 [T,F,F,T] h436 = true := rfl
private def t437 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SL (DF 4)))) PF) PF))) PF)
private theorem t437_ok : checkShortTree certSigmaS1Tbl st_1330 1 F [F,T,F,F,T] t437 = true := rfl
private def t438 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (HS (SW 1332 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 4)) (SL (DF 2)) PF) (PR 2 2))) PF) PF)) PF)
private theorem t438_ok : checkShortTree certSigmaS1Tbl st_1330 1 F [T,T,F,F,T] t438 = true := rfl
private def t435 : ShortTree := SN (some h436) t437 t438
private theorem t435_ok : checkShortTree certSigmaS1Tbl st_1330 1 F [T,F,F,T] t435 = true := checkShortTree_node_of h436_ok t437_ok t438_ok
private def t432 : ShortTree := SN (some h433) t434 t435
private theorem t432_ok : checkShortTree certSigmaS1Tbl st_1330 1 F [F,F,T] t432 = true := checkShortTree_node_of h433_ok t434_ok t435_ok
private def t439 : ShortTree := (PR 2 2)
private theorem t439_ok : checkShortTree certSigmaS1Tbl st_1330 1 F [T,F,T] t439 = true := rfl
private def t430 : ShortTree := SN (some h431) t432 t439
private theorem t430_ok : checkShortTree certSigmaS1Tbl st_1330 1 F [F,T] t430 = true := checkShortTree_node_of h431_ok t432_ok t439_ok
private def t440 : ShortTree := (PR 4 0)
private theorem t440_ok : checkShortTree certSigmaS1Tbl st_1330 1 F [T,T] t440 = true := rfl
private def t428 : ShortTree := SN (some h429) t430 t440
private theorem t428_ok : checkShortTree certSigmaS1Tbl st_1330 1 F [T] t428 = true := checkShortTree_node_of h429_ok t430_ok t440_ok
private def t426 : ShortTree := SN none t427 t428
private theorem t426_ok : checkShortTree certSigmaS1Tbl st_1330 1 F [] t426 = true := checkShortTree_node_of rfl t427_ok t428_ok
private theorem st_1330_ok : ∃ st mv, certSigmaS1Tbl.get 1330 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1330) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t426) rfl (checkSigmaMove_freeze_of rfl rfl t426_ok)

private def sl20 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PR 1 0) (PR 0 0))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PR 1 0) (PR 0 0)))
]
private theorem sl20_ok : checkSigmaMoveSlice certSigmaS1Tbl 1331 sl20 = true := rfl

private def st_1333 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F] [F,T,F,T,T,F,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F] [F,T,F,T,T,F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F,F,T,T,F,F] [F,T,F,T,T,F,F,T,T,F])] 1)
private def t442 : ShortTree := (PL 4 0)
private theorem t442_ok : checkShortTree certSigmaS1Tbl st_1333 1 T [F] t442 = true := rfl
private def h444 : HereWit := (DF 4)
private theorem h444_ok : checkHereWit certSigmaS1Tbl st_1333 1 [T] h444 = true := rfl
private def h446 : HereWit := (HS (SW 1303 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h446_ok : checkHereWit certSigmaS1Tbl st_1333 1 [T,F] h446 = true := rfl
private def h448 : HereWit := (DF 2)
private theorem h448_ok : checkHereWit certSigmaS1Tbl st_1333 1 [T,F,F] h448 = true := rfl
private def t449 : ShortTree := PF
private theorem t449_ok : checkShortTree certSigmaS1Tbl st_1333 1 T [T,F,F,F] t449 = true := rfl
private def h451 : HereWit := (DF 4)
private theorem h451_ok : checkHereWit certSigmaS1Tbl st_1333 1 [T,F,F,T] h451 = true := rfl
private def t452 : ShortTree := (SN (some (DF 2)) (PL 2 1) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (HS (SW 1334 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 2))) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)))
private theorem t452_ok : checkShortTree certSigmaS1Tbl st_1333 1 T [T,F,F,T,F] t452 = true := rfl
private def t453 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (PL 2 1))) PF) PF)) PF) PF)
private theorem t453_ok : checkShortTree certSigmaS1Tbl st_1333 1 T [T,F,F,T,T] t453 = true := rfl
private def t450 : ShortTree := SN (some h451) t452 t453
private theorem t450_ok : checkShortTree certSigmaS1Tbl st_1333 1 T [T,F,F,T] t450 = true := checkShortTree_node_of h451_ok t452_ok t453_ok
private def t447 : ShortTree := SN (some h448) t449 t450
private theorem t447_ok : checkShortTree certSigmaS1Tbl st_1333 1 T [T,F,F] t447 = true := checkShortTree_node_of h448_ok t449_ok t450_ok
private def t454 : ShortTree := (PL 4 0)
private theorem t454_ok : checkShortTree certSigmaS1Tbl st_1333 1 T [T,F,T] t454 = true := rfl
private def t445 : ShortTree := SN (some h446) t447 t454
private theorem t445_ok : checkShortTree certSigmaS1Tbl st_1333 1 T [T,F] t445 = true := checkShortTree_node_of h446_ok t447_ok t454_ok
private def t455 : ShortTree := (PL 4 0)
private theorem t455_ok : checkShortTree certSigmaS1Tbl st_1333 1 T [T,T] t455 = true := rfl
private def t443 : ShortTree := SN (some h444) t445 t455
private theorem t443_ok : checkShortTree certSigmaS1Tbl st_1333 1 T [T] t443 = true := checkShortTree_node_of h444_ok t445_ok t455_ok
private def t441 : ShortTree := SN none t442 t443
private theorem t441_ok : checkShortTree certSigmaS1Tbl st_1333 1 T [] t441 = true := checkShortTree_node_of rfl t442_ok t443_ok
private theorem st_1333_ok : ∃ st mv, certSigmaS1Tbl.get 1333 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1333) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t441) rfl (checkSigmaMove_freeze_of rfl rfl t441_ok)

private def sl21 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))))
]
private theorem sl21_ok : checkSigmaMoveSlice certSigmaS1Tbl 1334 sl21 = true := rfl

private def st_1335 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,T,F])] 1)
private def t457 : ShortTree := (PL 4 0)
private theorem t457_ok : checkShortTree certSigmaS1Tbl st_1335 1 T [F] t457 = true := rfl
private def h459 : HereWit := (HS (SW 1336 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h459_ok : checkHereWit certSigmaS1Tbl st_1335 1 [T] h459 = true := rfl
private def h461 : HereWit := (DF 4)
private theorem h461_ok : checkHereWit certSigmaS1Tbl st_1335 1 [T,F] h461 = true := rfl
private def h463 : HereWit := (DF 2)
private theorem h463_ok : checkHereWit certSigmaS1Tbl st_1335 1 [T,F,F] h463 = true := rfl
private def t464 : ShortTree := PF
private theorem t464_ok : checkShortTree certSigmaS1Tbl st_1335 1 T [T,F,F,F] t464 = true := rfl
private def h466 : HereWit := (DF 4)
private theorem h466_ok : checkHereWit certSigmaS1Tbl st_1335 1 [T,F,F,T] h466 = true := rfl
private def t467 : ShortTree := (SN (some (DF 2)) (PL 2 1) (SN (some (DF 2)) PF (SN (some (HS (SW 1337 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 2))) (SN (some (DF 4)) (SL (DF 4)) PF))) PF) PF)))
private theorem t467_ok : checkShortTree certSigmaS1Tbl st_1335 1 T [T,F,F,T,F] t467 = true := rfl
private def t468 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (PL 2 1))) PF) PF)) PF) PF)
private theorem t468_ok : checkShortTree certSigmaS1Tbl st_1335 1 T [T,F,F,T,T] t468 = true := rfl
private def t465 : ShortTree := SN (some h466) t467 t468
private theorem t465_ok : checkShortTree certSigmaS1Tbl st_1335 1 T [T,F,F,T] t465 = true := checkShortTree_node_of h466_ok t467_ok t468_ok
private def t462 : ShortTree := SN (some h463) t464 t465
private theorem t462_ok : checkShortTree certSigmaS1Tbl st_1335 1 T [T,F,F] t462 = true := checkShortTree_node_of h463_ok t464_ok t465_ok
private def t469 : ShortTree := (PL 4 0)
private theorem t469_ok : checkShortTree certSigmaS1Tbl st_1335 1 T [T,F,T] t469 = true := rfl
private def t460 : ShortTree := SN (some h461) t462 t469
private theorem t460_ok : checkShortTree certSigmaS1Tbl st_1335 1 T [T,F] t460 = true := checkShortTree_node_of h461_ok t462_ok t469_ok
private def t470 : ShortTree := (PL 4 0)
private theorem t470_ok : checkShortTree certSigmaS1Tbl st_1335 1 T [T,T] t470 = true := rfl
private def t458 : ShortTree := SN (some h459) t460 t470
private theorem t458_ok : checkShortTree certSigmaS1Tbl st_1335 1 T [T] t458 = true := checkShortTree_node_of h459_ok t460_ok t470_ok
private def t456 : ShortTree := SN none t457 t458
private theorem t456_ok : checkShortTree certSigmaS1Tbl st_1335 1 T [] t456 = true := checkShortTree_node_of rfl t457_ok t458_ok
private theorem st_1335_ok : ∃ st mv, certSigmaS1Tbl.get 1335 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1335) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0)])) t456) rfl (checkSigmaMove_freeze_of rfl rfl t456_ok)

private def sl22 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PR 0 0) (PR 3 1))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl22_ok : checkSigmaMoveSlice certSigmaS1Tbl 1336 sl22 = true := rfl

private def sl23 : List SigmaMove := [
  (MF 1 T (LS (SW 1935 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (PL 2 1))) PF) PF)) PF) PF))) (PL 4 0)) (PL 4 0))))
]
private theorem sl23_ok : checkSigmaMoveSlice certSigmaS1Tbl 1338 sl23 = true := rfl

private def st_1339 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F])] 1)
private def h473 : HereWit := (DF 2)
private theorem h473_ok : checkHereWit certSigmaS1Tbl st_1339 1 [F] h473 = true := rfl
private def t474 : ShortTree := (PR 2 2)
private theorem t474_ok : checkShortTree certSigmaS1Tbl st_1339 1 F [F,F] t474 = true := rfl
private def h476 : HereWit := (DF 4)
private theorem h476_ok : checkHereWit certSigmaS1Tbl st_1339 1 [T,F] h476 = true := rfl
private def t477 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SN (some (HS (SW 1308 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 2))) PF) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (HS (SW 1319 0 2 0 0 [0,4,1,2,3,6,5])))) PF))) (PR 2 2)) PF))) PF)
private theorem t477_ok : checkShortTree certSigmaS1Tbl st_1339 1 F [F,T,F] t477 = true := rfl
private def t478 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (HS (SW 1340 0 2 0 0 [0,4,1,2,3,6,5]))))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t478_ok : checkShortTree certSigmaS1Tbl st_1339 1 F [T,T,F] t478 = true := rfl
private def t475 : ShortTree := SN (some h476) t477 t478
private theorem t475_ok : checkShortTree certSigmaS1Tbl st_1339 1 F [T,F] t475 = true := checkShortTree_node_of h476_ok t477_ok t478_ok
private def t472 : ShortTree := SN (some h473) t474 t475
private theorem t472_ok : checkShortTree certSigmaS1Tbl st_1339 1 F [F] t472 = true := checkShortTree_node_of h473_ok t474_ok t475_ok
private def t479 : ShortTree := (PR 4 0)
private theorem t479_ok : checkShortTree certSigmaS1Tbl st_1339 1 F [T] t479 = true := rfl
private def t471 : ShortTree := SN none t472 t479
private theorem t471_ok : checkShortTree certSigmaS1Tbl st_1339 1 F [] t471 = true := checkShortTree_node_of rfl t472_ok t479_ok
private theorem st_1339_ok : ∃ st mv, certSigmaS1Tbl.get 1339 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1339) (mv := MF 1 F (LS (SW 1936 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t471) rfl (checkSigmaMove_freeze_of rfl rfl t471_ok)

private def st_1340 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F]] [F] []),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F] [F,T,F,T,T,F]),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F])] 0)
private def h482 : HereWit := (DF 0)
private theorem h482_ok : checkHereWit certSigmaS1Tbl st_1340 0 [F] h482 = true := rfl
private def t483 : ShortTree := (PR 0 0)
private theorem t483_ok : checkShortTree certSigmaS1Tbl st_1340 0 F [F,F] t483 = true := rfl
private def h485 : HereWit := (DF 0)
private theorem h485_ok : checkHereWit certSigmaS1Tbl st_1340 0 [T,F] h485 = true := rfl
private def t486 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 3)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (HS (SW 1932 1 0 0 0 [1,0,2])))) PF))) (PR 0 0)) PF))) PF)
private theorem t486_ok : checkShortTree certSigmaS1Tbl st_1340 0 F [F,T,F] t486 = true := rfl
private def t487 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (PR 0 0))) PF) PF)) PF)
private theorem t487_ok : checkShortTree certSigmaS1Tbl st_1340 0 F [T,T,F] t487 = true := rfl
private def t484 : ShortTree := SN (some h485) t486 t487
private theorem t484_ok : checkShortTree certSigmaS1Tbl st_1340 0 F [T,F] t484 = true := checkShortTree_node_of h485_ok t486_ok t487_ok
private def t481 : ShortTree := SN (some h482) t483 t484
private theorem t481_ok : checkShortTree certSigmaS1Tbl st_1340 0 F [F] t481 = true := checkShortTree_node_of h482_ok t483_ok t484_ok
private def t488 : ShortTree := (PR 0 0)
private theorem t488_ok : checkShortTree certSigmaS1Tbl st_1340 0 F [T] t488 = true := rfl
private def t480 : ShortTree := SN none t481 t488
private theorem t480_ok : checkShortTree certSigmaS1Tbl st_1340 0 F [] t480 = true := checkShortTree_node_of rfl t481_ok t488_ok
private theorem st_1340_ok : ∃ st mv, certSigmaS1Tbl.get 1340 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1340) (mv := MF 0 F (LS (SW 1937 0 1 0 0 [0,1,2,3,4,5,6])) t480) rfl (checkSigmaMove_freeze_of rfl rfl t480_ok)

private def st_1341 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F] [F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F] [F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,T,T,F,F] [F,F,T,F,T,T,F])] 1)
private def t490 : ShortTree := (PL 4 0)
private theorem t490_ok : checkShortTree certSigmaS1Tbl st_1341 1 T [F] t490 = true := rfl
private def h492 : HereWit := (DF 4)
private theorem h492_ok : checkHereWit certSigmaS1Tbl st_1341 1 [T] h492 = true := rfl
private def t493 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (HS (SW 1342 0 2 0 0 [0,4,1,2,3,6,5]))) (SL (DF 4)) PF)) PF) PF))) PF) PF)))
private theorem t493_ok : checkShortTree certSigmaS1Tbl st_1341 1 T [T,F] t493 = true := rfl
private def h495 : HereWit := (DF 4)
private theorem h495_ok : checkHereWit certSigmaS1Tbl st_1341 1 [T,T] h495 = true := rfl
private def t496 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (HS (SW 1343 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (HS (SW 1344 0 2 0 0 [0,4,1,2,3,6,5]))) (SL (DF 4)) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 6))) PF) PF))) (PL 4 0)) (PL 4 0))) PF)
private theorem t496_ok : checkShortTree certSigmaS1Tbl st_1341 1 T [T,T,F] t496 = true := rfl
private def t497 : ShortTree := PF
private theorem t497_ok : checkShortTree certSigmaS1Tbl st_1341 1 T [T,T,T] t497 = true := rfl
private def t494 : ShortTree := SN (some h495) t496 t497
private theorem t494_ok : checkShortTree certSigmaS1Tbl st_1341 1 T [T,T] t494 = true := checkShortTree_node_of h495_ok t496_ok t497_ok
private def t491 : ShortTree := SN (some h492) t493 t494
private theorem t491_ok : checkShortTree certSigmaS1Tbl st_1341 1 T [T] t491 = true := checkShortTree_node_of h492_ok t493_ok t494_ok
private def t489 : ShortTree := SN none t490 t491
private theorem t489_ok : checkShortTree certSigmaS1Tbl st_1341 1 T [] t489 = true := checkShortTree_node_of rfl t490_ok t491_ok
private theorem st_1341_ok : ∃ st mv, certSigmaS1Tbl.get 1341 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1341) (mv := MF 1 T (LD (BP 0 [(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t489) rfl (checkSigmaMove_freeze_of rfl rfl t489_ok)

private def sl24 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (PR 3 1))) (PR 0 0)) (PR 1 0)))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl24_ok : checkSigmaMoveSlice certSigmaS1Tbl 1342 sl24 = true := rfl

private def st_1345 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T,T,F,F] [F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,F,T,F,T,T,F,F] [F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,F,T,F,T,T,F,F] [F,T,F,F,T,F,T,T,F])] 1)
private def h500 : HereWit := (DF 2)
private theorem h500_ok : checkHereWit certSigmaS1Tbl st_1345 1 [F] h500 = true := rfl
private def t501 : ShortTree := (PR 2 2)
private theorem t501_ok : checkShortTree certSigmaS1Tbl st_1345 1 F [F,F] t501 = true := rfl
private def h503 : HereWit := (DF 4)
private theorem h503_ok : checkHereWit certSigmaS1Tbl st_1345 1 [T,F] h503 = true := rfl
private def t504 : ShortTree := (PR 4 0)
private theorem t504_ok : checkShortTree certSigmaS1Tbl st_1345 1 F [F,T,F] t504 = true := rfl
private def h506 : HereWit := (DF 4)
private theorem h506_ok : checkHereWit certSigmaS1Tbl st_1345 1 [T,T,F] h506 = true := rfl
private def t507 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 4)) (SL (DF 2)) PF) PF))) PF) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (HS (SW 1334 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF))) (PR 4 0))
private theorem t507_ok : checkShortTree certSigmaS1Tbl st_1345 1 F [F,T,T,F] t507 = true := rfl
private def t508 : ShortTree := PF
private theorem t508_ok : checkShortTree certSigmaS1Tbl st_1345 1 F [T,T,T,F] t508 = true := rfl
private def t505 : ShortTree := SN (some h506) t507 t508
private theorem t505_ok : checkShortTree certSigmaS1Tbl st_1345 1 F [T,T,F] t505 = true := checkShortTree_node_of h506_ok t507_ok t508_ok
private def t502 : ShortTree := SN (some h503) t504 t505
private theorem t502_ok : checkShortTree certSigmaS1Tbl st_1345 1 F [T,F] t502 = true := checkShortTree_node_of h503_ok t504_ok t505_ok
private def t499 : ShortTree := SN (some h500) t501 t502
private theorem t499_ok : checkShortTree certSigmaS1Tbl st_1345 1 F [F] t499 = true := checkShortTree_node_of h500_ok t501_ok t502_ok
private def t509 : ShortTree := (PR 4 0)
private theorem t509_ok : checkShortTree certSigmaS1Tbl st_1345 1 F [T] t509 = true := rfl
private def t498 : ShortTree := SN none t499 t509
private theorem t498_ok : checkShortTree certSigmaS1Tbl st_1345 1 F [] t498 = true := checkShortTree_node_of rfl t499_ok t509_ok
private theorem st_1345_ok : ∃ st mv, certSigmaS1Tbl.get 1345 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1345) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0)])) t498) rfl (checkSigmaMove_freeze_of rfl rfl t498_ok)

private def st_1346 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F,T,T,F,F] [F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,F,T,F,T,T,F,F] [F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,F,T,F,T,T,F,F] [F,F,T,F,F,T,F,T,T,F])] 1)
private def t511 : ShortTree := (PR 4 0)
private theorem t511_ok : checkShortTree certSigmaS1Tbl st_1346 1 F [F] t511 = true := rfl
private def h513 : HereWit := (DF 4)
private theorem h513_ok : checkHereWit certSigmaS1Tbl st_1346 1 [T] h513 = true := rfl
private def t514 : ShortTree := (PR 4 0)
private theorem t514_ok : checkShortTree certSigmaS1Tbl st_1346 1 F [F,T] t514 = true := rfl
private def h516 : HereWit := (DF 4)
private theorem h516_ok : checkHereWit certSigmaS1Tbl st_1346 1 [T,T] h516 = true := rfl
private def h518 : HereWit := (DF 4)
private theorem h518_ok : checkHereWit certSigmaS1Tbl st_1346 1 [F,T,T] h518 = true := rfl
private def h520 : HereWit := (DF 2)
private theorem h520_ok : checkHereWit certSigmaS1Tbl st_1346 1 [F,F,T,T] h520 = true := rfl
private def t521 : ShortTree := PF
private theorem t521_ok : checkShortTree certSigmaS1Tbl st_1346 1 F [F,F,F,T,T] t521 = true := rfl
private def t522 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 2))) PF) PF))) PF) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (HS (SW 1347 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SL (DF 4)))) PF) PF)) PF))
private theorem t522_ok : checkShortTree certSigmaS1Tbl st_1346 1 F [T,F,F,T,T] t522 = true := rfl
private def t519 : ShortTree := SN (some h520) t521 t522
private theorem t519_ok : checkShortTree certSigmaS1Tbl st_1346 1 F [F,F,T,T] t519 = true := checkShortTree_node_of h520_ok t521_ok t522_ok
private def t523 : ShortTree := (PR 4 0)
private theorem t523_ok : checkShortTree certSigmaS1Tbl st_1346 1 F [T,F,T,T] t523 = true := rfl
private def t517 : ShortTree := SN (some h518) t519 t523
private theorem t517_ok : checkShortTree certSigmaS1Tbl st_1346 1 F [F,T,T] t517 = true := checkShortTree_node_of h518_ok t519_ok t523_ok
private def t524 : ShortTree := PF
private theorem t524_ok : checkShortTree certSigmaS1Tbl st_1346 1 F [T,T,T] t524 = true := rfl
private def t515 : ShortTree := SN (some h516) t517 t524
private theorem t515_ok : checkShortTree certSigmaS1Tbl st_1346 1 F [T,T] t515 = true := checkShortTree_node_of h516_ok t517_ok t524_ok
private def t512 : ShortTree := SN (some h513) t514 t515
private theorem t512_ok : checkShortTree certSigmaS1Tbl st_1346 1 F [T] t512 = true := checkShortTree_node_of h513_ok t514_ok t515_ok
private def t510 : ShortTree := SN none t511 t512
private theorem t510_ok : checkShortTree certSigmaS1Tbl st_1346 1 F [] t510 = true := checkShortTree_node_of rfl t511_ok t512_ok
private theorem st_1346_ok : ∃ st mv, certSigmaS1Tbl.get 1346 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1346) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0)])) t510) rfl (checkSigmaMove_freeze_of rfl rfl t510_ok)

private def sl25 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl25_ok : checkSigmaMoveSlice certSigmaS1Tbl 1347 sl25 = true := rfl

private def st_1348 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F,T,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,F,T,F,T,T,F])] 1)
private def h527 : HereWit := (DF 2)
private theorem h527_ok : checkHereWit certSigmaS1Tbl st_1348 1 [F] h527 = true := rfl
private def t528 : ShortTree := (PR 2 2)
private theorem t528_ok : checkShortTree certSigmaS1Tbl st_1348 1 F [F,F] t528 = true := rfl
private def h530 : HereWit := (DF 4)
private theorem h530_ok : checkHereWit certSigmaS1Tbl st_1348 1 [T,F] h530 = true := rfl
private def t531 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SN (some (DF 6)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (HS (SW 1320 0 2 0 0 [4,0,2,1,3,5,6])))) PF))) (PR 2 2)) PF))) PF)
private theorem t531_ok : checkShortTree certSigmaS1Tbl st_1348 1 F [F,T,F] t531 = true := rfl
private def t532 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (HS (SW 1340 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 4)) PF)) PF))) PF) PF)) PF)
private theorem t532_ok : checkShortTree certSigmaS1Tbl st_1348 1 F [T,T,F] t532 = true := rfl
private def t529 : ShortTree := SN (some h530) t531 t532
private theorem t529_ok : checkShortTree certSigmaS1Tbl st_1348 1 F [T,F] t529 = true := checkShortTree_node_of h530_ok t531_ok t532_ok
private def t526 : ShortTree := SN (some h527) t528 t529
private theorem t526_ok : checkShortTree certSigmaS1Tbl st_1348 1 F [F] t526 = true := checkShortTree_node_of h527_ok t528_ok t529_ok
private def t533 : ShortTree := (PR 4 0)
private theorem t533_ok : checkShortTree certSigmaS1Tbl st_1348 1 F [T] t533 = true := rfl
private def t525 : ShortTree := SN none t526 t533
private theorem t525_ok : checkShortTree certSigmaS1Tbl st_1348 1 F [] t525 = true := checkShortTree_node_of rfl t526_ok t533_ok
private theorem st_1348_ok : ∃ st mv, certSigmaS1Tbl.get 1348 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1348) (mv := MF 1 F (LS (SW 1938 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t525) rfl (checkSigmaMove_freeze_of rfl rfl t525_ok)

private def st_1349 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,T,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,T,T,F,F] [F,T,T,F,F,T,F,T,T,F])] 1)
private def t534 : ShortTree := (SN none (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (HS (SW 1350 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 4)))) PF) PF))) PF) (PR 4 0))) (PR 2 2)) (PR 4 0)))
private theorem t534_ok : checkShortTree certSigmaS1Tbl st_1349 1 F [] t534 = true := rfl
private theorem st_1349_ok : ∃ st mv, certSigmaS1Tbl.get 1349 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1349) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])) t534) rfl (checkSigmaMove_freeze_of rfl rfl t534_ok)

private def sl26 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PR 1 0) (PR 0 0)))
]
private theorem sl26_ok : checkSigmaMoveSlice certSigmaS1Tbl 1350 sl26 = true := rfl

private def st_1351 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,F,T,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F,F,T,F,T,T,F,F] [F,T,F,T,T,F,F,T,F,T,T,F])] 1)
private def t536 : ShortTree := (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SN (some (HS (SW 1309 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 2))) PF) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF))) (PR 2 2)) PF))) PF) (PR 4 0)))
private theorem t536_ok : checkShortTree certSigmaS1Tbl st_1351 1 F [F] t536 = true := rfl
private def t537 : ShortTree := (PR 4 0)
private theorem t537_ok : checkShortTree certSigmaS1Tbl st_1351 1 F [T] t537 = true := rfl
private def t535 : ShortTree := SN none t536 t537
private theorem t535_ok : checkShortTree certSigmaS1Tbl st_1351 1 F [] t535 = true := checkShortTree_node_of rfl t536_ok t537_ok
private theorem st_1351_ok : ∃ st mv, certSigmaS1Tbl.get 1351 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1351) (mv := MF 1 F (LS (SW 1939 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t535) rfl (checkSigmaMove_freeze_of rfl rfl t535_ok)

private def st_1352 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,F,T,T,F]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F,T,T,F,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,F,T,T,F]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F,T,T,F,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,F,T,T,F,F] [F,F,T,F,T,T,F,F,T,F,T,T,F])] 1)
private def t539 : ShortTree := (PL 4 0)
private theorem t539_ok : checkShortTree certSigmaS1Tbl st_1352 1 T [F] t539 = true := rfl
private def h541 : HereWit := (DF 4)
private theorem h541_ok : checkHereWit certSigmaS1Tbl st_1352 1 [T] h541 = true := rfl
private def t542 : ShortTree := (PL 4 0)
private theorem t542_ok : checkShortTree certSigmaS1Tbl st_1352 1 T [T,F] t542 = true := rfl
private def h544 : HereWit := (DF 4)
private theorem h544_ok : checkHereWit certSigmaS1Tbl st_1352 1 [T,T] h544 = true := rfl
private def t545 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (HS (SW 1353 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 4)) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (HS (SW 1354 0 2 0 0 [0,4,1,2,3,6,5])))) PF) PF))) (PL 4 0)) (PL 4 0))) PF)
private theorem t545_ok : checkShortTree certSigmaS1Tbl st_1352 1 T [T,T,F] t545 = true := rfl
private def t546 : ShortTree := PF
private theorem t546_ok : checkShortTree certSigmaS1Tbl st_1352 1 T [T,T,T] t546 = true := rfl
private def t543 : ShortTree := SN (some h544) t545 t546
private theorem t543_ok : checkShortTree certSigmaS1Tbl st_1352 1 T [T,T] t543 = true := checkShortTree_node_of h544_ok t545_ok t546_ok
private def t540 : ShortTree := SN (some h541) t542 t543
private theorem t540_ok : checkShortTree certSigmaS1Tbl st_1352 1 T [T] t540 = true := checkShortTree_node_of h541_ok t542_ok t543_ok
private def t538 : ShortTree := SN none t539 t540
private theorem t538_ok : checkShortTree certSigmaS1Tbl st_1352 1 T [] t538 = true := checkShortTree_node_of rfl t539_ok t540_ok
private theorem st_1352_ok : ∃ st mv, certSigmaS1Tbl.get 1352 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1352) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])])) t538) rfl (checkSigmaMove_freeze_of rfl rfl t538_ok)

private def sl27 : List SigmaMove := [
  (MF 0 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1)])) (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (PR 3 1))) (PR 0 0)) (PR 0 0)))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl27_ok : checkSigmaMoveSlice certSigmaS1Tbl 1353 sl27 = true := rfl

private def st_1355 : SState := (SS [(SF [0] [] [F,T,F] [F,T]),(SF [0,0] [[F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F] [F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F] [F,T])] 1)
private def lst_1355 : SState := ⟨st_1355.frags, setBit4 st_1355.lmask 1⟩
private def d547_tl : List DesubTree := [(DL 0),(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(BS 1 [(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4),(DG 6 0),(DL 4),(DL 4),(DL 4),(DG 6 0),(DL 4)]),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)]
private theorem d547_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1355 A0 0 T 4 d547_tl = true := rfl
private def d548 : DesubTree := (BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)])
private theorem d548_ok : checkDesubTree certSigmaS1Tbl lst_1355 (A0.setS 0 3) d548 = true := rfl
private def d547_l3 : List DesubTree := d548 :: d547_tl
private theorem d547_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1355 A0 0 T 3 d547_l3 = true := checkDesubChildren_cons_of d548_ok d547_tl_ok
private def d549 : DesubTree := (DL 0)
private theorem d549_ok : checkDesubTree certSigmaS1Tbl lst_1355 (A0.setS 0 2) d549 = true := rfl
private def d547_l2 : List DesubTree := d549 :: d547_l3
private theorem d547_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1355 A0 0 T 2 d547_l2 = true := checkDesubChildren_cons_of d549_ok d547_l3_ok
private def d550 : DesubTree := (DL 0)
private theorem d550_ok : checkDesubTree certSigmaS1Tbl lst_1355 (A0.setS 0 1) d550 = true := rfl
private def d547_l1 : List DesubTree := d550 :: d547_l2
private theorem d547_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1355 A0 0 T 1 d547_l1 = true := checkDesubChildren_cons_of d550_ok d547_l2_ok
private def d551 : DesubTree := (DL 0)
private theorem d551_ok : checkDesubTree certSigmaS1Tbl lst_1355 (A0.setS 0 0) d551 = true := rfl
private def d547_l0 : List DesubTree := d551 :: d547_l1
private theorem d547_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1355 A0 0 T 0 d547_l0 = true := checkDesubChildren_cons_of d551_ok d547_l1_ok
private def d547 : DesubTree := BS 0 d547_l0
private theorem d547_ok : checkDesubTree certSigmaS1Tbl lst_1355 A0 d547 = true := checkDesubTree_branchS_of rfl d547_l0_ok
private def h554 : HereWit := (DF 2)
private theorem h554_ok : checkHereWit certSigmaS1Tbl st_1355 1 [F] h554 = true := rfl
private def t555 : ShortTree := (PR 2 2)
private theorem t555_ok : checkShortTree certSigmaS1Tbl st_1355 1 F [F,F] t555 = true := rfl
private def h557 : HereWit := (DF 4)
private theorem h557_ok : checkHereWit certSigmaS1Tbl st_1355 1 [T,F] h557 = true := rfl
private def t558 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 2))) PF) (SN (some (HS (SW 1316 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 2)) PF (SL (DF 4))) PF))) (PR 2 2)) PF))) PF)
private theorem t558_ok : checkShortTree certSigmaS1Tbl st_1355 1 F [F,T,F] t558 = true := rfl
private def h560 : HereWit := (HS (SW 1322 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h560_ok : checkHereWit certSigmaS1Tbl st_1355 1 [T,T,F] h560 = true := rfl
private def h562 : HereWit := (HS (SW 1325 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h562_ok : checkHereWit certSigmaS1Tbl st_1355 1 [F,T,T,F] h562 = true := rfl
private def t563 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) PF))) PF) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (HS (SW 1336 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF)))
private theorem t563_ok : checkShortTree certSigmaS1Tbl st_1355 1 F [F,F,T,T,F] t563 = true := rfl
private def t564 : ShortTree := (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (DF 4)))) PF) (PR 6 1))) PF) PF)
private theorem t564_ok : checkShortTree certSigmaS1Tbl st_1355 1 F [T,F,T,T,F] t564 = true := rfl
private def t561 : ShortTree := SN (some h562) t563 t564
private theorem t561_ok : checkShortTree certSigmaS1Tbl st_1355 1 F [F,T,T,F] t561 = true := checkShortTree_node_of h562_ok t563_ok t564_ok
private def t565 : ShortTree := PF
private theorem t565_ok : checkShortTree certSigmaS1Tbl st_1355 1 F [T,T,T,F] t565 = true := rfl
private def t559 : ShortTree := SN (some h560) t561 t565
private theorem t559_ok : checkShortTree certSigmaS1Tbl st_1355 1 F [T,T,F] t559 = true := checkShortTree_node_of h560_ok t561_ok t565_ok
private def t556 : ShortTree := SN (some h557) t558 t559
private theorem t556_ok : checkShortTree certSigmaS1Tbl st_1355 1 F [T,F] t556 = true := checkShortTree_node_of h557_ok t558_ok t559_ok
private def t553 : ShortTree := SN (some h554) t555 t556
private theorem t553_ok : checkShortTree certSigmaS1Tbl st_1355 1 F [F] t553 = true := checkShortTree_node_of h554_ok t555_ok t556_ok
private def t566 : ShortTree := (PR 6 1)
private theorem t566_ok : checkShortTree certSigmaS1Tbl st_1355 1 F [T] t566 = true := rfl
private def t552 : ShortTree := SN none t553 t566
private theorem t552_ok : checkShortTree certSigmaS1Tbl st_1355 1 F [] t552 = true := checkShortTree_node_of rfl t553_ok t566_ok
private theorem st_1355_ok : ∃ st mv, certSigmaS1Tbl.get 1355 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1355) (mv := MF 1 F (LD d547) t552) rfl (checkSigmaMove_freeze_of rfl d547_ok t552_ok)

private def st_1356 : SState := (SS [(SF [0] [] [F,F,T,F] [F,F,T]),(SF [0,0] [[F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F] [F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F] [F,F,T])] 1)
private def lst_1356 : SState := ⟨st_1356.frags, setBit4 st_1356.lmask 1⟩
private def d567_tl : List DesubTree := [(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]),(DR 0),(DR 0)]
private theorem d567_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1356 A0 0 F 1 d567_tl = true := rfl
private def d568_tl : List DesubTree := [(DG 2 0),(BP 1 [(DG 6 0),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 2 1),(DL 0)]),(DR 4),(DR 4)]),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0)]
private theorem d568_tl_ok : checkDesubChildren certSigmaS1Tbl lst_1356 (A0.setP 0 0) 1 T 4 d568_tl = true := rfl
private def d569 : DesubTree := (BP 1 [(DG 6 0),(DR 4),(DR 4),(DR 4),(DR 4),(DR 4),(BS 0 [(DL 0),(DL 0),(DL 0),(DG 1 0),(DL 0),(DG 1 0),(DL 0),(DL 0),(DL 0),(DG 2 1),(DL 0)]),(DR 4),(DR 4)])
private theorem d569_ok : checkDesubTree certSigmaS1Tbl lst_1356 ((A0.setP 0 0).setS 1 3) d569 = true := rfl
private def d568_l3 : List DesubTree := d569 :: d568_tl
private theorem d568_l3_ok : checkDesubChildren certSigmaS1Tbl lst_1356 (A0.setP 0 0) 1 T 3 d568_l3 = true := checkDesubChildren_cons_of d569_ok d568_tl_ok
private def d570 : DesubTree := (DG 2 0)
private theorem d570_ok : checkDesubTree certSigmaS1Tbl lst_1356 ((A0.setP 0 0).setS 1 2) d570 = true := rfl
private def d568_l2 : List DesubTree := d570 :: d568_l3
private theorem d568_l2_ok : checkDesubChildren certSigmaS1Tbl lst_1356 (A0.setP 0 0) 1 T 2 d568_l2 = true := checkDesubChildren_cons_of d570_ok d568_l3_ok
private def d571 : DesubTree := (DG 2 0)
private theorem d571_ok : checkDesubTree certSigmaS1Tbl lst_1356 ((A0.setP 0 0).setS 1 1) d571 = true := rfl
private def d568_l1 : List DesubTree := d571 :: d568_l2
private theorem d568_l1_ok : checkDesubChildren certSigmaS1Tbl lst_1356 (A0.setP 0 0) 1 T 1 d568_l1 = true := checkDesubChildren_cons_of d571_ok d568_l2_ok
private def d572 : DesubTree := (DG 2 0)
private theorem d572_ok : checkDesubTree certSigmaS1Tbl lst_1356 ((A0.setP 0 0).setS 1 0) d572 = true := rfl
private def d568_l0 : List DesubTree := d572 :: d568_l1
private theorem d568_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1356 (A0.setP 0 0) 1 T 0 d568_l0 = true := checkDesubChildren_cons_of d572_ok d568_l1_ok
private def d568 : DesubTree := BS 1 d568_l0
private theorem d568_ok : checkDesubTree certSigmaS1Tbl lst_1356 (A0.setP 0 0) d568 = true := checkDesubTree_branchS_of rfl d568_l0_ok
private def d567_l0 : List DesubTree := d568 :: d567_tl
private theorem d567_l0_ok : checkDesubChildren certSigmaS1Tbl lst_1356 A0 0 F 0 d567_l0 = true := checkDesubChildren_cons_of d568_ok d567_tl_ok
private def d567 : DesubTree := BP 0 d567_l0
private theorem d567_ok : checkDesubTree certSigmaS1Tbl lst_1356 A0 d567 = true := checkDesubTree_branchP_of rfl d567_l0_ok
private def t574 : ShortTree := (PR 4 0)
private theorem t574_ok : checkShortTree certSigmaS1Tbl st_1356 1 F [F] t574 = true := rfl
private def h576 : HereWit := (DF 4)
private theorem h576_ok : checkHereWit certSigmaS1Tbl st_1356 1 [T] h576 = true := rfl
private def t577 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (DF 4)))) PF) (SN (some (HS (SW 1357 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 6)) PF)) PF))) (PR 4 0)) PF))) (PR 2 2))
private theorem t577_ok : checkShortTree certSigmaS1Tbl st_1356 1 F [F,T] t577 = true := rfl
private def h579 : HereWit := (HS (SW 1358 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h579_ok : checkHereWit certSigmaS1Tbl st_1356 1 [T,T] h579 = true := rfl
private def h581 : HereWit := (HS (SW 1359 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h581_ok : checkHereWit certSigmaS1Tbl st_1356 1 [F,T,T] h581 = true := rfl
private def h583 : HereWit := (DF 2)
private theorem h583_ok : checkHereWit certSigmaS1Tbl st_1356 1 [F,F,T,T] h583 = true := rfl
private def t584 : ShortTree := PF
private theorem t584_ok : checkShortTree certSigmaS1Tbl st_1356 1 F [F,F,F,T,T] t584 = true := rfl
private def h586 : HereWit := (DF 4)
private theorem h586_ok : checkHereWit certSigmaS1Tbl st_1356 1 [T,F,F,T,T] h586 = true := rfl
private def t587 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 2))) PF) PF))) PF)
private theorem t587_ok : checkShortTree certSigmaS1Tbl st_1356 1 F [F,T,F,F,T,T] t587 = true := rfl
private def t588 : ShortTree := (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (HS (SW 1360 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 4)) (SL (DF 6)))) PF) PF)) PF)
private theorem t588_ok : checkShortTree certSigmaS1Tbl st_1356 1 F [T,T,F,F,T,T] t588 = true := rfl
private def t585 : ShortTree := SN (some h586) t587 t588
private theorem t585_ok : checkShortTree certSigmaS1Tbl st_1356 1 F [T,F,F,T,T] t585 = true := checkShortTree_node_of h586_ok t587_ok t588_ok
private def t582 : ShortTree := SN (some h583) t584 t585
private theorem t582_ok : checkShortTree certSigmaS1Tbl st_1356 1 F [F,F,T,T] t582 = true := checkShortTree_node_of h583_ok t584_ok t585_ok
private def t589 : ShortTree := (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 6)) PF))) PF) (PR 6 1))) PF) PF)
private theorem t589_ok : checkShortTree certSigmaS1Tbl st_1356 1 F [T,F,T,T] t589 = true := rfl
private def t580 : ShortTree := SN (some h581) t582 t589
private theorem t580_ok : checkShortTree certSigmaS1Tbl st_1356 1 F [F,T,T] t580 = true := checkShortTree_node_of h581_ok t582_ok t589_ok
private def t590 : ShortTree := PF
private theorem t590_ok : checkShortTree certSigmaS1Tbl st_1356 1 F [T,T,T] t590 = true := rfl
private def t578 : ShortTree := SN (some h579) t580 t590
private theorem t578_ok : checkShortTree certSigmaS1Tbl st_1356 1 F [T,T] t578 = true := checkShortTree_node_of h579_ok t580_ok t590_ok
private def t575 : ShortTree := SN (some h576) t577 t578
private theorem t575_ok : checkShortTree certSigmaS1Tbl st_1356 1 F [T] t575 = true := checkShortTree_node_of h576_ok t577_ok t578_ok
private def t573 : ShortTree := SN none t574 t575
private theorem t573_ok : checkShortTree certSigmaS1Tbl st_1356 1 F [] t573 = true := checkShortTree_node_of rfl t574_ok t575_ok
private theorem st_1356_ok : ∃ st mv, certSigmaS1Tbl.get 1356 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1356) (mv := MF 1 F (LD d567) t573) rfl (checkSigmaMove_freeze_of rfl d567_ok t573_ok)

private def sl28 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0))))
]
private theorem sl28_ok : checkSigmaMoveSlice certSigmaS1Tbl 1357 sl28 = true := rfl

private def sl29 : List SigmaMove := [
  (MF 0 F (LD (BP 0 [(DR 1),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 1),(DR 0),(DR 0)])) (SN none (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 1)) (PR 1 0) (PR 0 0)) PF))) (PR 0 0)) (PR 1 0)))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 1 0)))
]
private theorem sl29_ok : checkSigmaMoveSlice certSigmaS1Tbl 1358 sl29 = true := rfl

private def sl30 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 1 0)))
]
private theorem sl30_ok : checkSigmaMoveSlice certSigmaS1Tbl 1360 sl30 = true := rfl

private def st_1361 : SState := (SS [(SF [0] [] [F,T,F,F,T,F] [F,T,F,F,T]),(SF [0,0] [[F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,F,T,F] [F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,F,T,F] [F,T,F,F,T])] 1)
private def h593 : HereWit := (DF 2)
private theorem h593_ok : checkHereWit certSigmaS1Tbl st_1361 1 [F] h593 = true := rfl
private def t594 : ShortTree := (PR 2 2)
private theorem t594_ok : checkShortTree certSigmaS1Tbl st_1361 1 F [F,F] t594 = true := rfl
private def h596 : HereWit := (DF 4)
private theorem h596_ok : checkHereWit certSigmaS1Tbl st_1361 1 [T,F] h596 = true := rfl
private def t597 : ShortTree := (PR 4 0)
private theorem t597_ok : checkShortTree certSigmaS1Tbl st_1361 1 F [F,T,F] t597 = true := rfl
private def h599 : HereWit := (DF 4)
private theorem h599_ok : checkHereWit certSigmaS1Tbl st_1361 1 [T,T,F] h599 = true := rfl
private def t600 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) PF))) PF) (SN (some (HS (SW 1331 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF))) (PR 4 0))
private theorem t600_ok : checkShortTree certSigmaS1Tbl st_1361 1 F [F,T,T,F] t600 = true := rfl
private def t601 : ShortTree := PF
private theorem t601_ok : checkShortTree certSigmaS1Tbl st_1361 1 F [T,T,T,F] t601 = true := rfl
private def t598 : ShortTree := SN (some h599) t600 t601
private theorem t598_ok : checkShortTree certSigmaS1Tbl st_1361 1 F [T,T,F] t598 = true := checkShortTree_node_of h599_ok t600_ok t601_ok
private def t595 : ShortTree := SN (some h596) t597 t598
private theorem t595_ok : checkShortTree certSigmaS1Tbl st_1361 1 F [T,F] t595 = true := checkShortTree_node_of h596_ok t597_ok t598_ok
private def t592 : ShortTree := SN (some h593) t594 t595
private theorem t592_ok : checkShortTree certSigmaS1Tbl st_1361 1 F [F] t592 = true := checkShortTree_node_of h593_ok t594_ok t595_ok
private def t602 : ShortTree := (PR 4 0)
private theorem t602_ok : checkShortTree certSigmaS1Tbl st_1361 1 F [T] t602 = true := rfl
private def t591 : ShortTree := SN none t592 t602
private theorem t591_ok : checkShortTree certSigmaS1Tbl st_1361 1 F [] t591 = true := checkShortTree_node_of rfl t592_ok t602_ok
private theorem st_1361_ok : ∃ st mv, certSigmaS1Tbl.get 1361 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1361) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t591) rfl (checkSigmaMove_freeze_of rfl rfl t591_ok)

private def st_1362 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F] [F,F,T,F,F,T]),(SF [0,0] [[F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,F,T,F] [F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,F,T,F] [F,F,T,F,F,T])] 1)
private def t604 : ShortTree := (PL 4 0)
private theorem t604_ok : checkShortTree certSigmaS1Tbl st_1362 1 T [F] t604 = true := rfl
private def h606 : HereWit := (DF 4)
private theorem h606_ok : checkHereWit certSigmaS1Tbl st_1362 1 [T] h606 = true := rfl
private def t607 : ShortTree := (PL 4 0)
private theorem t607_ok : checkShortTree certSigmaS1Tbl st_1362 1 T [T,F] t607 = true := rfl
private def h609 : HereWit := (DF 4)
private theorem h609_ok : checkHereWit certSigmaS1Tbl st_1362 1 [T,T] h609 = true := rfl
private def h611 : HereWit := (DF 4)
private theorem h611_ok : checkHereWit certSigmaS1Tbl st_1362 1 [T,T,F] h611 = true := rfl
private def h613 : HereWit := (DF 2)
private theorem h613_ok : checkHereWit certSigmaS1Tbl st_1362 1 [T,T,F,F] h613 = true := rfl
private def t614 : ShortTree := PF
private theorem t614_ok : checkShortTree certSigmaS1Tbl st_1362 1 T [T,T,F,F,F] t614 = true := rfl
private def h616 : HereWit := (DF 4)
private theorem h616_ok : checkHereWit certSigmaS1Tbl st_1362 1 [T,T,F,F,T] h616 = true := rfl
private def t617 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (HS (SW 1363 0 2 0 0 [0,4,1,2,3,6,5]))))) PF) PF)))
private theorem t617_ok : checkShortTree certSigmaS1Tbl st_1362 1 T [T,T,F,F,T,F] t617 = true := rfl
private def t618 : ShortTree := (SN (some (HS (SW 1364 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF) PF)
private theorem t618_ok : checkShortTree certSigmaS1Tbl st_1362 1 T [T,T,F,F,T,T] t618 = true := rfl
private def t615 : ShortTree := SN (some h616) t617 t618
private theorem t615_ok : checkShortTree certSigmaS1Tbl st_1362 1 T [T,T,F,F,T] t615 = true := checkShortTree_node_of h616_ok t617_ok t618_ok
private def t612 : ShortTree := SN (some h613) t614 t615
private theorem t612_ok : checkShortTree certSigmaS1Tbl st_1362 1 T [T,T,F,F] t612 = true := checkShortTree_node_of h613_ok t614_ok t615_ok
private def t619 : ShortTree := PF
private theorem t619_ok : checkShortTree certSigmaS1Tbl st_1362 1 T [T,T,F,T] t619 = true := rfl
private def t610 : ShortTree := SN (some h611) t612 t619
private theorem t610_ok : checkShortTree certSigmaS1Tbl st_1362 1 T [T,T,F] t610 = true := checkShortTree_node_of h611_ok t612_ok t619_ok
private def t620 : ShortTree := PF
private theorem t620_ok : checkShortTree certSigmaS1Tbl st_1362 1 T [T,T,T] t620 = true := rfl
private def t608 : ShortTree := SN (some h609) t610 t620
private theorem t608_ok : checkShortTree certSigmaS1Tbl st_1362 1 T [T,T] t608 = true := checkShortTree_node_of h609_ok t610_ok t620_ok
private def t605 : ShortTree := SN (some h606) t607 t608
private theorem t605_ok : checkShortTree certSigmaS1Tbl st_1362 1 T [T] t605 = true := checkShortTree_node_of h606_ok t607_ok t608_ok
private def t603 : ShortTree := SN none t604 t605
private theorem t603_ok : checkShortTree certSigmaS1Tbl st_1362 1 T [] t603 = true := checkShortTree_node_of rfl t604_ok t605_ok
private theorem st_1362_ok : ∃ st mv, certSigmaS1Tbl.get 1362 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1362) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t603) rfl (checkSigmaMove_freeze_of rfl rfl t603_ok)

private def sl31 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl31_ok : checkSigmaMoveSlice certSigmaS1Tbl 1363 sl31 = true := rfl

private def st_1365 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,F,F,T])] 1)
private def t622 : ShortTree := (PL 4 0)
private theorem t622_ok : checkShortTree certSigmaS1Tbl st_1365 1 T [F] t622 = true := rfl
private def h624 : HereWit := (DF 4)
private theorem h624_ok : checkHereWit certSigmaS1Tbl st_1365 1 [T] h624 = true := rfl
private def t625 : ShortTree := (PL 4 0)
private theorem t625_ok : checkShortTree certSigmaS1Tbl st_1365 1 T [T,F] t625 = true := rfl
private def h627 : HereWit := (DF 4)
private theorem h627_ok : checkHereWit certSigmaS1Tbl st_1365 1 [T,T] h627 = true := rfl
private def h629 : HereWit := (HS (SW 1323 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h629_ok : checkHereWit certSigmaS1Tbl st_1365 1 [T,T,F] h629 = true := rfl
private def h631 : HereWit := (DF 2)
private theorem h631_ok : checkHereWit certSigmaS1Tbl st_1365 1 [T,T,F,F] h631 = true := rfl
private def t632 : ShortTree := PF
private theorem t632_ok : checkShortTree certSigmaS1Tbl st_1365 1 T [T,T,F,F,F] t632 = true := rfl
private def t633 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (HS (SW 1350 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (DF 4)))) PF) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF) PF))
private theorem t633_ok : checkShortTree certSigmaS1Tbl st_1365 1 T [T,T,F,F,T] t633 = true := rfl
private def t630 : ShortTree := SN (some h631) t632 t633
private theorem t630_ok : checkShortTree certSigmaS1Tbl st_1365 1 T [T,T,F,F] t630 = true := checkShortTree_node_of h631_ok t632_ok t633_ok
private def t634 : ShortTree := PF
private theorem t634_ok : checkShortTree certSigmaS1Tbl st_1365 1 T [T,T,F,T] t634 = true := rfl
private def t628 : ShortTree := SN (some h629) t630 t634
private theorem t628_ok : checkShortTree certSigmaS1Tbl st_1365 1 T [T,T,F] t628 = true := checkShortTree_node_of h629_ok t630_ok t634_ok
private def t635 : ShortTree := PF
private theorem t635_ok : checkShortTree certSigmaS1Tbl st_1365 1 T [T,T,T] t635 = true := rfl
private def t626 : ShortTree := SN (some h627) t628 t635
private theorem t626_ok : checkShortTree certSigmaS1Tbl st_1365 1 T [T,T] t626 = true := checkShortTree_node_of h627_ok t628_ok t635_ok
private def t623 : ShortTree := SN (some h624) t625 t626
private theorem t623_ok : checkShortTree certSigmaS1Tbl st_1365 1 T [T] t623 = true := checkShortTree_node_of h624_ok t625_ok t626_ok
private def t621 : ShortTree := SN none t622 t623
private theorem t621_ok : checkShortTree certSigmaS1Tbl st_1365 1 T [] t621 = true := checkShortTree_node_of rfl t622_ok t623_ok
private theorem st_1365_ok : ∃ st mv, certSigmaS1Tbl.get 1365 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1365) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t621) rfl (checkSigmaMove_freeze_of rfl rfl t621_ok)

private def st_1366 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F] [F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F] [F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,T,F,F,T,F,F,T,F] [F,F,T,T,F,F,T,F,F,T])] 1)
private def t637 : ShortTree := (PL 4 0)
private theorem t637_ok : checkShortTree certSigmaS1Tbl st_1366 1 T [F] t637 = true := rfl
private def h639 : HereWit := (DF 4)
private theorem h639_ok : checkHereWit certSigmaS1Tbl st_1366 1 [T] h639 = true := rfl
private def t640 : ShortTree := (PL 4 0)
private theorem t640_ok : checkShortTree certSigmaS1Tbl st_1366 1 T [T,F] t640 = true := rfl
private def h642 : HereWit := (HS (SW 1367 0 2 0 0 [0,4,1,2,3,6,5]))
private theorem h642_ok : checkHereWit certSigmaS1Tbl st_1366 1 [T,T] h642 = true := rfl
private def h644 : HereWit := (DF 4)
private theorem h644_ok : checkHereWit certSigmaS1Tbl st_1366 1 [T,T,F] h644 = true := rfl
private def h646 : HereWit := (DF 2)
private theorem h646_ok : checkHereWit certSigmaS1Tbl st_1366 1 [T,T,F,F] h646 = true := rfl
private def t647 : ShortTree := PF
private theorem t647_ok : checkShortTree certSigmaS1Tbl st_1366 1 T [T,T,F,F,F] t647 = true := rfl
private def t648 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (HS (SW 1368 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (DF 4)))) PF) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF) PF))
private theorem t648_ok : checkShortTree certSigmaS1Tbl st_1366 1 T [T,T,F,F,T] t648 = true := rfl
private def t645 : ShortTree := SN (some h646) t647 t648
private theorem t645_ok : checkShortTree certSigmaS1Tbl st_1366 1 T [T,T,F,F] t645 = true := checkShortTree_node_of h646_ok t647_ok t648_ok
private def t649 : ShortTree := PF
private theorem t649_ok : checkShortTree certSigmaS1Tbl st_1366 1 T [T,T,F,T] t649 = true := rfl
private def t643 : ShortTree := SN (some h644) t645 t649
private theorem t643_ok : checkShortTree certSigmaS1Tbl st_1366 1 T [T,T,F] t643 = true := checkShortTree_node_of h644_ok t645_ok t649_ok
private def t650 : ShortTree := PF
private theorem t650_ok : checkShortTree certSigmaS1Tbl st_1366 1 T [T,T,T] t650 = true := rfl
private def t641 : ShortTree := SN (some h642) t643 t650
private theorem t641_ok : checkShortTree certSigmaS1Tbl st_1366 1 T [T,T] t641 = true := checkShortTree_node_of h642_ok t643_ok t650_ok
private def t638 : ShortTree := SN (some h639) t640 t641
private theorem t638_ok : checkShortTree certSigmaS1Tbl st_1366 1 T [T] t638 = true := checkShortTree_node_of h639_ok t640_ok t641_ok
private def t636 : ShortTree := SN none t637 t638
private theorem t636_ok : checkShortTree certSigmaS1Tbl st_1366 1 T [] t636 = true := checkShortTree_node_of rfl t637_ok t638_ok
private theorem st_1366_ok : ∃ st mv, certSigmaS1Tbl.get 1366 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1366) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t636) rfl (checkSigmaMove_freeze_of rfl rfl t636_ok)

private def sl32 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 0 0) (PL 1 0))),
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl32_ok : checkSigmaMoveSlice certSigmaS1Tbl 1367 sl32 = true := rfl

private def st_1369 : SState := (SS [(SF [0] [] [F,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,F,F,T,T,F,F,T,F,F,T])] 1)
private def t651 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (DF 4)))) PF) PF))) (PL 4 0))) PF) PF)))
private theorem t651_ok : checkShortTree certSigmaS1Tbl st_1369 1 T [] t651 = true := rfl
private theorem st_1369_ok : ∃ st mv, certSigmaS1Tbl.get 1369 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1369) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t651) rfl (checkSigmaMove_freeze_of rfl rfl t651_ok)

private def st_1370 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,T,F,F,T,F,F,T,F] [F,F,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,F,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,F,T,T,F,F,T,F,F,T,F] [F,F,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,F,T,T,F,F,T,F,F,T,F] [F,F,T,F,F,T,T,F,F,T,F,F,T])] 1)
private def t652 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (HS (SW 1371 0 2 0 0 [0,4,1,2,3,6,5]))))) PF) PF))) (PL 4 0))) PF) PF)))
private theorem t652_ok : checkShortTree certSigmaS1Tbl st_1370 1 T [] t652 = true := rfl
private theorem st_1370_ok : ∃ st mv, certSigmaS1Tbl.get 1370 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1370) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t652) rfl (checkSigmaMove_freeze_of rfl rfl t652_ok)

private def sl33 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl33_ok : checkSigmaMoveSlice certSigmaS1Tbl 1371 sl33 = true := rfl

private def st_1372 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T,F,F,T])] 1)
private def t653 : ShortTree := (SN none (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 6 1) (SN (some (HS (SW 1373 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) (PR 2 2))) PF) PF)) PF))) (PR 2 2)) (PR 4 0)))
private theorem t653_ok : checkShortTree certSigmaS1Tbl st_1372 1 F [] t653 = true := rfl
private theorem st_1372_ok : ∃ st mv, certSigmaS1Tbl.get 1372 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1372) (mv := MF 1 F (LS (SW 1940 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t653) rfl (checkSigmaMove_freeze_of rfl rfl t653_ok)

private def sl34 : List SigmaMove := [
  (MF 0 F (LS (SW 1941 0 1 0 0 [0,1,2,3,4,5,6])) (SN none (PR 1 0) (SN (some (DF 0)) (SN (some (DF 1)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 3 1) (PR 2 1))) (PR 0 0)) (PR 0 0))))
]
private theorem sl34_ok : checkSigmaMoveSlice certSigmaS1Tbl 1373 sl34 = true := rfl

private def st_1374 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F] [F,T,T,F,F,T])] 1)
private def h656 : HereWit := (DF 2)
private theorem h656_ok : checkHereWit certSigmaS1Tbl st_1374 1 [F] h656 = true := rfl
private def t657 : ShortTree := (PL 2 1)
private theorem t657_ok : checkShortTree certSigmaS1Tbl st_1374 1 T [F,F] t657 = true := rfl
private def h659 : HereWit := (DF 6)
private theorem h659_ok : checkHereWit certSigmaS1Tbl st_1374 1 [F,T] h659 = true := rfl
private def t660 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (HS (SW 1343 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (HS (SW 1353 0 2 0 0 [4,0,2,1,3,5,6]))) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF))) PF) PF)))
private theorem t660_ok : checkShortTree certSigmaS1Tbl st_1374 1 T [F,T,F] t660 = true := rfl
private def t661 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (DF 4)))) (PL 4 0))) (PL 2 1)) (PL 2 1))) PF) PF)
private theorem t661_ok : checkShortTree certSigmaS1Tbl st_1374 1 T [F,T,T] t661 = true := rfl
private def t658 : ShortTree := SN (some h659) t660 t661
private theorem t658_ok : checkShortTree certSigmaS1Tbl st_1374 1 T [F,T] t658 = true := checkShortTree_node_of h659_ok t660_ok t661_ok
private def t655 : ShortTree := SN (some h656) t657 t658
private theorem t655_ok : checkShortTree certSigmaS1Tbl st_1374 1 T [F] t655 = true := checkShortTree_node_of h656_ok t657_ok t658_ok
private def t662 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SL (HS (SW 1373 0 2 0 0 [0,4,1,2,3,6,5])))) PF) PF)) PF) PF))) PF) PF))
private theorem t662_ok : checkShortTree certSigmaS1Tbl st_1374 1 T [T] t662 = true := rfl
private def t654 : ShortTree := SN none t655 t662
private theorem t654_ok : checkShortTree certSigmaS1Tbl st_1374 1 T [] t654 = true := checkShortTree_node_of rfl t655_ok t662_ok
private theorem st_1374_ok : ∃ st mv, certSigmaS1Tbl.get 1374 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1374) (mv := MF 1 T (LS (SW 1942 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t654) rfl (checkSigmaMove_freeze_of rfl rfl t654_ok)

private def st_1375 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T])] 1)
private def h665 : HereWit := (DF 2)
private theorem h665_ok : checkHereWit certSigmaS1Tbl st_1375 1 [F] h665 = true := rfl
private def t666 : ShortTree := (PL 2 1)
private theorem t666_ok : checkShortTree certSigmaS1Tbl st_1375 1 T [F,F] t666 = true := rfl
private def h668 : HereWit := (DF 4)
private theorem h668_ok : checkHereWit certSigmaS1Tbl st_1375 1 [F,T] h668 = true := rfl
private def t669 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (HS (SW 1376 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (HS (SW 1377 0 2 0 0 [4,0,2,1,3,5,6]))) (SL (DF 4)) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 6))) PF) PF))) PF) PF)))
private theorem t669_ok : checkShortTree certSigmaS1Tbl st_1375 1 T [F,T,F] t669 = true := rfl
private def t670 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (DF 4)))) (PL 4 0))) (PL 2 1)) (PL 2 1))) PF) PF)
private theorem t670_ok : checkShortTree certSigmaS1Tbl st_1375 1 T [F,T,T] t670 = true := rfl
private def t667 : ShortTree := SN (some h668) t669 t670
private theorem t667_ok : checkShortTree certSigmaS1Tbl st_1375 1 T [F,T] t667 = true := checkShortTree_node_of h668_ok t669_ok t670_ok
private def t664 : ShortTree := SN (some h665) t666 t667
private theorem t664_ok : checkShortTree certSigmaS1Tbl st_1375 1 T [F] t664 = true := checkShortTree_node_of h665_ok t666_ok t667_ok
private def t671 : ShortTree := (PL 4 0)
private theorem t671_ok : checkShortTree certSigmaS1Tbl st_1375 1 T [T] t671 = true := rfl
private def t663 : ShortTree := SN none t664 t671
private theorem t663_ok : checkShortTree certSigmaS1Tbl st_1375 1 T [] t663 = true := checkShortTree_node_of rfl t664_ok t671_ok
private theorem st_1375_ok : ∃ st mv, certSigmaS1Tbl.get 1375 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1375) (mv := MF 1 T (LS (SW 1943 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t663) rfl (checkSigmaMove_freeze_of rfl rfl t663_ok)

private def st_1376 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [0] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F]] [F] []),(SF [0,0] [[F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [1] [] [F,F,T,T,F,F,T,F] [F,F,T,T,F,F,T])] 0)
private def h674 : HereWit := (DF 0)
private theorem h674_ok : checkHereWit certSigmaS1Tbl st_1376 0 [F] h674 = true := rfl
private def t675 : ShortTree := (PL 0 0)
private theorem t675_ok : checkShortTree certSigmaS1Tbl st_1376 0 T [F,F] t675 = true := rfl
private def h677 : HereWit := (DF 0)
private theorem h677_ok : checkHereWit certSigmaS1Tbl st_1376 0 [F,T] h677 = true := rfl
private def t678 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 3))) PF) PF))) PF) PF)))
private theorem t678_ok : checkShortTree certSigmaS1Tbl st_1376 0 T [F,T,F] t678 = true := rfl
private def t679 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 1)))) (PL 1 0))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t679_ok : checkShortTree certSigmaS1Tbl st_1376 0 T [F,T,T] t679 = true := rfl
private def t676 : ShortTree := SN (some h677) t678 t679
private theorem t676_ok : checkShortTree certSigmaS1Tbl st_1376 0 T [F,T] t676 = true := checkShortTree_node_of h677_ok t678_ok t679_ok
private def t673 : ShortTree := SN (some h674) t675 t676
private theorem t673_ok : checkShortTree certSigmaS1Tbl st_1376 0 T [F] t673 = true := checkShortTree_node_of h674_ok t675_ok t676_ok
private def t680 : ShortTree := (PL 0 0)
private theorem t680_ok : checkShortTree certSigmaS1Tbl st_1376 0 T [T] t680 = true := rfl
private def t672 : ShortTree := SN none t673 t680
private theorem t672_ok : checkShortTree certSigmaS1Tbl st_1376 0 T [] t672 = true := checkShortTree_node_of rfl t673_ok t680_ok
private theorem st_1376_ok : ∃ st mv, certSigmaS1Tbl.get 1376 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1376) (mv := MF 0 T (LS (SW 1944 0 1 0 0 [0,1,2,3,4,5,6])) t672) rfl (checkSigmaMove_freeze_of rfl rfl t672_ok)

private def sl35 : List SigmaMove := [
  (MF 0 T (LS (SW 1945 0 1 0 0 [0,1,2,3,4,5,6])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (DF 0)))) (PL 1 0))) (PL 0 0)) (PL 0 0))) PF) PF))) (PL 0 0)))
]
private theorem sl35_ok : checkSigmaMoveSlice certSigmaS1Tbl 1377 sl35 = true := rfl

private def st_1378 : SState := (SS [(SF [0] [] [F,T,F,F,T,T,F,F,T,F] [F,T,F,F,T,T,F,F,T]),(SF [0,0] [[F,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,F,T,T,F,F,T,F] [F,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,F,T,T,F,F,T,F] [F,T,F,F,T,T,F,F,T])] 1)
private def t681 : ShortTree := (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 4)) PF))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0))
private theorem t681_ok : checkShortTree certSigmaS1Tbl st_1378 1 T [] t681 = true := rfl
private theorem st_1378_ok : ∃ st mv, certSigmaS1Tbl.get 1378 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1378) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t681) rfl (checkSigmaMove_freeze_of rfl rfl t681_ok)

private def st_1379 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,T,F,F,T,F] [F,F,T,F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,F,T,T,F,F,T,F] [F,F,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,F,T,T,F,F,T,F] [F,F,T,F,F,T,T,F,F,T])] 1)
private def t682 : ShortTree := (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 4)) PF))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0))
private theorem t682_ok : checkShortTree certSigmaS1Tbl st_1379 1 T [] t682 = true := rfl
private theorem st_1379_ok : ∃ st mv, certSigmaS1Tbl.get 1379 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1379) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t682) rfl (checkSigmaMove_freeze_of rfl rfl t682_ok)

private def st_1380 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,F,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,F,F,T,T,F,F,T])] 1)
private def t683 : ShortTree := (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (HS (SW 1354 0 2 0 0 [4,0,2,1,3,5,6]))) PF))) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0))
private theorem t683_ok : checkShortTree certSigmaS1Tbl st_1380 1 T [] t683 = true := rfl
private theorem st_1380_ok : ∃ st mv, certSigmaS1Tbl.get 1380 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1380) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(BP 1 [(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t683) rfl (checkSigmaMove_freeze_of rfl rfl t683_ok)

private def st_1381 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T,F,F,T,F] [F,T,T,F,F,T,T,F,F,T])] 1)
private def t685 : ShortTree := (PR 4 0)
private theorem t685_ok : checkShortTree certSigmaS1Tbl st_1381 1 F [F] t685 = true := rfl
private def h687 : HereWit := (DF 4)
private theorem h687_ok : checkHereWit certSigmaS1Tbl st_1381 1 [T] h687 = true := rfl
private def h689 : HereWit := (HS (SW 1357 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h689_ok : checkHereWit certSigmaS1Tbl st_1381 1 [F,T] h689 = true := rfl
private def h691 : HereWit := (DF 2)
private theorem h691_ok : checkHereWit certSigmaS1Tbl st_1381 1 [F,F,T] h691 = true := rfl
private def t692 : ShortTree := PF
private theorem t692_ok : checkShortTree certSigmaS1Tbl st_1381 1 F [F,F,F,T] t692 = true := rfl
private def h694 : HereWit := (DF 4)
private theorem h694_ok : checkHereWit certSigmaS1Tbl st_1381 1 [T,F,F,T] h694 = true := rfl
private def t695 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SL (DF 4)))) PF) PF))) PF)
private theorem t695_ok : checkShortTree certSigmaS1Tbl st_1381 1 F [F,T,F,F,T] t695 = true := rfl
private def t696 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (HS (SW 1382 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) (PR 2 2))) PF) PF)) PF)
private theorem t696_ok : checkShortTree certSigmaS1Tbl st_1381 1 F [T,T,F,F,T] t696 = true := rfl
private def t693 : ShortTree := SN (some h694) t695 t696
private theorem t693_ok : checkShortTree certSigmaS1Tbl st_1381 1 F [T,F,F,T] t693 = true := checkShortTree_node_of h694_ok t695_ok t696_ok
private def t690 : ShortTree := SN (some h691) t692 t693
private theorem t690_ok : checkShortTree certSigmaS1Tbl st_1381 1 F [F,F,T] t690 = true := checkShortTree_node_of h691_ok t692_ok t693_ok
private def t697 : ShortTree := (PR 2 2)
private theorem t697_ok : checkShortTree certSigmaS1Tbl st_1381 1 F [T,F,T] t697 = true := rfl
private def t688 : ShortTree := SN (some h689) t690 t697
private theorem t688_ok : checkShortTree certSigmaS1Tbl st_1381 1 F [F,T] t688 = true := checkShortTree_node_of h689_ok t690_ok t697_ok
private def t698 : ShortTree := (PR 4 0)
private theorem t698_ok : checkShortTree certSigmaS1Tbl st_1381 1 F [T,T] t698 = true := rfl
private def t686 : ShortTree := SN (some h687) t688 t698
private theorem t686_ok : checkShortTree certSigmaS1Tbl st_1381 1 F [T] t686 = true := checkShortTree_node_of h687_ok t688_ok t698_ok
private def t684 : ShortTree := SN none t685 t686
private theorem t684_ok : checkShortTree certSigmaS1Tbl st_1381 1 F [] t684 = true := checkShortTree_node_of rfl t685_ok t686_ok
private theorem st_1381_ok : ∃ st mv, certSigmaS1Tbl.get 1381 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1381) (mv := MF 1 F (LD (BP 0 [(DR 0),(DR 0),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t684) rfl (checkSigmaMove_freeze_of rfl rfl t684_ok)

private def sl36 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl36_ok : checkSigmaMoveSlice certSigmaS1Tbl 1382 sl36 = true := rfl

private def st_1383 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T,T,F,F,T])] 1)
private def h701 : HereWit := (DF 2)
private theorem h701_ok : checkHereWit certSigmaS1Tbl st_1383 1 [F] h701 = true := rfl
private def t702 : ShortTree := (PR 2 2)
private theorem t702_ok : checkShortTree certSigmaS1Tbl st_1383 1 F [F,F] t702 = true := rfl
private def h704 : HereWit := (DF 4)
private theorem h704_ok : checkHereWit certSigmaS1Tbl st_1383 1 [T,F] h704 = true := rfl
private def t705 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) (PR 2 2) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF))) (PR 2 2)) PF))) PF)
private theorem t705_ok : checkShortTree certSigmaS1Tbl st_1383 1 F [F,T,F] t705 = true := rfl
private def t706 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (HS (SW 1342 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (DF 4)))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t706_ok : checkShortTree certSigmaS1Tbl st_1383 1 F [T,T,F] t706 = true := rfl
private def t703 : ShortTree := SN (some h704) t705 t706
private theorem t703_ok : checkShortTree certSigmaS1Tbl st_1383 1 F [T,F] t703 = true := checkShortTree_node_of h704_ok t705_ok t706_ok
private def t700 : ShortTree := SN (some h701) t702 t703
private theorem t700_ok : checkShortTree certSigmaS1Tbl st_1383 1 F [F] t700 = true := checkShortTree_node_of h701_ok t702_ok t703_ok
private def t707 : ShortTree := (PR 4 0)
private theorem t707_ok : checkShortTree certSigmaS1Tbl st_1383 1 F [T] t707 = true := rfl
private def t699 : ShortTree := SN none t700 t707
private theorem t699_ok : checkShortTree certSigmaS1Tbl st_1383 1 F [] t699 = true := checkShortTree_node_of rfl t700_ok t707_ok
private theorem st_1383_ok : ∃ st mv, certSigmaS1Tbl.get 1383 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1383) (mv := MF 1 F (LD (BP 0 [(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t699) rfl (checkSigmaMove_freeze_of rfl rfl t699_ok)

private def st_1384 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T])] 1)
private def t709 : ShortTree := (PR 4 0)
private theorem t709_ok : checkShortTree certSigmaS1Tbl st_1384 1 F [F] t709 = true := rfl
private def h711 : HereWit := (DF 4)
private theorem h711_ok : checkHereWit certSigmaS1Tbl st_1384 1 [T] h711 = true := rfl
private def t712 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 4)) PF)) PF))) (PR 4 0)) PF))) (PR 2 2))
private theorem t712_ok : checkShortTree certSigmaS1Tbl st_1384 1 F [F,T] t712 = true := rfl
private def t713 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (PR 4 0) (SN (some (DF 4)) (SN (some (HS (SW 1385 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (HS (SW 1386 0 2 0 0 [0,4,1,2,3,6,5]))) PF))) PF) (PR 4 0))) PF) PF)) PF)
private theorem t713_ok : checkShortTree certSigmaS1Tbl st_1384 1 F [T,T] t713 = true := rfl
private def t710 : ShortTree := SN (some h711) t712 t713
private theorem t710_ok : checkShortTree certSigmaS1Tbl st_1384 1 F [T] t710 = true := checkShortTree_node_of h711_ok t712_ok t713_ok
private def t708 : ShortTree := SN none t709 t710
private theorem t708_ok : checkShortTree certSigmaS1Tbl st_1384 1 F [] t708 = true := checkShortTree_node_of rfl t709_ok t710_ok
private theorem st_1384_ok : ∃ st mv, certSigmaS1Tbl.get 1384 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1384) (mv := MF 1 F (LS (SW 1946 0 1 2 0 [0,1,2,3,4,5,6,7,8])) t708) rfl (checkSigmaMove_freeze_of rfl rfl t708_ok)

private def st_1385 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F]] [F] []),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F] [F,F,T,F,T,T]),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T])] 0)
private def h716 : HereWit := (DF 0)
private theorem h716_ok : checkHereWit certSigmaS1Tbl st_1385 0 [F] h716 = true := rfl
private def t717 : ShortTree := (PL 0 0)
private theorem t717_ok : checkShortTree certSigmaS1Tbl st_1385 0 T [F,F] t717 = true := rfl
private def h719 : HereWit := (DF 0)
private theorem h719_ok : checkHereWit certSigmaS1Tbl st_1385 0 [F,T] h719 = true := rfl
private def t720 : ShortTree := (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SL (DF 1))) PF) PF))) PF) PF)))
private theorem t720_ok : checkShortTree certSigmaS1Tbl st_1385 0 T [F,T,F] t720 = true := rfl
private def t721 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 1)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) PF (SL (HS (SW 1948 1 0 0 0 [1,2,0]))))) (PL 1 0))) (PL 0 0)) (PL 0 0))) PF) PF)
private theorem t721_ok : checkShortTree certSigmaS1Tbl st_1385 0 T [F,T,T] t721 = true := rfl
private def t718 : ShortTree := SN (some h719) t720 t721
private theorem t718_ok : checkShortTree certSigmaS1Tbl st_1385 0 T [F,T] t718 = true := checkShortTree_node_of h719_ok t720_ok t721_ok
private def t715 : ShortTree := SN (some h716) t717 t718
private theorem t715_ok : checkShortTree certSigmaS1Tbl st_1385 0 T [F] t715 = true := checkShortTree_node_of h716_ok t717_ok t718_ok
private def t722 : ShortTree := (PL 0 0)
private theorem t722_ok : checkShortTree certSigmaS1Tbl st_1385 0 T [T] t722 = true := rfl
private def t714 : ShortTree := SN none t715 t722
private theorem t714_ok : checkShortTree certSigmaS1Tbl st_1385 0 T [] t714 = true := checkShortTree_node_of rfl t715_ok t722_ok
private theorem st_1385_ok : ∃ st mv, certSigmaS1Tbl.get 1385 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1385) (mv := MF 0 T (LS (SW 1947 0 1 0 0 [0,1,2,3,4,5,6])) t714) rfl (checkSigmaMove_freeze_of rfl rfl t714_ok)

private def st_1386 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [0] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F,F,T,F]] [F] []),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T,T,F,F,T]),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,F,T,T])] 0)
private def t724 : ShortTree := (PR 0 0)
private theorem t724_ok : checkShortTree certSigmaS1Tbl st_1386 0 F [F] t724 = true := rfl
private def h726 : HereWit := (DF 0)
private theorem h726_ok : checkHereWit certSigmaS1Tbl st_1386 0 [T] h726 = true := rfl
private def t727 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (DF 0)) PF (SN (some (DF 0)) (SL (DF 0)) PF)) PF))) (PR 0 0)) PF))) (PR 0 0))
private theorem t727_ok : checkShortTree certSigmaS1Tbl st_1386 0 F [F,T] t727 = true := rfl
private def t728 : ShortTree := (SN (some (DF 0)) (SN (some (DF 0)) (PR 0 0) (SN (some (DF 0)) (SN (some (HS (SW 1948 1 0 0 0 [0,1,2]))) (SN (some (DF 0)) PF (SN (some (DF 0)) (PR 1 0) (PR 0 0))) PF) PF)) PF)
private theorem t728_ok : checkShortTree certSigmaS1Tbl st_1386 0 F [T,T] t728 = true := rfl
private def t725 : ShortTree := SN (some h726) t727 t728
private theorem t725_ok : checkShortTree certSigmaS1Tbl st_1386 0 F [T] t725 = true := checkShortTree_node_of h726_ok t727_ok t728_ok
private def t723 : ShortTree := SN none t724 t725
private theorem t723_ok : checkShortTree certSigmaS1Tbl st_1386 0 F [] t723 = true := checkShortTree_node_of rfl t724_ok t725_ok
private theorem st_1386_ok : ∃ st mv, certSigmaS1Tbl.get 1386 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1386) (mv := MF 0 F (LS (SW 1949 0 1 0 0 [0,1,2,3,4,5,6])) t723) rfl (checkSigmaMove_freeze_of rfl rfl t723_ok)

private def st_1387 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F,F,T,F] [F,T,F,T,T,F,F,T])] 1)
private def t729 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (HS (SW 1317 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF) PF))) PF) PF)))
private theorem t729_ok : checkShortTree certSigmaS1Tbl st_1387 1 T [] t729 = true := rfl
private theorem st_1387_ok : ∃ st mv, certSigmaS1Tbl.get 1387 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1387) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t729) rfl (checkSigmaMove_freeze_of rfl rfl t729_ok)

private def st_1388 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,F] [F,F,T,F,T,T,F,F,T])] 1)
private def t730 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (HS (SW 1382 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF) PF))) PF) PF)))
private theorem t730_ok : checkShortTree certSigmaS1Tbl st_1388 1 T [] t730 = true := rfl
private theorem st_1388_ok : ∃ st mv, certSigmaS1Tbl.get 1388 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1388) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t730) rfl (checkSigmaMove_freeze_of rfl rfl t730_ok)

private def st_1389 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T,T,F,F,T,F] [F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,F,T,F,T,T,F,F,T,F] [F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,F,T,F,T,T,F,F,T,F] [F,T,F,F,T,F,T,T,F,F,T])] 1)
private def t731 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (HS (SW 1332 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF) PF))) PF) PF)))
private theorem t731_ok : checkShortTree certSigmaS1Tbl st_1389 1 T [] t731 = true := rfl
private theorem st_1389_ok : ∃ st mv, certSigmaS1Tbl.get 1389 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1389) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t731) rfl (checkSigmaMove_freeze_of rfl rfl t731_ok)

private def st_1390 : SState := (SS [(SF [0] [] [F,F,T,F,F,T,F,T,T,F,F,T,F] [F,F,T,F,F,T,F,T,T,F,F,T]),(SF [0,0] [[F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,F,T,F,T,T,F,F,T,F] [F,F,T,F,F,T,F,T,T,F,F,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,F,T,F,T,T,F,F,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,F,T,F,T,T,F,F,T,F] [F,F,T,F,F,T,F,T,T,F,F,T])] 1)
private def t732 : ShortTree := (SN none (PL 4 0) (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (HS (SW 1391 0 2 0 0 [0,4,1,2,3,6,5]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF) PF))) PF) PF)))
private theorem t732_ok : checkShortTree certSigmaS1Tbl st_1390 1 T [] t732 = true := rfl
private theorem st_1390_ok : ∃ st mv, certSigmaS1Tbl.get 1390 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1390) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1)]),(DL 0)])) t732) rfl (checkSigmaMove_freeze_of rfl rfl t732_ok)

private def sl37 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 1),(DL 0)])) (SN none (PL 0 0) (PL 1 0)))
]
private theorem sl37_ok : checkSigmaMoveSlice certSigmaS1Tbl 1391 sl37 = true := rfl

private def st_1392 : SState := (SS [(SF [0] [] [F,T,T,F] [F,T,T]),(SF [0,0] [[F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F] [F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F] [F,T,T])] 1)
private def h735 : HereWit := (DF 2)
private theorem h735_ok : checkHereWit certSigmaS1Tbl st_1392 1 [F] h735 = true := rfl
private def t736 : ShortTree := (PL 2 1)
private theorem t736_ok : checkShortTree certSigmaS1Tbl st_1392 1 T [F,F] t736 = true := rfl
private def h738 : HereWit := (HS (SW 1358 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h738_ok : checkHereWit certSigmaS1Tbl st_1392 1 [F,T] h738 = true := rfl
private def h740 : HereWit := (HS (SW 1305 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h740_ok : checkHereWit certSigmaS1Tbl st_1392 1 [F,T,F] h740 = true := rfl
private def h742 : HereWit := (DF 2)
private theorem h742_ok : checkHereWit certSigmaS1Tbl st_1392 1 [F,T,F,F] h742 = true := rfl
private def t743 : ShortTree := PF
private theorem t743_ok : checkShortTree certSigmaS1Tbl st_1392 1 T [F,T,F,F,F] t743 = true := rfl
private def t744 : ShortTree := (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 6)) (SL (DF 2)) (SL (DF 4)))) PF) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 6))) PF) PF)) PF) PF))
private theorem t744_ok : checkShortTree certSigmaS1Tbl st_1392 1 T [F,T,F,F,T] t744 = true := rfl
private def t741 : ShortTree := SN (some h742) t743 t744
private theorem t741_ok : checkShortTree certSigmaS1Tbl st_1392 1 T [F,T,F,F] t741 = true := checkShortTree_node_of h742_ok t743_ok t744_ok
private def t745 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF))) PF) PF))
private theorem t745_ok : checkShortTree certSigmaS1Tbl st_1392 1 T [F,T,F,T] t745 = true := rfl
private def t739 : ShortTree := SN (some h740) t741 t745
private theorem t739_ok : checkShortTree certSigmaS1Tbl st_1392 1 T [F,T,F] t739 = true := checkShortTree_node_of h740_ok t741_ok t745_ok
private def t746 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 6)) (SN (some (DF 2)) PF (SN (some (HS (SW 1367 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (DF 4)))) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) PF))) (PL 2 1)) (PL 2 1))) PF) PF)
private theorem t746_ok : checkShortTree certSigmaS1Tbl st_1392 1 T [F,T,T] t746 = true := rfl
private def t737 : ShortTree := SN (some h738) t739 t746
private theorem t737_ok : checkShortTree certSigmaS1Tbl st_1392 1 T [F,T] t737 = true := checkShortTree_node_of h738_ok t739_ok t746_ok
private def t734 : ShortTree := SN (some h735) t736 t737
private theorem t734_ok : checkShortTree certSigmaS1Tbl st_1392 1 T [F] t734 = true := checkShortTree_node_of h735_ok t736_ok t737_ok
private def t747 : ShortTree := (PL 4 0)
private theorem t747_ok : checkShortTree certSigmaS1Tbl st_1392 1 T [T] t747 = true := rfl
private def t733 : ShortTree := SN none t734 t747
private theorem t733_ok : checkShortTree certSigmaS1Tbl st_1392 1 T [] t733 = true := checkShortTree_node_of rfl t734_ok t747_ok
private theorem st_1392_ok : ∃ st mv, certSigmaS1Tbl.get 1392 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1392) (mv := MF 1 T (LD (BP 0 [(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4)]),(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t733) rfl (checkSigmaMove_freeze_of rfl rfl t733_ok)

private def st_1393 : SState := (SS [(SF [0] [] [F,F,T,T,F] [F,F,T,T]),(SF [0,0] [[F,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F] [F,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,T,F] [F,F,T,T])] 1)
private def h750 : HereWit := (DF 2)
private theorem h750_ok : checkHereWit certSigmaS1Tbl st_1393 1 [F] h750 = true := rfl
private def t751 : ShortTree := (PL 2 1)
private theorem t751_ok : checkShortTree certSigmaS1Tbl st_1393 1 T [F,F] t751 = true := rfl
private def h753 : HereWit := (HS (SW 1359 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h753_ok : checkHereWit certSigmaS1Tbl st_1393 1 [F,T] h753 = true := rfl
private def h755 : HereWit := (DF 4)
private theorem h755_ok : checkHereWit certSigmaS1Tbl st_1393 1 [F,T,F] h755 = true := rfl
private def h757 : HereWit := (DF 2)
private theorem h757_ok : checkHereWit certSigmaS1Tbl st_1393 1 [F,T,F,F] h757 = true := rfl
private def t758 : ShortTree := PF
private theorem t758_ok : checkShortTree certSigmaS1Tbl st_1393 1 T [F,T,F,F,F] t758 = true := rfl
private def t759 : ShortTree := (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 6)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (SL (DF 4)))) PF) PF))) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF) PF))
private theorem t759_ok : checkShortTree certSigmaS1Tbl st_1393 1 T [F,T,F,F,T] t759 = true := rfl
private def t756 : ShortTree := SN (some h757) t758 t759
private theorem t756_ok : checkShortTree certSigmaS1Tbl st_1393 1 T [F,T,F,F] t756 = true := checkShortTree_node_of h757_ok t758_ok t759_ok
private def t760 : ShortTree := (PL 4 0)
private theorem t760_ok : checkShortTree certSigmaS1Tbl st_1393 1 T [F,T,F,T] t760 = true := rfl
private def t754 : ShortTree := SN (some h755) t756 t760
private theorem t754_ok : checkShortTree certSigmaS1Tbl st_1393 1 T [F,T,F] t754 = true := checkShortTree_node_of h755_ok t756_ok t760_ok
private def t761 : ShortTree := (PL 4 0)
private theorem t761_ok : checkShortTree certSigmaS1Tbl st_1393 1 T [F,T,T] t761 = true := rfl
private def t752 : ShortTree := SN (some h753) t754 t761
private theorem t752_ok : checkShortTree certSigmaS1Tbl st_1393 1 T [F,T] t752 = true := checkShortTree_node_of h753_ok t754_ok t761_ok
private def t749 : ShortTree := SN (some h750) t751 t752
private theorem t749_ok : checkShortTree certSigmaS1Tbl st_1393 1 T [F] t749 = true := checkShortTree_node_of h750_ok t751_ok t752_ok
private def t762 : ShortTree := (PL 4 0)
private theorem t762_ok : checkShortTree certSigmaS1Tbl st_1393 1 T [T] t762 = true := rfl
private def t748 : ShortTree := SN none t749 t762
private theorem t748_ok : checkShortTree certSigmaS1Tbl st_1393 1 T [] t748 = true := checkShortTree_node_of rfl t749_ok t762_ok
private theorem st_1393_ok : ∃ st mv, certSigmaS1Tbl.get 1393 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1393) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t748) rfl (checkSigmaMove_freeze_of rfl rfl t748_ok)

private def st_1394 : SState := (SS [(SF [0] [] [F,T,F,F,T,T,F] [F,T,F,F,T,T]),(SF [0,0] [[F,T,F,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,F,T,T,F] [F,T,F,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,F,T,T,F] [F,T,F,F,T,T])] 1)
private def t763 : ShortTree := (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0))
private theorem t763_ok : checkShortTree certSigmaS1Tbl st_1394 1 T [] t763 = true := rfl
private theorem st_1394_ok : ∃ st mv, certSigmaS1Tbl.get 1394 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1394) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t763) rfl (checkSigmaMove_freeze_of rfl rfl t763_ok)

private def sl38 : List SigmaMove := [
  (MF 1 T (LS (SW 1950 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0)))
]
private theorem sl38_ok : checkSigmaMoveSlice certSigmaS1Tbl 1395 sl38 = true := rfl

private def st_1396 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,F,T,T,F] [F,T,T,F,F,T,F,F,T,T]),(SF [0,0] [[F,T,T,F,F,T,F,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,F,T,T,F] [F,T,T,F,F,T,F,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,F,T,T,F] [F,T,T,F,F,T,F,F,T,T])] 1)
private def t764 : ShortTree := (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0))
private theorem t764_ok : checkShortTree certSigmaS1Tbl st_1396 1 T [] t764 = true := rfl
private theorem st_1396_ok : ∃ st mv, certSigmaS1Tbl.get 1396 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1396) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t764) rfl (checkSigmaMove_freeze_of rfl rfl t764_ok)

private def st_1397 : SState := (SS [(SF [0] [] [F,F,T,T,F,F,T,F,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,T]),(SF [0,0] [[F,F,T,T,F,F,T,F,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,T,F,F,T,F,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,T,F,F,T,F,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,T,F,F,T,F,F,T,T,F] [F,F,T,T,F,F,T,F,F,T,T])] 1)
private def t765 : ShortTree := (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (PL 4 0))) PF) PF))) (PL 4 0))) (PL 4 0)) (PL 4 0))) (PL 4 0))
private theorem t765_ok : checkShortTree certSigmaS1Tbl st_1397 1 T [] t765 = true := rfl
private theorem st_1397_ok : ∃ st mv, certSigmaS1Tbl.get 1397 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1397) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t765) rfl (checkSigmaMove_freeze_of rfl rfl t765_ok)

private def st_1398 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,T,F] [F,T,T,F,F,T,T]),(SF [0,0] [[F,T,T,F,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,T,F] [F,T,T,F,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,T,F] [F,T,T,F,F,T,T])] 1)
private def h768 : HereWit := (DF 2)
private theorem h768_ok : checkHereWit certSigmaS1Tbl st_1398 1 [F] h768 = true := rfl
private def t769 : ShortTree := (PL 2 1)
private theorem t769_ok : checkShortTree certSigmaS1Tbl st_1398 1 T [F,F] t769 = true := rfl
private def h771 : HereWit := (DF 4)
private theorem h771_ok : checkHereWit certSigmaS1Tbl st_1398 1 [F,T] h771 = true := rfl
private def h773 : HereWit := (DF 4)
private theorem h773_ok : checkHereWit certSigmaS1Tbl st_1398 1 [F,T,F] h773 = true := rfl
private def h775 : HereWit := (DF 2)
private theorem h775_ok : checkHereWit certSigmaS1Tbl st_1398 1 [F,T,F,F] h775 = true := rfl
private def t776 : ShortTree := PF
private theorem t776_ok : checkShortTree certSigmaS1Tbl st_1398 1 T [F,T,F,F,F] t776 = true := rfl
private def h778 : HereWit := (HS (SW 1364 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h778_ok : checkHereWit certSigmaS1Tbl st_1398 1 [F,T,F,F,T] h778 = true := rfl
private def t779 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (HS (SW 1391 0 2 0 0 [4,0,2,1,3,5,6]))) (SL (DF 2)) (SL (DF 4)))) PF) PF)))
private theorem t779_ok : checkShortTree certSigmaS1Tbl st_1398 1 T [F,T,F,F,T,F] t779 = true := rfl
private def t780 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF) PF)
private theorem t780_ok : checkShortTree certSigmaS1Tbl st_1398 1 T [F,T,F,F,T,T] t780 = true := rfl
private def t777 : ShortTree := SN (some h778) t779 t780
private theorem t777_ok : checkShortTree certSigmaS1Tbl st_1398 1 T [F,T,F,F,T] t777 = true := checkShortTree_node_of h778_ok t779_ok t780_ok
private def t774 : ShortTree := SN (some h775) t776 t777
private theorem t774_ok : checkShortTree certSigmaS1Tbl st_1398 1 T [F,T,F,F] t774 = true := checkShortTree_node_of h775_ok t776_ok t777_ok
private def t781 : ShortTree := (PL 4 0)
private theorem t781_ok : checkShortTree certSigmaS1Tbl st_1398 1 T [F,T,F,T] t781 = true := rfl
private def t772 : ShortTree := SN (some h773) t774 t781
private theorem t772_ok : checkShortTree certSigmaS1Tbl st_1398 1 T [F,T,F] t772 = true := checkShortTree_node_of h773_ok t774_ok t781_ok
private def t782 : ShortTree := (PL 4 0)
private theorem t782_ok : checkShortTree certSigmaS1Tbl st_1398 1 T [F,T,T] t782 = true := rfl
private def t770 : ShortTree := SN (some h771) t772 t782
private theorem t770_ok : checkShortTree certSigmaS1Tbl st_1398 1 T [F,T] t770 = true := checkShortTree_node_of h771_ok t772_ok t782_ok
private def t767 : ShortTree := SN (some h768) t769 t770
private theorem t767_ok : checkShortTree certSigmaS1Tbl st_1398 1 T [F] t767 = true := checkShortTree_node_of h768_ok t769_ok t770_ok
private def t783 : ShortTree := (PL 4 0)
private theorem t783_ok : checkShortTree certSigmaS1Tbl st_1398 1 T [T] t783 = true := rfl
private def t766 : ShortTree := SN none t767 t783
private theorem t766_ok : checkShortTree certSigmaS1Tbl st_1398 1 T [] t766 = true := checkShortTree_node_of rfl t767_ok t783_ok
private theorem st_1398_ok : ∃ st mv, certSigmaS1Tbl.get 1398 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1398) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t766) rfl (checkSigmaMove_freeze_of rfl rfl t766_ok)

private def st_1399 : SState := (SS [(SF [0] [] [F,T,F,T,T,F,F,T,T,F] [F,T,F,T,T,F,F,T,T]),(SF [0,0] [[F,T,F,T,T,F,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F,F,T,T,F] [F,T,F,T,T,F,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F,F,T,T,F] [F,T,F,T,T,F,F,T,T])] 1)
private def h786 : HereWit := (DF 2)
private theorem h786_ok : checkHereWit certSigmaS1Tbl st_1399 1 [F] h786 = true := rfl
private def t787 : ShortTree := (PL 2 1)
private theorem t787_ok : checkShortTree certSigmaS1Tbl st_1399 1 T [F,F] t787 = true := rfl
private def h789 : HereWit := (DF 4)
private theorem h789_ok : checkHereWit certSigmaS1Tbl st_1399 1 [F,T] h789 = true := rfl
private def h791 : HereWit := (HS (SW 1306 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h791_ok : checkHereWit certSigmaS1Tbl st_1399 1 [F,T,F] h791 = true := rfl
private def h793 : HereWit := (DF 2)
private theorem h793_ok : checkHereWit certSigmaS1Tbl st_1399 1 [F,T,F,F] h793 = true := rfl
private def t794 : ShortTree := PF
private theorem t794_ok : checkShortTree certSigmaS1Tbl st_1399 1 T [F,T,F,F,F] t794 = true := rfl
private def h796 : HereWit := (DF 4)
private theorem h796_ok : checkHereWit certSigmaS1Tbl st_1399 1 [F,T,F,F,T] h796 = true := rfl
private def t797 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (HS (SW 1347 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (SL (DF 4)))) PF) PF)))
private theorem t797_ok : checkShortTree certSigmaS1Tbl st_1399 1 T [F,T,F,F,T,F] t797 = true := rfl
private def t798 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF) PF)
private theorem t798_ok : checkShortTree certSigmaS1Tbl st_1399 1 T [F,T,F,F,T,T] t798 = true := rfl
private def t795 : ShortTree := SN (some h796) t797 t798
private theorem t795_ok : checkShortTree certSigmaS1Tbl st_1399 1 T [F,T,F,F,T] t795 = true := checkShortTree_node_of h796_ok t797_ok t798_ok
private def t792 : ShortTree := SN (some h793) t794 t795
private theorem t792_ok : checkShortTree certSigmaS1Tbl st_1399 1 T [F,T,F,F] t792 = true := checkShortTree_node_of h793_ok t794_ok t795_ok
private def t799 : ShortTree := (PL 4 0)
private theorem t799_ok : checkShortTree certSigmaS1Tbl st_1399 1 T [F,T,F,T] t799 = true := rfl
private def t790 : ShortTree := SN (some h791) t792 t799
private theorem t790_ok : checkShortTree certSigmaS1Tbl st_1399 1 T [F,T,F] t790 = true := checkShortTree_node_of h791_ok t792_ok t799_ok
private def t800 : ShortTree := (PL 4 0)
private theorem t800_ok : checkShortTree certSigmaS1Tbl st_1399 1 T [F,T,T] t800 = true := rfl
private def t788 : ShortTree := SN (some h789) t790 t800
private theorem t788_ok : checkShortTree certSigmaS1Tbl st_1399 1 T [F,T] t788 = true := checkShortTree_node_of h789_ok t790_ok t800_ok
private def t785 : ShortTree := SN (some h786) t787 t788
private theorem t785_ok : checkShortTree certSigmaS1Tbl st_1399 1 T [F] t785 = true := checkShortTree_node_of h786_ok t787_ok t788_ok
private def t801 : ShortTree := (PL 4 0)
private theorem t801_ok : checkShortTree certSigmaS1Tbl st_1399 1 T [T] t801 = true := rfl
private def t784 : ShortTree := SN none t785 t801
private theorem t784_ok : checkShortTree certSigmaS1Tbl st_1399 1 T [] t784 = true := checkShortTree_node_of rfl t785_ok t801_ok
private theorem st_1399_ok : ∃ st mv, certSigmaS1Tbl.get 1399 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1399) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t784) rfl (checkSigmaMove_freeze_of rfl rfl t784_ok)

private def st_1400 : SState := (SS [(SF [0] [] [F,F,T,F,T,T,F,F,T,T,F] [F,F,T,F,T,T,F,F,T,T]),(SF [0,0] [[F,F,T,F,T,T,F,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,F,T,F,T,T,F,F,T,T,F] [F,F,T,F,T,T,F,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,F,T,F,T,T,F,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,F,T,F,T,T,F,F,T,T,F] [F,F,T,F,T,T,F,F,T,T])] 1)
private def h804 : HereWit := (DF 2)
private theorem h804_ok : checkHereWit certSigmaS1Tbl st_1400 1 [F] h804 = true := rfl
private def t805 : ShortTree := (PL 2 1)
private theorem t805_ok : checkShortTree certSigmaS1Tbl st_1400 1 T [F,F] t805 = true := rfl
private def h807 : HereWit := (HS (SW 1360 0 2 0 0 [4,0,2,1,3,5,6]))
private theorem h807_ok : checkHereWit certSigmaS1Tbl st_1400 1 [F,T] h807 = true := rfl
private def h809 : HereWit := (DF 4)
private theorem h809_ok : checkHereWit certSigmaS1Tbl st_1400 1 [F,T,F] h809 = true := rfl
private def h811 : HereWit := (DF 2)
private theorem h811_ok : checkHereWit certSigmaS1Tbl st_1400 1 [F,T,F,F] h811 = true := rfl
private def t812 : ShortTree := PF
private theorem t812_ok : checkShortTree certSigmaS1Tbl st_1400 1 T [F,T,F,F,F] t812 = true := rfl
private def h814 : HereWit := (DF 4)
private theorem h814_ok : checkHereWit certSigmaS1Tbl st_1400 1 [F,T,F,F,T] h814 = true := rfl
private def t815 : ShortTree := (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (HS (SW 1401 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (DF 2)) (SL (DF 4)))) PF) PF)))
private theorem t815_ok : checkShortTree certSigmaS1Tbl st_1400 1 T [F,T,F,F,T,F] t815 = true := rfl
private def t816 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF) PF)
private theorem t816_ok : checkShortTree certSigmaS1Tbl st_1400 1 T [F,T,F,F,T,T] t816 = true := rfl
private def t813 : ShortTree := SN (some h814) t815 t816
private theorem t813_ok : checkShortTree certSigmaS1Tbl st_1400 1 T [F,T,F,F,T] t813 = true := checkShortTree_node_of h814_ok t815_ok t816_ok
private def t810 : ShortTree := SN (some h811) t812 t813
private theorem t810_ok : checkShortTree certSigmaS1Tbl st_1400 1 T [F,T,F,F] t810 = true := checkShortTree_node_of h811_ok t812_ok t813_ok
private def t817 : ShortTree := (PL 4 0)
private theorem t817_ok : checkShortTree certSigmaS1Tbl st_1400 1 T [F,T,F,T] t817 = true := rfl
private def t808 : ShortTree := SN (some h809) t810 t817
private theorem t808_ok : checkShortTree certSigmaS1Tbl st_1400 1 T [F,T,F] t808 = true := checkShortTree_node_of h809_ok t810_ok t817_ok
private def t818 : ShortTree := (PL 4 0)
private theorem t818_ok : checkShortTree certSigmaS1Tbl st_1400 1 T [F,T,T] t818 = true := rfl
private def t806 : ShortTree := SN (some h807) t808 t818
private theorem t806_ok : checkShortTree certSigmaS1Tbl st_1400 1 T [F,T] t806 = true := checkShortTree_node_of h807_ok t808_ok t818_ok
private def t803 : ShortTree := SN (some h804) t805 t806
private theorem t803_ok : checkShortTree certSigmaS1Tbl st_1400 1 T [F] t803 = true := checkShortTree_node_of h804_ok t805_ok t806_ok
private def t819 : ShortTree := (PL 4 0)
private theorem t819_ok : checkShortTree certSigmaS1Tbl st_1400 1 T [T] t819 = true := rfl
private def t802 : ShortTree := SN none t803 t819
private theorem t802_ok : checkShortTree certSigmaS1Tbl st_1400 1 T [] t802 = true := checkShortTree_node_of rfl t803_ok t819_ok
private theorem st_1400_ok : ∃ st mv, certSigmaS1Tbl.get 1400 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1400) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t802) rfl (checkSigmaMove_freeze_of rfl rfl t802_ok)

private def sl39 : List SigmaMove := [
  (MF 0 T (LD (BS 0 [(DL 0),(DL 0),(DL 0),(DL 1),(DL 0),(DL 1),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) (SN none (SN (some (DF 0)) (PL 0 0) (SN (some (DF 0)) (SN (some (DF 0)) (PL 0 0) (PL 1 0)) (PL 1 0))) (PL 0 0)))
]
private theorem sl39_ok : checkSigmaMoveSlice certSigmaS1Tbl 1401 sl39 = true := rfl

private def st_1402 : SState := (SS [(SF [0] [] [F,T,F,F,T,F,T,T,F,F,T,T,F] [F,T,F,F,T,F,T,T,F,F,T,T]),(SF [0,0] [[F,T,F,F,T,F,T,T,F,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,F,T,F,T,T,F,F,T,T,F] [F,T,F,F,T,F,T,T,F,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,F,T,F,T,T,F,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,F,T,F,T,T,F,F,T,T,F] [F,T,F,F,T,F,T,T,F,F,T,T])] 1)
private def t820 : ShortTree := (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF) PF))) (PL 4 0)) (PL 4 0))) (PL 4 0))
private theorem t820_ok : checkShortTree certSigmaS1Tbl st_1402 1 T [] t820 = true := rfl
private theorem st_1402_ok : ∃ st mv, certSigmaS1Tbl.get 1402 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1402) (mv := MF 1 T (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t820) rfl (checkSigmaMove_freeze_of rfl rfl t820_ok)

private def sl40 : List SigmaMove := [
  (MF 1 T (LS (SW 1951 0 1 2 0 [0,1,2,3,4,5,6,7,8])) (SN none (SN (some (DF 2)) (PL 2 1) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF)) PF) PF))) (PL 4 0)) (PL 4 0))) (PL 4 0)))
]
private theorem sl40_ok : checkSigmaMoveSlice certSigmaS1Tbl 1403 sl40 = true := rfl

private def st_1404 : SState := (SS [(SF [0] [] [F,T,T,F,F,T,F,T,T,F,F,T,T,F] [F,T,T,F,F,T,F,T,T,F,F,T,T]),(SF [0,0] [[F,T,T,F,F,T,F,T,T,F,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,T,F,F,T,F,T,T,F,F,T,T,F] [F,T,T,F,F,T,F,T,T,F,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,T,F,F,T,F,T,T,F,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,T,F,F,T,F,T,T,F,F,T,T,F] [F,T,T,F,F,T,F,T,T,F,F,T,T])] 1)
private def t821 : ShortTree := (SN none (PR 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (HS (SW 1363 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SL (HS (SW 1371 0 2 0 0 [4,0,2,1,3,5,6]))) (SL (DF 4)))) PF) PF))) PF) (PR 4 0))) (PR 2 2)) (PR 4 0)))
private theorem t821_ok : checkShortTree certSigmaS1Tbl st_1404 1 F [] t821 = true := rfl
private theorem st_1404_ok : ∃ st mv, certSigmaS1Tbl.get 1404 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1404) (mv := MF 1 F (LD (BS 0 [(DL 0),(DL 0),(BP 1 [(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DG 2 1),(DR 4),(DG 2 1),(DG 2 1)]),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0),(DL 0)])) t821) rfl (checkSigmaMove_freeze_of rfl rfl t821_ok)

private def st_1405 : SState := (SS [(SF [0] [] [F,T,F,T,T,F] [F,T,F,T,T]),(SF [0,0] [[F,T,F,T,T,F]] [F] []),(SF [0,1,0] [[F],[F]] [F] []),(SF [0,2,0] [[F],[F]] [F] []),(SF [1] [] [F,T,F,T,T,F] [F,T,F,T,T]),(SF [1,0,1] [[F],[F]] [F] []),(SF [1,1] [[F,T,F,T,T,F]] [F] []),(SF [1,2,1] [[F],[F]] [F] []),(SF [2] [] [F,T,F,T,T,F] [F,T,F,T,T])] 1)
private def h824 : HereWit := (DF 2)
private theorem h824_ok : checkHereWit certSigmaS1Tbl st_1405 1 [F] h824 = true := rfl
private def t825 : ShortTree := (PL 2 1)
private theorem t825_ok : checkShortTree certSigmaS1Tbl st_1405 1 T [F,F] t825 = true := rfl
private def h827 : HereWit := (DF 4)
private theorem h827_ok : checkHereWit certSigmaS1Tbl st_1405 1 [F,T] h827 = true := rfl
private def t828 : ShortTree := (SN (some (DF 4)) (PL 4 0) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (PL 4 0) (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SL (DF 4))) PF) PF))) PF) PF)))
private theorem t828_ok : checkShortTree certSigmaS1Tbl st_1405 1 T [F,T,F] t828 = true := rfl
private def t829 : ShortTree := (SN (some (DF 4)) (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (HS (SW 1311 0 2 0 0 [4,0,2,1,3,5,6]))) (SN (some (DF 2)) PF (SN (some (DF 4)) (SN (some (DF 2)) PF (SN (some (DF 2)) PF (SL (DF 4)))) (SN (some (DF 4)) (SN (some (DF 4)) (SL (DF 2)) PF) PF))) (PL 2 1)) (PL 2 1))) PF) PF)
private theorem t829_ok : checkShortTree certSigmaS1Tbl st_1405 1 T [F,T,T] t829 = true := rfl
private def t826 : ShortTree := SN (some h827) t828 t829
private theorem t826_ok : checkShortTree certSigmaS1Tbl st_1405 1 T [F,T] t826 = true := checkShortTree_node_of h827_ok t828_ok t829_ok
private def t823 : ShortTree := SN (some h824) t825 t826
private theorem t823_ok : checkShortTree certSigmaS1Tbl st_1405 1 T [F] t823 = true := checkShortTree_node_of h824_ok t825_ok t826_ok
private def t830 : ShortTree := (PL 4 0)
private theorem t830_ok : checkShortTree certSigmaS1Tbl st_1405 1 T [T] t830 = true := rfl
private def t822 : ShortTree := SN none t823 t830
private theorem t822_ok : checkShortTree certSigmaS1Tbl st_1405 1 T [] t822 = true := checkShortTree_node_of rfl t823_ok t830_ok
private theorem st_1405_ok : ∃ st mv, certSigmaS1Tbl.get 1405 = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true :=
  sigma_state_of_get_move (st := st_1405) (mv := MF 1 T (LD (BP 0 [(DR 0),(BS 1 [(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DG 2 0),(DL 4),(DG 2 0),(DL 4)]),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0),(DR 0)])) t822) rfl (checkSigmaMove_freeze_of rfl rfl t822_ok)

theorem sigmaS1P13_ok :
    ∀ i, 1269 ≤ i → i < 1406 →
      ∃ st mv, certSigmaS1Tbl.get i = some st ∧ checkSigmaMove certSigmaS1Tbl st mv = true := by
  intro i hlo hhi
  by_cases h0 : i < 1342
  · 
    by_cases h1 : i < 1308
    · 
      by_cases h2 : i < 1289
      · 
        by_cases h3 : i < 1278
        · 
          by_cases h4 : i < 1273
          · 
            by_cases h5 : i < 1270
            · exact (by omega : 1269 = i) ▸ st_1269_ok
            · 
              by_cases h6 : i < 1272
              · exact sigma_step_of_checkMoveSlice sl0_ok i (by omega) (by change i < 1272; omega)
              · exact sigma_step_of_checkMoveSlice sl1_ok i (by omega) (by change i < 1273; omega)
          · 
            by_cases h7 : i < 1276
            · 
              by_cases h8 : i < 1274
              · exact (by omega : 1273 = i) ▸ st_1273_ok
              · exact sigma_step_of_checkMoveSlice sl2_ok i (by omega) (by change i < 1276; omega)
            · 
              by_cases h9 : i < 1277
              · exact sigma_step_of_checkMoveSlice sl3_ok i (by omega) (by change i < 1277; omega)
              · exact (by omega : 1277 = i) ▸ st_1277_ok
        · 
          by_cases h10 : i < 1283
          · 
            by_cases h11 : i < 1280
            · exact sigma_step_of_checkMoveSlice sl4_ok i (by omega) (by change i < 1280; omega)
            · 
              by_cases h12 : i < 1282
              · exact sigma_step_of_checkMoveSlice sl5_ok i (by omega) (by change i < 1282; omega)
              · exact (by omega : 1282 = i) ▸ st_1282_ok
          · 
            by_cases h13 : i < 1286
            · 
              by_cases h14 : i < 1285
              · exact sigma_step_of_checkMoveSlice sl6_ok i (by omega) (by change i < 1285; omega)
              · exact (by omega : 1285 = i) ▸ st_1285_ok
            · 
              by_cases h15 : i < 1288
              · exact sigma_step_of_checkMoveSlice sl7_ok i (by omega) (by change i < 1288; omega)
              · exact sigma_step_of_checkMoveSlice sl8_ok i (by omega) (by change i < 1289; omega)
      · 
        by_cases h16 : i < 1297
        · 
          by_cases h17 : i < 1293
          · 
            by_cases h18 : i < 1290
            · exact (by omega : 1289 = i) ▸ st_1289_ok
            · 
              by_cases h19 : i < 1292
              · exact sigma_step_of_checkMoveSlice sl9_ok i (by omega) (by change i < 1292; omega)
              · exact sigma_step_of_checkMoveSlice sl10_ok i (by omega) (by change i < 1293; omega)
          · 
            by_cases h20 : i < 1295
            · 
              by_cases h21 : i < 1294
              · exact (by omega : 1293 = i) ▸ st_1293_ok
              · exact (by omega : 1294 = i) ▸ st_1294_ok
            · 
              by_cases h22 : i < 1296
              · exact (by omega : 1295 = i) ▸ st_1295_ok
              · exact (by omega : 1296 = i) ▸ st_1296_ok
        · 
          by_cases h23 : i < 1302
          · 
            by_cases h24 : i < 1300
            · exact sigma_step_of_checkMoveSlice sl11_ok i (by omega) (by change i < 1300; omega)
            · 
              by_cases h25 : i < 1301
              · exact (by omega : 1300 = i) ▸ st_1300_ok
              · exact (by omega : 1301 = i) ▸ st_1301_ok
          · 
            by_cases h26 : i < 1305
            · 
              by_cases h27 : i < 1304
              · exact sigma_step_of_checkMoveSlice sl12_ok i (by omega) (by change i < 1304; omega)
              · exact (by omega : 1304 = i) ▸ st_1304_ok
            · 
              by_cases h28 : i < 1307
              · exact sigma_step_of_checkMoveSlice sl13_ok i (by omega) (by change i < 1307; omega)
              · exact (by omega : 1307 = i) ▸ st_1307_ok
    · 
      by_cases h29 : i < 1324
      · 
        by_cases h30 : i < 1316
        · 
          by_cases h31 : i < 1311
          · 
            by_cases h32 : i < 1309
            · exact (by omega : 1308 = i) ▸ st_1308_ok
            · 
              by_cases h33 : i < 1310
              · exact sigma_step_of_checkMoveSlice sl14_ok i (by omega) (by change i < 1310; omega)
              · exact (by omega : 1310 = i) ▸ st_1310_ok
          · 
            by_cases h34 : i < 1314
            · 
              by_cases h35 : i < 1313
              · exact sigma_step_of_checkMoveSlice sl15_ok i (by omega) (by change i < 1313; omega)
              · exact (by omega : 1313 = i) ▸ st_1313_ok
            · 
              by_cases h36 : i < 1315
              · exact (by omega : 1314 = i) ▸ st_1314_ok
              · exact (by omega : 1315 = i) ▸ st_1315_ok
        · 
          by_cases h37 : i < 1320
          · 
            by_cases h38 : i < 1318
            · exact sigma_step_of_checkMoveSlice sl16_ok i (by omega) (by change i < 1318; omega)
            · 
              by_cases h39 : i < 1319
              · exact (by omega : 1318 = i) ▸ st_1318_ok
              · exact (by omega : 1319 = i) ▸ st_1319_ok
          · 
            by_cases h40 : i < 1322
            · 
              by_cases h41 : i < 1321
              · exact (by omega : 1320 = i) ▸ st_1320_ok
              · exact (by omega : 1321 = i) ▸ st_1321_ok
            · 
              by_cases h42 : i < 1323
              · exact sigma_step_of_checkMoveSlice sl17_ok i (by omega) (by change i < 1323; omega)
              · exact sigma_step_of_checkMoveSlice sl18_ok i (by omega) (by change i < 1324; omega)
      · 
        by_cases h43 : i < 1333
        · 
          by_cases h44 : i < 1328
          · 
            by_cases h45 : i < 1325
            · exact (by omega : 1324 = i) ▸ st_1324_ok
            · 
              by_cases h46 : i < 1327
              · exact sigma_step_of_checkMoveSlice sl19_ok i (by omega) (by change i < 1327; omega)
              · exact (by omega : 1327 = i) ▸ st_1327_ok
          · 
            by_cases h47 : i < 1330
            · 
              by_cases h48 : i < 1329
              · exact (by omega : 1328 = i) ▸ st_1328_ok
              · exact (by omega : 1329 = i) ▸ st_1329_ok
            · 
              by_cases h49 : i < 1331
              · exact (by omega : 1330 = i) ▸ st_1330_ok
              · exact sigma_step_of_checkMoveSlice sl20_ok i (by omega) (by change i < 1333; omega)
        · 
          by_cases h50 : i < 1338
          · 
            by_cases h51 : i < 1335
            · 
              by_cases h52 : i < 1334
              · exact (by omega : 1333 = i) ▸ st_1333_ok
              · exact sigma_step_of_checkMoveSlice sl21_ok i (by omega) (by change i < 1335; omega)
            · 
              by_cases h53 : i < 1336
              · exact (by omega : 1335 = i) ▸ st_1335_ok
              · exact sigma_step_of_checkMoveSlice sl22_ok i (by omega) (by change i < 1338; omega)
          · 
            by_cases h54 : i < 1340
            · 
              by_cases h55 : i < 1339
              · exact sigma_step_of_checkMoveSlice sl23_ok i (by omega) (by change i < 1339; omega)
              · exact (by omega : 1339 = i) ▸ st_1339_ok
            · 
              by_cases h56 : i < 1341
              · exact (by omega : 1340 = i) ▸ st_1340_ok
              · exact (by omega : 1341 = i) ▸ st_1341_ok
  · 
    by_cases h57 : i < 1377
    · 
      by_cases h58 : i < 1360
      · 
        by_cases h59 : i < 1351
        · 
          by_cases h60 : i < 1347
          · 
            by_cases h61 : i < 1345
            · exact sigma_step_of_checkMoveSlice sl24_ok i (by omega) (by change i < 1345; omega)
            · 
              by_cases h62 : i < 1346
              · exact (by omega : 1345 = i) ▸ st_1345_ok
              · exact (by omega : 1346 = i) ▸ st_1346_ok
          · 
            by_cases h63 : i < 1349
            · 
              by_cases h64 : i < 1348
              · exact sigma_step_of_checkMoveSlice sl25_ok i (by omega) (by change i < 1348; omega)
              · exact (by omega : 1348 = i) ▸ st_1348_ok
            · 
              by_cases h65 : i < 1350
              · exact (by omega : 1349 = i) ▸ st_1349_ok
              · exact sigma_step_of_checkMoveSlice sl26_ok i (by omega) (by change i < 1351; omega)
        · 
          by_cases h66 : i < 1355
          · 
            by_cases h67 : i < 1352
            · exact (by omega : 1351 = i) ▸ st_1351_ok
            · 
              by_cases h68 : i < 1353
              · exact (by omega : 1352 = i) ▸ st_1352_ok
              · exact sigma_step_of_checkMoveSlice sl27_ok i (by omega) (by change i < 1355; omega)
          · 
            by_cases h69 : i < 1357
            · 
              by_cases h70 : i < 1356
              · exact (by omega : 1355 = i) ▸ st_1355_ok
              · exact (by omega : 1356 = i) ▸ st_1356_ok
            · 
              by_cases h71 : i < 1358
              · exact sigma_step_of_checkMoveSlice sl28_ok i (by omega) (by change i < 1358; omega)
              · exact sigma_step_of_checkMoveSlice sl29_ok i (by omega) (by change i < 1360; omega)
      · 
        by_cases h72 : i < 1369
        · 
          by_cases h73 : i < 1363
          · 
            by_cases h74 : i < 1361
            · exact sigma_step_of_checkMoveSlice sl30_ok i (by omega) (by change i < 1361; omega)
            · 
              by_cases h75 : i < 1362
              · exact (by omega : 1361 = i) ▸ st_1361_ok
              · exact (by omega : 1362 = i) ▸ st_1362_ok
          · 
            by_cases h76 : i < 1366
            · 
              by_cases h77 : i < 1365
              · exact sigma_step_of_checkMoveSlice sl31_ok i (by omega) (by change i < 1365; omega)
              · exact (by omega : 1365 = i) ▸ st_1365_ok
            · 
              by_cases h78 : i < 1367
              · exact (by omega : 1366 = i) ▸ st_1366_ok
              · exact sigma_step_of_checkMoveSlice sl32_ok i (by omega) (by change i < 1369; omega)
        · 
          by_cases h79 : i < 1373
          · 
            by_cases h80 : i < 1371
            · 
              by_cases h81 : i < 1370
              · exact (by omega : 1369 = i) ▸ st_1369_ok
              · exact (by omega : 1370 = i) ▸ st_1370_ok
            · 
              by_cases h82 : i < 1372
              · exact sigma_step_of_checkMoveSlice sl33_ok i (by omega) (by change i < 1372; omega)
              · exact (by omega : 1372 = i) ▸ st_1372_ok
          · 
            by_cases h83 : i < 1375
            · 
              by_cases h84 : i < 1374
              · exact sigma_step_of_checkMoveSlice sl34_ok i (by omega) (by change i < 1374; omega)
              · exact (by omega : 1374 = i) ▸ st_1374_ok
            · 
              by_cases h85 : i < 1376
              · exact (by omega : 1375 = i) ▸ st_1375_ok
              · exact (by omega : 1376 = i) ▸ st_1376_ok
    · 
      by_cases h86 : i < 1391
      · 
        by_cases h87 : i < 1384
        · 
          by_cases h88 : i < 1380
          · 
            by_cases h89 : i < 1378
            · exact sigma_step_of_checkMoveSlice sl35_ok i (by omega) (by change i < 1378; omega)
            · 
              by_cases h90 : i < 1379
              · exact (by omega : 1378 = i) ▸ st_1378_ok
              · exact (by omega : 1379 = i) ▸ st_1379_ok
          · 
            by_cases h91 : i < 1382
            · 
              by_cases h92 : i < 1381
              · exact (by omega : 1380 = i) ▸ st_1380_ok
              · exact (by omega : 1381 = i) ▸ st_1381_ok
            · 
              by_cases h93 : i < 1383
              · exact sigma_step_of_checkMoveSlice sl36_ok i (by omega) (by change i < 1383; omega)
              · exact (by omega : 1383 = i) ▸ st_1383_ok
        · 
          by_cases h94 : i < 1387
          · 
            by_cases h95 : i < 1385
            · exact (by omega : 1384 = i) ▸ st_1384_ok
            · 
              by_cases h96 : i < 1386
              · exact (by omega : 1385 = i) ▸ st_1385_ok
              · exact (by omega : 1386 = i) ▸ st_1386_ok
          · 
            by_cases h97 : i < 1389
            · 
              by_cases h98 : i < 1388
              · exact (by omega : 1387 = i) ▸ st_1387_ok
              · exact (by omega : 1388 = i) ▸ st_1388_ok
            · 
              by_cases h99 : i < 1390
              · exact (by omega : 1389 = i) ▸ st_1389_ok
              · exact (by omega : 1390 = i) ▸ st_1390_ok
      · 
        by_cases h100 : i < 1398
        · 
          by_cases h101 : i < 1394
          · 
            by_cases h102 : i < 1392
            · exact sigma_step_of_checkMoveSlice sl37_ok i (by omega) (by change i < 1392; omega)
            · 
              by_cases h103 : i < 1393
              · exact (by omega : 1392 = i) ▸ st_1392_ok
              · exact (by omega : 1393 = i) ▸ st_1393_ok
          · 
            by_cases h104 : i < 1396
            · 
              by_cases h105 : i < 1395
              · exact (by omega : 1394 = i) ▸ st_1394_ok
              · exact sigma_step_of_checkMoveSlice sl38_ok i (by omega) (by change i < 1396; omega)
            · 
              by_cases h106 : i < 1397
              · exact (by omega : 1396 = i) ▸ st_1396_ok
              · exact (by omega : 1397 = i) ▸ st_1397_ok
        · 
          by_cases h107 : i < 1402
          · 
            by_cases h108 : i < 1400
            · 
              by_cases h109 : i < 1399
              · exact (by omega : 1398 = i) ▸ st_1398_ok
              · exact (by omega : 1399 = i) ▸ st_1399_ok
            · 
              by_cases h110 : i < 1401
              · exact (by omega : 1400 = i) ▸ st_1400_ok
              · exact sigma_step_of_checkMoveSlice sl39_ok i (by omega) (by change i < 1402; omega)
          · 
            by_cases h111 : i < 1404
            · 
              by_cases h112 : i < 1403
              · exact (by omega : 1402 = i) ▸ st_1402_ok
              · exact sigma_step_of_checkMoveSlice sl40_ok i (by omega) (by change i < 1404; omega)
            · 
              by_cases h113 : i < 1405
              · exact (by omega : 1404 = i) ▸ st_1404_ok
              · exact (by omega : 1405 = i) ▸ st_1405_ok

end SigmaS1P13

end XYXAvoid
