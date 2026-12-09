/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.MaxLeanUnavoidBase

import Mathlib.Tactic

/-!
# Pure-Kernel Unavoidability Certificate for Boundary Digraph `M1`

Pure-kernel verified two-sided factor-learning DAG (160 lemmas).
-/

@[expose] public section

namespace XYXAvoid

section certM1Cert

private abbrev F := false
private abbrev T := true
private abbrev E : BinMap (ℕ × ℕ) := BinMap.empty
private abbrev N := @BinMap.node (ℕ × ℕ)
private abbrev C := DT.cube
private abbrev O := DT.occ
private abbrev H := DT.hit
private abbrev BR := DT.branchR
private abbrev BL := DT.branchL

private def certM1Tbl : BinMap (ℕ × ℕ) :=
  (N (some (8,36)) (N (some (8,172)) (N (some (10,868)) (N (some (11,660)) (N (some (16,51620)) (N (some (32,3530115492)) (N (some (18,158116)) (N (some (9,180)) E E) E) (N none (N (some (13,2468)) E E) (N none (N (some (1,0)) E E) E))) (N none (N (some (24,6900132)) (N (some (11,1332)) E E) E) (N none (N (some (15,27044)) E E) (N none (N (some (6,36)) E E) E)))) (N none (N (some (19,338276)) (N (some (20,608676)) (N (some (10,820)) E E) E) (N none (N (some (14,10660)) E E) (N none (N (some (5,10)) E E) E))) (N none (N (some (28,40454564)) (N (some (12,2404)) E E) E) (N none (N (some (16,13476)) E E) (N none (N (some (8,76)) E E) E))))) (N none (N (some (13,5780)) (N (some (28,174666916)) (N (some (19,158116)) (N (some (9,420)) E E) E) (N none (N (some (14,3380)) E E) (N none (N (some (3,4)) E E) E))) (N none (N (some (26,40454564)) (N (some (11,1188)) E E) E) (N none (N (some (16,22884)) E E) (N none (N (some (7,20)) E E) E)))) (N none (N (some (16,54068)) (N (some (22,2705828)) (N (some (10,420)) E E) E) (N none (N (some (15,19764)) E E) (N none (N (some (6,44)) E E) E))) (N none (N (some (30,308890020)) (N (some (13,3380)) E E) E) (N none (N (some (17,84388)) E E) (N none (N (some (8,100)) E E) E)))))) (N none (N (some (10,204)) (N (some (15,26260)) (N (some (33,3530115492)) (N (some (18,79012)) (N (some (9,148)) E E) E) (N none (N (some (14,4916)) E E) (N none (N (some (2,0)) E E) E))) (N none (N (some (25,6900132)) (N (some (11,356)) E E) E) (N none (N (some (15,13476)) E E) (N none (N (some (7,76)) E E) E)))) (N none (N (some (17,85300)) (N (some (21,608676)) (N (some (10,660)) E E) E) (N none (N (some (14,13476)) E E) (N none (N (some (5,20)) E E) E))) (N none (N (some (29,308890020)) (N (some (12,1188)) E E) E) (N none (N (some (17,76132)) E E) (N none (N (some (8,52)) E E) E))))) (N none (N (some (13,1188)) (N (some (21,1206692)) (N (some (19,79012)) (N (some (10,716)) E E) E) (N none (N (some (14,6500)) E E) (N none (N (some (4,12)) E E) E))) (N none (N (some (27,40454564)) (N (some (12,3380)) E E) E) (N none (N (some (16,27044)) E E) (N none (N (some (7,36)) E E) E)))) (N none (N (some (16,42644)) (N (some (23,6900132)) (N (some (11,716)) E E) E) (N none (N (some (15,22884)) E E) (N none (N (some (6,52)) E E) E))) (N none (N (some (31,1382631844)) (N (some (13,6500)) E E) E) (N none (N (some (18,153956)) E E) (N none (N (some (9,204)) E E) E))))))) (N none (N (some (9,100)) (N (some (11,1444)) (N (some (15,11572)) (N (some (32,1382626468)) (N (some (18,84388)) (N (some (9,308)) E E) E) (N none (N (some (13,5284)) E E) (N none (N (some (2,2)) E E) E))) (N none (N (some (24,6894756)) (N (some (11,1684)) E E) E) (N none (N (some (15,18852)) E E) (N none (N (some (7,44)) E E) E)))) (N none (N (some (18,215460)) (N (some (20,603300)) (N (some (10,308)) E E) E) (N none (N (some (14,2468)) E E) (N none (N (some (5,12)) E E) E))) (N none (N (some (28,40449188)) (N (some (12,2468)) E E) E) (N none (N (some (17,22884)) E E) (N none (N (some (8,180)) E E) E))))) (N none (N (some (13,6564)) (N (some (23,2700452)) (N (some (19,84388)) (N (some (9,164)) E E) E) (N none (N (some (14,9876)) E E) (N none (N (some (4,10)) E E) E))) (N none (N (some (26,40449188)) (N (some (12,820)) E E) E) (N none (N (some (16,10596)) E E) (N none (N (some (7,100)) E E) E)))) (N none (N (some (16,52532)) (N (some (22,2700452)) (N (some (10,164)) E E) E) (N none (N (some (15,9876)) E E) (N none (N (some (6,12)) E E) E))) (N none (N (some (30,308884644)) (N (some (13,1684)) E E) E) (N none (N (some (17,79012)) E E) (N none (N (some (8,164)) E E) E)))))) (N none (N (some (10,180)) (N (some (15,6500)) (N (some (33,1382626468)) (N (some (19,153956)) (N (some (9,356)) E E) E) (N none (N (some (14,11572)) E E) (N none (N (some (3,2)) E E) E))) (N none (N (some (25,6894756)) (N (some (11,420)) E E) E) (N none (N (some (16,19764)) E E) (N none (N (some (7,52)) E E) E)))) (N none (N (some (17,92580)) (N (some (21,603300)) (N (some (10,356)) E E) E) (N none (N (some (15,21300)) E E) (N none (N (some (5,4)) E E) E))) (N none (N (some (29,308884644)) (N (some (13,4916)) E E) E) (N none (N (some (17,27044)) E E) (N none (N (some (8,148)) E E) E))))) (N none (N (some (12,2868)) (N (some (21,1651876)) (N (some (20,158116)) (N (some (10,692)) E E) E) (N none (N (some (14,10596)) E E) (N none (N (some (4,4)) E E) E))) (N none (N (some (27,40449188)) (N (some (12,1684)) E E) E) (N none (N (some (16,18852)) E E) (N none (N (some (8,204)) E E) E)))) (N none (N (some (16,55652)) (N (some (23,6894756)) (N (some (11,820)) E E) E) (N none (N (some (15,10596)) E E) (N none (N (some (6,20)) E E) E))) (N none (N (some (31,1382626468)) (N (some (13,2404)) E E) E) (N none (N (some (18,76132)) E E) (N none (N (some (9,332)) E E) E))))))))

private def certM1Slice0 : List (ℕ × ℕ × DT) := [
  (8, 36, (BR (C 6 1) (C 0 3))),
  (8, 172, (BR (C 3 2) (BL (C 0 1) (BR (BL (BR (BR (C 11 1) (O 0 [T] [F,T] [T,F] [T,F] [7,4,4,3,8,8,7,1,0,7,1,0])) (BL (O 0 [T] [F] [F,T] [F,T] [6,8,8,1,0,0,4,1,0,4,1,0]) (BR (BL (BL (O 0 [F] [T] [F,T] [F,T] [1,0,0,2,10,10,3,6,0,3,6,0]) (C 0 2)) (BL (O 0 [T] [T,F] [F,T,T,F] [F,T,T,F] [1,10,10,10,4,4,6,0,0,6,0,0]) (C 0 1))) (BR (BR (BR (C 15 1) (O 0 [T] [F,T] [T,F] [T,F] [8,5,5,4,12,12,8,2,0,8,2,0])) (C 8 3)) (C 13 1))))) (BL (O 0 [T] [F,T] [T,F] [T,F] [8,5,5,4,0,0,8,2,0,8,2,0]) (C 0 1))) (C 8 1))))),
  (9, 100, (BR (C 7 1) (BL (C 0 1) (O 0 [F] [T,F] [F,T] [F,T] [2,1,1,0,3,3,2,5,0,2,5,0])))),
  (10, 868, (O 0 [T] [F] [F,T] [F,T] [6,6,6,1,0,0,4,1,0,4,1,0])),
  (10, 180, (BR (C 8 1) (O 0 [F] [T] [F,T] [F,T] [1,0,0,2,2,2,6,3,0,6,3,0]))),
  (10, 204, (BR (C 8 1) (BL (C 0 1) (C 0 4)))),
  (11, 1444, (O 0 [T] [F] [T,F] [T,F] [5,7,7,1,1,1,5,2,0,5,2,0])),
  (11, 660, (BR (BL (C 0 1) (BR (C 11 1) (BL (C 0 5) (H 1 .flip 0)))) (C 6 2))),
  (12, 2868, (O 0 [T] [T,F] [F,T] [F,T] [8,2,2,2,5,5,7,3,0,7,3,0])),
  (13, 1188, (BR (C 11 1) (BL (C 0 1) (BR (C 7 3) (BL (C 0 3) (BR (BL (O 0 [F] [T,F] [F,T] [F,T] [4,3,3,2,13,13,4,0,0,4,0,0]) (C 0 1)) (C 15 1))))))),
  (13, 6564, (BR (O 0 [F] [F,T] [T,F] [T,F] [0,1,1,1,6,6,2,8,0,2,8,0]) (C 11 1))),
  (13, 5780, (O 0 [T] [F] [T,F] [T,F] [2,9,9,1,3,3,7,4,0,7,4,0])),
  (15, 6500, (BR (C 13 1) (BL (C 0 1) (O 0 [F] [T,F] [F,T] [F,T] [2,1,1,0,3,3,2,11,0,2,11,0])))),
  (15, 26260, (BR (O 0 [F] [F,T] [T,F] [T,F] [0,3,3,3,8,8,4,10,0,4,10,0]) (C 13 1))),
  (15, 11572, (BR (H 4 .id 6) (BL (C 0 1) (BR (C 12 2) (O 0 [T] [T,F] [F,T,F,T] [F,T,F,T] [11,12,12,3,0,0,8,2,0,8,2,0]))))),
  (16, 51620, (BR (O 0 [F] [T,F] [F,T] [F,T] [1,0,0,2,11,11,1,6,0,1,6,0]) (C 14 1))),
  (16, 55652, (O 0 [T] [F] [F,T] [F,T] [6,12,12,1,0,0,4,1,0,4,1,0])),
  (16, 42644, (O 0 [F] [T,F] [F,T,F,T] [F,T,F,T] [3,0,0,4,4,4,1,6,0,1,6,0])),
  (16, 52532, (BR (BL (C 0 1) (BR (BR (C 17 1) (BR (BR (H 2 .rev 13) (BR (H 1 .flip 15) (BR (BL (O 0 [F] [F,T] [T,F] [T,F] [2,0,0,0,5,5,1,13,0,1,13,0]) (BL (C 0 6) (C 0 1))) (C 21 1)))) (H 5 .flip 11))) (H 8 .id 7))) (C 14 1))),
  (16, 54068, (BR (BL (C 0 1) (BR (BR (C 17 1) (BL (O 0 [F] [F,T] [T,F] [T,F] [2,0,0,0,5,5,1,7,0,1,7,0]) (BL (BR (BR (H 12 .rev 9) (BR (H 1 .flip 17) (H 18 .flipRev 9))) (BR (BR (BR (C 23 1) (BR (BR (H 2 .rev 19) (BR (H 1 .flip 21) (BR (C 0 10) (C 27 1)))) (H 5 .flip 17))) (H 8 .id 13)) (C 21 1))) (C 0 1)))) (O 0 [T] [T,F] [F,T] [F,T] [15,3,3,3,6,6,14,4,0,14,4,0]))) (C 14 1))),
  (17, 92580, (O 0 [T] [F] [T,F] [T,F] [5,13,13,1,1,1,5,2,0,5,2,0])),
  (17, 85300, (BR (H 1 .flip 10) (C 0 6))),
  (18, 215460, (BR (BL (C 0 1) (BR (BL (C 0 3) (BR (C 20 1) (BL (BR (BL (H 2 .rev 0) (BL (C 0 9) (H 3 .flip 0))) (H 10 .id 12)) (C 0 1)))) (H 6 .id 10))) (C 16 1))),
  (19, 338276, (BR (H 7 .id 9) (O 0 [T] [F] [F,T] [F,T] [6,16,16,1,0,0,4,1,0,4,1,0]))),
  (21, 1651876, (BR (O 0 [F] [T,F] [F,T] [F,T] [1,0,0,2,16,16,1,11,0,1,11,0]) (C 19 1))),
  (21, 1206692, (BL (C 0 1) (BL (C 0 3) (BL (BL (H 2 .rev 0) (BL (BL (BL (C 0 1) (BR (BR (H 0 .id 22) (BL (BL (H 22 .id 0) (BL (BL (O 0 [F] [T,F] [F,T,F,T] [F,T,F,T] [3,0,0,4,4,4,1,15,0,1,15,0]) (C 0 2)) (H 4 .flip 0))) (BL (BL (H 12 .rev 0) (BL (BL (BL (C 0 1) (BL (BL (BL (C 0 1) (BL (C 0 3) (BL (BL (H 2 .rev 0) (BL (BL (BL (C 0 1) (C 0 15)) (H 1 .rev 0)) (H 3 .flip 0))) (C 0 1)))) (H 14 .flipRev 0)) (C 0 6))) (H 1 .rev 0)) (H 16 .flip 0))) (C 0 1)))) (BR (O 0 [F] [T,F] [F,T] [F,T] [8,1,1,0,24,24,8,4,0,8,4,0]) (C 27 1)))) (H 1 .rev 0)) (H 3 .flip 0))) (C 0 1))))),
  (23, 2700452, (BR (BL (C 0 1) (BR (C 23 1) (BL (C 0 3) (BR (BL (BR (H 9 .id 17) (BL (H 2 .rev 0) (BR (H 7 .id 21) (BL (BR (BL (BR (BL (C 0 1) (BR (C 35 1) (BR (BR (BR (C 38 1) (BR (C 0 14) (H 24 .id 21))) (H 17 .id 24)) (H 13 .id 24)))) (H 11 .id 23)) (H 1 .rev 0)) (C 31 1)) (H 3 .flip 0))))) (C 0 1)) (H 1 .flipRev 20))))) (C 18 2))),
  (28, 174666916, (O 0 [F] [F,T] [T,F,F,T] [T,F,F,T] [0,1,1,1,20,20,2,7,0,2,7,0])),
  (33, 1382626468, (BR (C 31 1) (BL (C 0 1) (BR (BL (C 0 3) (BR (H 9 .id 25) (BL (BR (H 7 .id 29) (BL (H 2 .rev 0) (BR (BL (BR (BL (BR (C 43 1) (BL (C 0 1) (BR (BR (BR (C 47 1) (BR (BR (H 0 .id 44) (BR (H 26 .id 30) (BR (BR (BR (C 53 1) (BR (BR (BR (C 56 1) (BR (BR (H 0 .id 53) (BR (BR (BR (C 61 1) (BR (BR (H 9 .id 53) (BR (H 7 .id 56) (BR (BR (C 0 23) (H 11 .id 56)) (C 65 1)))) (H 1 .flipRev 57))) (C 57 2)) (H 22 .id 44))) (H 15 .id 44))) (H 27 .id 30)) (H 10 .id 44))) (H 6 .id 44)) (C 51 1)))) (H 24 .id 30))) (H 17 .id 33)) (H 13 .id 33)))) (H 1 .rev 0)) (H 11 .id 31)) (H 3 .flip 0)) (C 39 1)))) (C 0 1)))) (H 1 .flipRev 28))))),
  (33, 3530115492, (BR (BL (C 0 1) (BR (C 33 1) (BL (C 0 3) (BR (BL (BR (BL (H 2 .rev 0) (BR (C 39 1) (BL (BR (BL (BR (H 0 .id 38) (BL (C 0 1) (BR (BR (H 28 .id 16) (C 43 2)) (H 22 .id 30)))) (H 1 .rev 0)) (H 15 .id 28)) (H 3 .flip 0)))) (H 27 .id 12)) (C 0 1)) (H 10 .id 25))))) (H 6 .id 23))),
  (32, 1382626468, (BR (H 28 .id 0) (C 27 2))),
  (32, 3530115492, (BR (H 29 .id 0) (C 30 1))),
  (31, 1382626468, (BR (H 30 .id 0) (H 22 .id 14))),
  (31, 1382631844, (BR (H 26 .id 9) (H 31 .id 0))),
  (30, 308884644, (BR (H 0 .id 23) (H 32 .id 0))),
  (30, 308890020, (BR (H 0 .id 23) (H 33 .id 0))),
  (29, 308884644, (BR (H 34 .id 0) (H 15 .id 14))),
  (29, 308890020, (BR (H 35 .id 0) (H 24 .id 9))),
  (28, 40449188, (BR (C 26 1) (H 36 .id 0))),
  (28, 40454564, (BR (C 26 1) (H 37 .id 0))),
  (27, 40449188, (BR (H 38 .id 0) (H 27 .id 0))),
  (27, 40454564, (BR (H 39 .id 0) (H 17 .id 12))),
  (26, 40449188, (BR (H 40 .id 0) (H 10 .id 14))),
  (26, 40454564, (BR (H 41 .id 0) (H 13 .id 12))),
  (25, 6894756, (BR (C 23 1) (H 42 .id 0)))
]

private theorem certM1Slice0_ok :
    checkSlice [M1_mask] certM1Tbl 0 certM1Slice0 = true := rfl

private def certM1Slice1 : List (ℕ × ℕ × DT) := [
  (25, 6900132, (BR (C 23 1) (H 43 .id 0))),
  (24, 6894756, (BR (H 44 .id 0) (H 6 .id 14))),
  (24, 6900132, (BR (H 45 .id 0) (H 11 .id 12))),
  (23, 6894756, (BR (H 46 .id 0) (C 21 1))),
  (23, 6900132, (BR (H 47 .id 0) (C 21 1))),
  (22, 2700452, (BR (H 26 .id 0) (H 48 .id 0))),
  (22, 2705828, (BR (H 7 .id 12) (H 49 .id 0))),
  (21, 603300, (BR (H 0 .id 14) (H 50 .id 0))),
  (21, 608676, (BR (H 9 .id 9) (H 51 .id 0))),
  (20, 603300, (BR (H 52 .id 0) (H 24 .id 0))),
  (20, 608676, (BR (H 53 .id 0) (H 1 .flipRev 13))),
  (20, 158116, (BR (C 18 1) (H 25 .id 0))),
  (19, 79012, (BR (C 17 1) (H 54 .id 0))),
  (19, 84388, (BR (C 17 1) (H 55 .id 0))),
  (19, 158116, (BR (H 56 .id 0) (H 21 .id 3))),
  (19, 153956, (BR (H 56 .rev 0) (H 14 .flip 5))),
  (18, 79012, (BR (H 57 .id 0) (H 17 .id 3))),
  (18, 84388, (BR (H 58 .id 0) (C 13 2))),
  (18, 158116, (BR (H 59 .id 0) (H 18 .id 3))),
  (18, 76132, (BR (H 57 .rev 0) (H 23 .id 0))),
  (18, 153956, (BR (H 60 .id 0) (C 1 6))),
  (17, 79012, (BR (H 61 .id 0) (H 13 .id 3))),
  (17, 84388, (BR (H 62 .id 0) (H 22 .id 0))),
  (17, 27044, (BR (C 15 1) (H 63 .id 0))),
  (17, 76132, (BR (H 64 .id 0) (H 1 .flipRev 10))),
  (17, 22884, (BR (C 15 1) (H 65 .id 0))),
  (16, 13476, (BR (C 14 1) (H 66 .id 0))),
  (16, 18852, (BR (H 0 .id 9) (H 67 .id 0))),
  (16, 27044, (BR (H 68 .id 0) (H 20 .id 0))),
  (16, 10596, (BR (C 14 1) (H 69 .id 0))),
  (16, 22884, (BR (H 70 .id 0) (H 1 .id 9))),
  (16, 19764, (BR (H 70 .rev 0) (H 21 .id 0))),
  (15, 13476, (BR (H 71 .id 0) (H 11 .id 3))),
  (15, 18852, (BR (H 72 .id 0) (H 15 .id 0))),
  (15, 27044, (BR (H 73 .id 0) (C 13 1))),
  (15, 10596, (BR (H 74 .id 0) (C 10 2))),
  (15, 22884, (BR (H 75 .id 0) (H 16 .id 0))),
  (15, 9876, (BR (H 74 .rev 0) (H 17 .id 0))),
  (15, 19764, (BR (H 76 .id 0) (H 18 .id 0))),
  (15, 21300, (BR (H 1 .flip 8) (H 19 .id 0))),
  (14, 13476, (BR (H 77 .id 0) (C 12 1))),
  (14, 2468, (BR (C 12 1) (H 78 .id 0))),
  (14, 10660, (BR (H 1 .flip 7) (H 79 .id 0))),
  (14, 10596, (BR (H 80 .id 0) (H 4 .flip 5))),
  (14, 6500, (BR (H 12 .id 0) (H 81 .id 0)))
]

private theorem certM1Slice1_ok :
    checkSlice [M1_mask] certM1Tbl 45 certM1Slice1 = true := rfl

private def certM1Slice2 : List (ℕ × ℕ × DT) := [
  (14, 9876, (BR (H 82 .id 0) (H 13 .id 0))),
  (14, 3380, (BR (C 12 1) (H 83 .id 0))),
  (14, 11572, (BR (H 14 .id 0) (H 79 .flipRev 0))),
  (14, 4916, (BR (H 2 .rev 6) (H 84 .id 0))),
  (13, 5284, (BR (H 7 .id 3) (H 85 .id 0))),
  (13, 2468, (BR (H 86 .id 0) (H 87 .id 0))),
  (13, 2404, (BR (H 86 .rev 0) (H 88 .id 0))),
  (13, 6500, (BR (H 89 .id 0) (C 11 1))),
  (13, 1684, (BR (C 11 1) (H 90 .id 0))),
  (13, 3380, (BR (H 91 .id 0) (H 92 .id 0))),
  (13, 4916, (BR (H 93 .id 0) (H 5 .flip 4))),
  (12, 1188, (BR (H 9 .id 0) (H 94 .id 0))),
  (12, 2468, (BR (H 95 .id 0) (H 10 .id 0))),
  (12, 2404, (BR (H 96 .id 0) (H 97 .id 0))),
  (12, 1684, (BR (H 98 .id 0) (H 11 .id 0))),
  (12, 3380, (BR (H 99 .id 0) (C 10 1))),
  (12, 820, (BR (C 10 1) (H 100 .id 0))),
  (11, 1188, (BR (H 101 .id 0) (H 1 .flipRev 4))),
  (11, 420, (BR (C 9 1) (H 102 .id 0))),
  (11, 356, (BR (C 9 1) (H 103 .id 0))),
  (11, 1684, (BR (H 104 .id 0) (C 9 1))),
  (11, 1332, (BR (H 1 .flip 4) (H 105 .id 0))),
  (11, 820, (BR (H 106 .id 0) (H 8 .id 0))),
  (11, 716, (BR (H 106 .rev 0) (H 1 .id 4))),
  (10, 164, (BR (C 8 1) (H 107 .id 0))),
  (10, 420, (BR (H 108 .id 0) (H 6 .id 0))),
  (10, 356, (BR (H 109 .id 0) (H 1 .id 3))),
  (10, 660, (BR (H 7 .id 0) (H 110 .id 0))),
  (10, 308, (BR (H 109 .rev 0) (H 111 .id 0))),
  (10, 820, (BR (H 112 .id 0) (C 8 1))),
  (10, 692, (BR (C 5 2) (H 110 .flipRev 0))),
  (10, 716, (BR (H 113 .id 0) (H 2 .flipRev 2))),
  (9, 164, (BR (H 114 .id 0) (C 4 2))),
  (9, 420, (BR (H 115 .id 0) (C 7 1))),
  (9, 356, (BR (H 116 .id 0) (H 3 .id 0))),
  (9, 148, (BR (H 114 .rev 0) (H 117 .id 0))),
  (9, 308, (BR (H 118 .id 0) (H 119 .id 0))),
  (9, 180, (BR (H 4 .id 0) (H 120 .id 0))),
  (9, 332, (BR (H 1 .flip 2) (H 119 .flipRev 0))),
  (9, 204, (BR (H 5 .id 0) (H 121 .id 0))),
  (8, 164, (BR (H 122 .id 0) (H 123 .id 0))),
  (8, 100, (BR (H 2 .id 0) (H 124 .id 0))),
  (8, 148, (BR (H 125 .id 0) (H 1 .flipRev 1))),
  (8, 52, (BR (C 6 1) (H 126 .id 0))),
  (8, 180, (BR (H 127 .id 0) (H 123 .flipRev 0)))
]

private theorem certM1Slice2_ok :
    checkSlice [M1_mask] certM1Tbl 90 certM1Slice2 = true := rfl

private def certM1Slice3 : List (ℕ × ℕ × DT) := [
  (8, 76, (BR (H 2 .rev 0) (H 128 .id 0))),
  (8, 204, (BR (H 129 .id 0) (C 6 1))),
  (7, 36, (BR (H 0 .id 0) (H 130 .id 0))),
  (7, 100, (BR (H 131 .id 0) (C 5 1))),
  (7, 20, (BR (C 5 1) (H 132 .id 0))),
  (7, 52, (BR (H 133 .id 0) (H 134 .id 0))),
  (7, 76, (BR (H 135 .id 0) (H 136 .id 0))),
  (7, 44, (BR (H 133 .rev 0) (H 1 .id 0))),
  (6, 36, (BR (H 137 .id 0) (H 138 .id 0))),
  (6, 20, (BR (H 139 .id 0) (C 1 2))),
  (6, 52, (BR (H 140 .id 0) (C 4 1))),
  (6, 12, (BR (C 4 1) (H 141 .id 0))),
  (6, 44, (BR (H 142 .id 0) (H 138 .flipRev 0))),
  (5, 4, (BR (C 3 1) (H 143 .id 0))),
  (5, 20, (BR (H 144 .id 0) (H 145 .id 0))),
  (5, 12, (BR (H 146 .id 0) (H 147 .id 0))),
  (5, 10, (BR (H 144 .rev 0) (C 0 2))),
  (4, 4, (BR (H 148 .id 0) (H 149 .id 0))),
  (4, 12, (BR (H 150 .id 0) (C 2 1))),
  (4, 10, (BR (H 151 .id 0) (H 149 .flipRev 0))),
  (3, 4, (BR (H 152 .id 0) (H 153 .id 0))),
  (3, 2, (BR (H 152 .rev 0) (H 154 .id 0))),
  (2, 0, (BR (C 0 1) (H 155 .id 0))),
  (2, 2, (BR (H 156 .id 0) (H 155 .flipRev 0))),
  (1, 0, (BR (H 157 .id 0) (H 158 .id 0)))
]

private theorem certM1Slice3_ok :
    checkSlice [M1_mask] certM1Tbl 135 certM1Slice3 = true := rfl

theorem certM1_dead_false : DeadAny [M1_mask] [false] := by
  have hall : ∀ i < 160, ∀ len bits, certM1Tbl.get i = some (len, bits) →
      DeadAny [M1_mask] (decodeBits len bits) := by
    apply deadAny_of_idx_lt [M1_mask] certM1Tbl 160
    intro i hi
    by_cases h0 : i < 45
    · exact hstep_of_checkSlice certM1Slice0_ok i (by omega) h0
    by_cases h1 : i < 90
    · exact hstep_of_checkSlice certM1Slice1_ok i (by omega) h1
    by_cases h2 : i < 135
    · exact hstep_of_checkSlice certM1Slice2_ok i (by omega) h2
    · exact hstep_of_checkSlice certM1Slice3_ok i (by omega) hi
  have hget : certM1Tbl.get 159 = some (1, 0) := rfl
  exact hall 159 (by omega) 1 0 hget

theorem M1_not_avoidable2 : ¬ Avoidable2 (maskToDigraph M1_mask) :=
  not_avoidable2_of_deadAny_false certM1_dead_false

end certM1Cert

end XYXAvoid
