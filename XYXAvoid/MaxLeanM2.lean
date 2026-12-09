/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.MaxLeanUnavoidBase

import Mathlib.Tactic

/-!
# Pure-Kernel Unavoidability Certificate for Boundary Digraph `M2`

Pure-kernel verified two-sided factor-learning DAG (233 lemmas).
-/

@[expose] public section

namespace XYXAvoid

section certM2Cert

private abbrev F := false
private abbrev T := true
private abbrev E : BinMap (ℕ × ℕ) := BinMap.empty
private abbrev N := @BinMap.node (ℕ × ℕ)
private abbrev C := DT.cube
private abbrev O := DT.occ
private abbrev H := DT.hit
private abbrev BR := DT.branchR
private abbrev BL := DT.branchL

private def certM2Tbl : BinMap (ℕ × ℕ) :=
  (N (some (8,36)) (N (some (9,164)) (N (some (10,204)) (N (some (11,660)) (N (some (14,10644)) (N (some (18,182884)) (N (some (29,315251044)) (N (some (16,19764)) E E) (N none (N (some (10,332)) E E) E)) (N none (N (some (20,158116)) (N (some (5,12)) E E) E) (N none (N (some (13,3380)) E E) E))) (N none (N (some (41,1814947506596)) (N (some (18,108180)) E E) (N none (N (some (11,1684)) E E) E)) (N none (N (some (23,5400996)) (N (some (8,76)) E E) E) (N none (N (some (14,6500)) E E) E)))) (N none (N (some (16,52532)) (N (some (35,28241111460)) (N (some (16,10660)) E E) (N none (N (some (10,612)) E E) E)) (N none (N (some (22,678244)) (N (some (7,44)) E E) E) (N none (N (some (13,2468)) E E) E))) (N none (N (some (24,6605412)) (N (some (19,207204)) (N (some (2,2)) E E) E) (N none (N (some (12,1428)) E E) E)) (N none (N (some (25,21834148)) (N (some (9,180)) E E) E) (N none (N (some (15,5780)) E E) E))))) (N none (N (some (12,2764)) (N (some (17,42644)) (N (some (31,323824036)) (N (some (16,22884)) E E) (N none (N (some (10,308)) E E) E)) (N none (N (some (21,731492)) (N (some (6,12)) E E) E) (N none (N (some (13,1684)) E E) E))) (N none (N (some (26,13789604)) (N (some (18,158116)) E E) (N none (N (some (12,1204)) E E) E)) (N none (N (some (24,13789604)) (N (some (8,100)) E E) E) (N none (N (some (15,21300)) E E) E)))) (N none (N (some (15,22164)) (N (some (39,165680064932)) (N (some (17,76132)) E E) (N none (N (some (11,820)) E E) E)) (N none (N (some (22,862628)) (N (some (7,100)) E E) E) (N none (N (some (14,3380)) E E) E))) (N none (N (some (20,207204)) (N (some (20,632468)) (N (some (4,10)) E E) E) (N none (N (some (12,2660)) E E) E)) (N none (N (some (27,46815588)) (N (some (9,356)) E E) E) (N none (N (some (15,19044)) E E) E)))))) (N none (N (some (11,1636)) (N (some (13,5524)) (N (some (17,85300)) (N (some (30,315251044)) (N (some (16,38548)) E E) (N none (N (some (10,180)) E E) E)) (N none (N (some (21,632468)) (N (some (5,4)) E E) E) (N none (N (some (13,2452)) E E) E))) (N none (N (some (31,1388992868)) (N (some (18,207204)) E E) (N none (N (some (11,612)) E E) E)) (N none (N (some (24,13261156)) (N (some (8,52)) E E) E) (N none (N (some (14,2660)) E E) E)))) (N none (N (some (16,19044)) (N (some (37,28241111460)) (N (some (17,108180)) E E) (N none (N (some (11,716)) E E) E)) (N none (N (some (22,2411108)) (N (some (7,52)) E E) E) (N none (N (some (14,4916)) E E) E))) (N none (N (some (22,3303844)) (N (some (19,158116)) (N (some (3,2)) E E) E) (N none (N (some (12,1684)) E E) E)) (N none (N (some (26,46815588)) (N (some (9,404)) E E) E) (N none (N (some (15,22884)) E E) E))))) (N none (N (some (12,2868)) (N (some (17,92580)) (N (some (33,2471307684)) (N (some (16,51812)) E E) (N none (N (some (10,660)) E E) E)) (N none (N (some (21,1206692)) (N (some (6,20)) E E) E) (N none (N (some (13,2404)) E E) E))) (N none (N (some (25,21703012)) (N (some (19,108180)) E E) (N none (N (some (12,3380)) E E) E)) (N none (N (some (25,13261156)) (N (some (9,204)) E E) E) (N none (N (some (15,19764)) E E) E)))) (N none (N (some (15,6500)) (N (some (41,715435878820)) (N (some (17,27044)) E E) (N none (N (some (11,1428)) E E) E)) (N none (N (some (23,4925796)) (N (some (8,172)) E E) E) (N none (N (some (14,5780)) E E) E))) (N none (N (some (18,169620)) (N (some (20,731492)) (N (some (4,4)) E E) E) (N none (N (some (13,5300)) E E) E)) (N none (N (some (28,46815588)) (N (some (9,420)) E E) E) (N none (N (some (15,10660)) E E) E))))))) (N none (N (some (10,868)) (N (some (11,1380)) (N (some (14,2468)) (N (some (18,207268)) (N (some (29,323824036)) (N (some (16,42388)) E E) (N none (N (some (10,692)) E E) E)) (N none (N (some (20,862628)) (N (some (5,20)) E E) E) (N none (N (some (13,1428)) E E) E))) (N none (N (some (33,6766274980)) (N (some (18,153956)) E E) (N none (N (some (11,356)) E E) E)) (N none (N (some (23,5056932)) (N (some (8,180)) E E) E) (N none (N (some (14,10596)) E E) E)))) (N none (N (some (16,55652)) (N (some (36,28241111460)) (N (some (17,38548)) E E) (N none (N (some (10,420)) E E) E)) (N none (N (some (22,731492)) (N (some (7,76)) E E) E) (N none (N (some (14,5300)) E E) E))) (N none (N (some (23,2411108)) (N (some (19,313956)) (N (some (2,0)) E E) E) (N none (N (some (12,2452)) E E) E)) (N none (N (some (25,5056932)) (N (some (9,308)) E E) E) (N none (N (some (15,9876)) E E) E))))) (N none (N (some (12,3252)) (N (some (17,88420)) (N (some (32,2471307684)) (N (some (16,10596)) E E) (N none (N (some (10,404)) E E) E)) (N none (N (some (21,313956)) (N (some (6,52)) E E) E) (N none (N (some (13,6500)) E E) E))) (N none (N (some (26,38611364)) (N (some (18,76196)) E E) (N none (N (some (12,820)) E E) E)) (N none (N (some (24,5056932)) (N (some (8,164)) E E) E) (N none (N (some (15,11572)) E E) E)))) (N none (N (some (15,26260)) (N (some (40,715435878820)) (N (some (17,51812)) E E) (N none (N (some (11,1332)) E E) E)) (N none (N (some (23,4872548)) (N (some (7,36)) E E) E) (N none (N (some (14,9620)) E E) E))) (N none (N (some (19,370324)) (N (some (20,678244)) (N (some (4,12)) E E) E) (N none (N (some (12,2468)) E E) E)) (N none (N (some (27,55388580)) (N (some (9,100)) E E) E) (N none (N (some (15,27044)) E E) E)))))) (N none (N (some (11,1444)) (N (some (13,6564)) (N (some (17,42388)) (N (some (30,323824036)) (N (some (16,42644)) E E) (N none (N (some (10,820)) E E) E)) (N none (N (some (21,678244)) (N (some (6,44)) E E) E) (N none (N (some (13,5780)) E E) E))) (N none (N (some (26,13261156)) (N (some (18,51812)) E E) (N none (N (some (11,420)) E E) E)) (N none (N (some (24,4925796)) (N (some (8,148)) E E) E) (N none (N (some (14,10660)) E E) E)))) (N none (N (some (15,26004)) (N (some (38,165680064932)) (N (some (17,22884)) E E) (N none (N (some (11,1204)) E E) E)) (N none (N (some (22,1206692)) (N (some (7,20)) E E) E) (N none (N (some (14,11572)) E E) E))) (N none (N (some (22,2959780)) (N (some (19,338340)) (N (some (3,4)) E E) E) (N none (N (some (12,2404)) E E) E)) (N none (N (some (26,55388580)) (N (some (9,148)) E E) E) (N none (N (some (15,10596)) E E) E))))) (N none (N (some (12,612)) (N (some (16,54068)) (N (some (34,11061242276)) (N (some (16,27044)) E E) (N none (N (some (10,356)) E E) E)) (N none (N (some (21,862628)) (N (some (6,36)) E E) E) (N none (N (some (13,2660)) E E) E))) (N none (N (some (24,4872548)) (N (some (19,153956)) (N (some (1,0)) E E) E) (N none (N (some (12,1332)) E E) E)) (N none (N (some (25,13789604)) (N (some (9,332)) E E) E) (N none (N (some (15,9620)) E E) E)))) (N none (N (some (14,13492)) (N (some (42,715435878820)) (N (some (17,76196)) E E) (N none (N (some (11,404)) E E) E)) (N none (N (some (23,6605412)) (N (some (8,204)) E E) E) (N none (N (some (14,9876)) E E) E))) (N none (N (some (18,76132)) (N (some (20,313956)) (N (some (5,10)) E E) E) (N none (N (some (13,4916)) E E) E)) (N none (N (some (28,55388580)) (N (some (10,716)) E E) E) (N none (N (some (16,44340)) E E) E))))))))

private def certM2Slice0 : List (ℕ × ℕ × DT) := [
  (8, 36, (BR (C 6 1) (C 0 3))),
  (9, 164, (BR (BL (C 0 1) (BR (C 9 1) (BL (C 0 3) (BL (O 0 [F] [F,T] [T,F] [F,T,F] [3,4,3,4,0,7,2,0,5,0,4,0]) (C 0 1))))) (C 4 2))),
  (10, 868, (BR (O 0 [T] [F] [T,F] [F,T] [6,5,6,1,1,0,6,0,2,0,1,0]) (C 8 1))),
  (10, 204, (BR (C 8 1) (BL (C 0 1) (C 0 4)))),
  (11, 1444, (BL (C 0 1) (BL (C 0 3) (BL (O 0 [T] [F] [F,T] [T,F] [8,8,10,4,3,4,9,0,0,0,2,0]) (C 0 1))))),
  (11, 1636, (BR (BL (C 0 1) (BR (H 3 .id 4) (O 0 [F] [F,T] [T] [T,F] [1,2,2,2,9,5,11,0,10,0,3,0]))) (C 9 1))),
  (11, 1380, (BR (C 6 2) (BL (C 0 1) (O 0 [F] [T] [T,F] [F,T] [2,2,1,7,6,9,0,0,3,0,5,0])))),
  (11, 660, (BR (BL (C 0 1) (BR (C 11 1) (BL (C 0 5) (BR (C 1 5) (BL (BR (O 0 [T,F] [F] [F,T] [T,F,F,T] [2,12,10,6,3,6,0,0,0,0,2,0]) (C 15 1)) (C 0 1)))))) (C 6 2))),
  (12, 612, (BR (C 10 1) (BL (C 0 1) (BR (BR (H 0 .id 8) (BR (H 1 .id 8) (BR (O 0 [F] [T,F] [T] [F,T] [2,2,1,0,13,3,13,0,13,0,5,0]) (C 15 1)))) (BR (BL (BL (H 0 .id 0) (BL (H 1 .rev 0) (BL (O 0 [F] [F,T] [T] [T,F] [5,3,3,3,0,9,2,0,1,0,7,0]) (C 0 1)))) (BL (BR (BR (C 17 1) (BR (C 0 7) (H 5 .id 10))) (O 0 [F] [F,T] [T] [T,F] [3,4,4,4,14,0,16,0,15,0,5,0])) (C 0 1))) (C 13 1)))))),
  (12, 2868, (BL (C 0 1) (O 0 [T] [T,F] [F] [F,T] [9,3,3,3,0,6,2,0,1,0,4,0]))),
  (12, 3252, (BR (O 0 [T] [F] [T,F] [F,T] [2,4,2,1,6,0,2,0,7,0,6,0]) (C 10 1))),
  (12, 2764, (BR (C 7 2) (BL (C 0 1) (BR (BL (O 0 [T] [F,T] [F] [T,F] [11,9,8,7,0,3,0,0,0,0,1,0]) (H 3 .flip 0)) (C 12 1))))),
  (13, 6564, (BR (O 0 [F] [T,F] [T] [F,T] [1,1,0,2,5,8,5,0,5,0,6,0]) (C 11 1))),
  (13, 5524, (BR (C 8 2) (BL (C 0 1) (O 0 [F] [T] [T,F] [F,T] [2,4,1,3,8,11,0,0,5,0,7,0])))),
  (14, 2468, (BR (C 12 1) (BL (C 0 1) (BL (C 0 3) (BL (BR (BR (H 0 .id 12) (BR (H 1 .id 12) (BR (BR (BR (C 21 1) (BR (BL (BL (C 0 1) (O 0 [F] [T,F] [T] [F,T] [6,6,5,4,10,0,10,0,10,0,2,0])) (BL (C 0 9) (H 2 .flip 0))) (H 12 .id 12))) (H 4 .id 12)) (C 19 1)))) (BR (O 0 [F] [T,F] [T] [F,T] [4,4,3,2,8,14,8,0,8,0,0,0]) (C 17 1))) (C 0 1)))))),
  (14, 10644, (BR (BL (C 0 1) (BR (BR (C 15 1) (BL (O 0 [T,F] [F] [F,T] [T,F,F,T] [1,6,4,0,2,0,8,0,8,0,1,0]) (BL (BR (O 0 [F,T] [F] [T,F] [T,F,F,T] [6,0,0,3,6,15,7,0,5,0,2,0]) (BR (BL (BL (C 0 1) (BL (BR (BR (C 24 1) (C 0 9)) (O 0 [F] [F,T] [T] [T,F] [6,0,0,0,21,3,8,0,22,0,1,0])) (H 11 .flip 0))) (O 0 [F] [T,F] [T] [F,T] [7,5,4,3,0,8,0,0,0,0,1,0])) (C 19 1))) (C 0 1)))) (C 11 2))) (H 9 .flipRev 3))),
  (14, 13492, (BR (BL (C 0 1) (BR (H 10 .flip 5) (BL (BR (BL (H 4 .id 0) (BR (BR (C 19 1) (BR (BR (H 4 .rev 13) (C 0 8)) (H 10 .id 11))) (BR (C 16 2) (BR (BL (O 0 [T] [T,F] [F,T,F,T] [F] [8,17,1,6,3,3,13,0,0,0,2,0]) (BL (BL (H 10 .flipRev 0) (BL (C 0 8) (H 4 .flip 0))) (C 0 1))) (C 20 1))))) (H 4 .flipRev 8)) (H 10 .rev 0)))) (C 12 1))),
  (15, 6500, (BR (C 13 1) (O 0 [F] [F,T] [T] [T,F] [0,1,1,1,4,10,6,0,5,0,2,0]))),
  (15, 26260, (BR (O 0 [F] [T,F] [T] [F,T] [3,1,0,4,7,10,2,0,7,0,8,0]) (C 13 1))),
  (15, 22164, (O 0 [F] [T,F] [F,T,F,T] [T] [3,0,1,4,4,7,1,0,6,0,9,0])),
  (15, 26004, (BR (BL (C 0 1) (BR (BR (C 16 1) (O 0 [F] [F,T] [T] [T,F] [1,2,4,4,7,13,3,0,8,0,5,0])) (BL (BL (H 1 .id 0) (BL (H 7 .rev 0) (BL (BR (BL (BL (C 0 1) (BL (BR (BR (C 25 1) (C 10 6)) (O 0 [F] [F,T] [T] [T,F,T,F] [8,0,9,0,3,3,5,0,21,0,10,0])) (H 18 .rev 0))) (O 0 [F] [T] [T,F] [F,T] [4,4,6,0,2,0,5,0,10,0,1,0])) (O 0 [F] [T] [T,F] [F,T] [3,3,5,2,1,19,4,0,9,0,0,0])) (C 0 1)))) (BL (O 0 [F] [F,T] [T] [T,F] [3,4,6,6,9,0,5,0,10,0,7,0]) (C 0 1))))) (C 13 1))),
  (16, 19044, (O 0 [F] [T,F] [F,T] [F,T,F] [1,0,0,6,2,6,1,0,8,0,8,0])),
  (16, 55652, (BR (O 0 [T] [F] [T,F] [F,T] [6,5,12,1,1,0,12,0,2,0,1,0]) (C 14 1))),
  (16, 52532, (BR (BL (C 0 1) (BR (BR (C 17 1) (BR (BR (H 5 .rev 11) (BR (H 11 .flip 11) (BR (BL (O 0 [F] [T,F] [T] [F,T] [0,0,2,1,4,13,4,0,4,0,5,0]) (BL (C 0 6) (C 0 1))) (C 21 1)))) (H 3 .flip 11))) (H 9 .id 7))) (C 14 1))),
  (16, 54068, (BR (BL (C 0 1) (BR (BR (C 17 1) (BL (O 0 [F] [T,F] [T] [F,T] [0,0,2,1,4,7,4,0,4,0,5,0]) (BL (BR (BR (H 17 .rev 9) (BR (BR (H 20 .rev 11) (C 20 2)) (H 23 .flipRev 9))) (BR (BR (BR (C 23 1) (BR (BR (H 5 .rev 17) (BR (H 11 .flip 17) (BR (C 0 10) (C 27 1)))) (H 3 .flip 17))) (H 9 .id 13)) (C 21 1))) (C 0 1)))) (O 0 [T] [T,F] [F] [F,T] [15,3,3,3,0,6,2,0,1,0,4,0]))) (C 14 1))),
  (17, 92580, (O 0 [T] [F] [F,T] [T,F] [5,5,13,1,0,1,12,0,6,0,2,0])),
  (17, 88420, (BR (C 12 2) (H 20 .flipRev 3))),
  (17, 42644, (BR (BL (C 0 1) (BR (C 17 1) (BL (BL (H 1 .id 0) (BL (H 7 .rev 0) (O 0 [F] [T] [F,T] [T,F] [2,4,2,1,11,0,2,0,12,0,11,0]))) (BL (BR (BR (H 1 .rev 15) (BR (H 7 .id 14) (BR (BL (BL (C 0 1) (O 0 [F] [T,F] [T] [F,T] [8,6,5,4,12,0,7,0,12,0,2,0])) (BL (BL (BL (C 0 1) (BL (BR (BR (C 30 1) (C 0 11)) (O 0 [T] [F] [F,T] [T,F] [4,4,28,0,2,0,27,0,5,0,1,0])) (H 20 .rev 0))) (H 13 .rev 0)) (H 6 .flip 0))) (C 23 1)))) (BR (O 0 [F] [T,F] [T] [F,T] [6,4,3,2,10,18,5,0,10,0,0,0]) (C 21 1))) (C 0 1))))) (C 12 2))),
  (17, 42388, (BR (H 27 .rev 1) (C 12 2))),
  (17, 85300, (BL (C 0 1) (C 0 6))),
  (18, 207268, (BR (O 0 [F] [T,F] [T] [F,T] [1,1,0,2,5,13,5,0,5,0,6,0]) (C 16 1))),
  (18, 182884, (O 0 [F] [F,T] [T] [T,F] [0,1,1,1,13,4,9,0,14,0,2,0])),
  (18, 76132, (O 0 [F] [T,F] [F,T] [F,T,F] [1,0,0,8,2,8,1,0,10,0,10,0])),
  (18, 169620, (BR (BL (C 0 1) (BR (BR (C 19 1) (BL (BL (H 1 .id 0) (BL (H 7 .rev 0) (BL (BR (BR (H 1 .rev 19) (BR (H 7 .id 18) (BR (BL (BL (C 0 1) (O 0 [T] [F] [T,F] [F,T] [4,3,14,5,5,7,14,0,0,0,5,0])) (BL (BL (BL (C 0 1) (BL (BL (H 4 .id 0) (BL (BL (BL (C 0 1) (C 0 13)) (C 0 2)) (H 16 .flip 0))) (H 10 .rev 0))) (H 19 .rev 0)) (H 4 .flip 0))) (C 27 1)))) (BR (O 0 [F] [T] [T,F] [F,T] [3,3,5,2,1,12,4,0,22,0,0,0]) (C 25 1))) (C 0 1)))) (BL (O 0 [F] [T] [F,T] [T,F] [4,3,6,5,10,12,6,0,0,0,10,0]) (C 0 1)))) (C 15 2))) (H 16 .id 5))),
  (19, 370324, (O 0 [T] [F] [F,T] [T,F] [2,7,15,1,0,3,14,0,8,0,4,0])),
  (20, 207204, (BR (C 18 1) (O 0 [F] [F,T] [T] [T,F] [0,1,1,1,4,15,6,0,5,0,2,0]))),
  (22, 2959780, (O 0 [T] [F] [F,T] [T,F] [5,5,18,1,0,1,17,0,6,0,2,0])),
  (22, 3303844, (BR (O 0 [F] [T,F] [T] [F,T] [1,1,0,2,5,17,5,0,5,0,6,0]) (C 20 1))),
  (23, 2411108, (O 0 [F,T] [F] [T,F] [T,F,F,T] [1,4,4,0,1,17,2,0,9,0,6,0])),
  (24, 6605412, (BL (C 0 1) (BL (H 38 .rev 0) (BL (BR (BR (C 26 1) (BR (BR (H 8 .id 19) (BR (BR (BR (C 31 1) (BR (H 21 .id 19) (BR (BR (BR (C 35 1) (BR (BR (BR (C 38 1) (BR (H 38 .id 19) (BR (BL (BL (C 0 1) (BL (BL (H 8 .id 0) (BL (C 0 16) (H 9 .flip 0))) (H 5 .rev 0))) (O 0 [F] [T,F] [T] [F,T] [5,5,4,3,0,6,0,0,0,0,1,0])) (C 40 1)))) (H 15 .id 26)) (H 11 .flipRev 27))) (H 31 .id 19)) (C 33 1)))) (C 27 2)) (H 9 .flipRev 20))) (H 5 .id 19))) (O 0 [F] [F,T] [T] [T,F] [3,4,4,4,23,0,12,0,24,0,5,0])) (C 0 1))))),
  (24, 4872548, (O 0 [F] [T,F] [F,T] [F,T,F] [1,0,0,14,2,14,1,0,16,0,16,0])),
  (25, 21703012, (BR (H 28 .id 9) (H 10 .flipRev 14))),
  (26, 38611364, (BL (C 0 1) (BL (C 0 3) (BL (BR (BR (H 0 .id 23) (BR (H 1 .id 23) (BR (BR (BR (C 32 1) (BR (BR (H 14 .id 23) (BL (O 0 [F] [F,T] [T,F,F,T] [F,T,T,F,F,T,F] [4,5,0,5,10,19,12,0,6,0,1,0]) (BL (BL (BL (C 0 1) (BR (BR (BR (C 41 1) (BR (BR (H 1 .rev 37) (BR (H 7 .id 36) (BR (BR (BR (C 47 1) (BR (BL (BL (H 14 .id 0) (BL (BL (BL (C 0 1) (BL (H 32 .rev 0) (BL (BL (H 35 .rev 0) (BL (C 0 20) (H 6 .flip 0))) (C 0 1)))) (C 0 2)) (H 10 .flip 0))) (BL (BL (H 17 .rev 0) (BL (O 0 [T,F] [F,T,F] [F,T,F,T,T,F,F,T,F] [T,T,F,F,T,F] [19,13,16,21,23,6,15,0,0,0,9,0]) (H 22 .flip 0))) (C 0 1))) (H 18 .id 36))) (H 36 .id 27)) (C 45 1)))) (H 30 .id 27))) (C 37 2)) (BR (BR (BR (C 42 1) (BR (O 0 [F,T,F] [T,F] [T,T,F,F,T,F] [F,T,F,T,T,F,F,T,F] [17,2,19,15,12,9,5,0,25,0,11,0]) (H 23 .id 30))) (H 25 .id 27)) (C 40 1)))) (H 6 .rev 0)) (H 2 .flip 0)))) (H 12 .id 23))) (H 4 .id 23)) (C 30 1)))) (BR (O 0 [F] [T,F] [T] [F,T] [4,4,3,2,8,25,8,0,8,0,0,0]) (C 28 1))) (C 0 1))))),
  (26, 13789604, (BR (C 24 1) (BL (C 0 1) (BR (BL (C 0 3) (BR (H 14 .id 17) (BL (BR (BR (BR (C 32 1) (BR (BR (H 1 .rev 28) (BR (H 7 .id 27) (BR (BR (BR (C 38 1) (BR (BL (O 0 [F] [F,T] [T,F,F,T] [F,T,T,F,F,T,F] [4,5,0,5,10,14,27,0,21,0,1,0]) (BL (BL (BL (C 0 1) (BR (BR (C 45 1) (H 42 .id 22)) (BR (H 27 .id 31) (O 0 [F] [T,F] [T] [F,T,F,F,T,F,T,T,F,F,T,F,T] [8,2,22,0,3,6,3,0,33,0,8,0])))) (H 6 .rev 0)) (H 2 .flip 0))) (H 18 .id 27))) (H 36 .id 18)) (C 36 1)))) (H 30 .id 18))) (C 28 2)) (BR (BR (BR (C 33 1) (BR (BR (BR (C 36 1) (BR (BR (H 0 .id 33) (BR (H 1 .id 33) (BR (BR (BR (C 42 1) (C 0 15)) (H 4 .id 33)) (C 40 1)))) (H 37 .id 18))) (H 29 .id 21)) (H 23 .id 21))) (H 25 .id 18)) (C 31 1))) (C 0 1)))) (H 12 .id 16))))),
  (26, 13261156, (BR (C 24 1) (O 0 [F] [F,T] [T] [T,F] [0,1,1,1,4,21,6,0,5,0,2,0])))
]

private theorem certM2Slice0_ok :
    checkSlice [M2_mask] certM2Tbl 0 certM2Slice0 = true := rfl

private def certM2Slice1 : List (ℕ × ℕ × DT) := [
  (31, 1388992868, (BR (H 28 .id 15) (H 10 .flipRev 20))),
  (33, 6766274980, (BR (O 0 [F] [T,F] [T] [F,T] [1,1,0,2,5,28,5,0,5,0,6,0]) (C 31 1))),
  (41, 1814947506596, (BR (O 0 [F] [T,F] [T] [F,T,F,F,T,F,T,T,F,F,T,F,T] [1,1,0,2,5,25,5,0,11,0,12,0]) (C 39 1))),
  (42, 715435878820, (BR (C 40 1) (BL (C 0 1) (BR (BL (C 0 3) (BR (H 1 .rev 38) (BL (BR (H 7 .id 38) (BR (BR (BR (C 49 1) (BR (BL (O 0 [F] [F,T] [T,F,F,T] [F,T,T,F,F,T,F] [4,5,0,5,10,25,12,0,6,0,1,0]) (BL (BL (BL (C 0 1) (BR (BR (C 56 1) (H 42 .id 33)) (BR (H 27 .id 42) (BR (BR (BR (C 59 1) (BR (BR (BR (C 62 1) (BR (BR (H 0 .id 59) (BR (H 1 .id 59) (BR (BR (BR (C 68 1) (BR (BR (H 14 .id 59) (BR (BR (BR (C 73 1) (BR (BR (H 1 .rev 69) (C 0 26)) (H 30 .id 59))) (C 69 2)) (H 47 .id 33))) (H 12 .id 59))) (H 4 .id 59)) (C 66 1)))) (H 46 .id 33))) (H 29 .id 47)) (H 23 .id 47))) (H 34 .id 42)) (C 57 1))))) (H 6 .rev 0)) (H 2 .flip 0))) (H 18 .id 38))) (H 36 .id 29)) (C 47 1))) (C 0 1)))) (H 30 .id 27))))),
  (41, 715435878820, (BR (H 48 .id 0) (C 36 2))),
  (40, 715435878820, (BR (H 49 .id 0) (H 47 .id 0))),
  (39, 165680064932, (BR (H 14 .id 26) (H 50 .id 0))),
  (38, 165680064932, (BR (H 51 .id 0) (H 12 .id 26))),
  (37, 28241111460, (BR (C 35 1) (H 52 .id 0))),
  (36, 28241111460, (BR (H 53 .id 0) (H 4 .id 26))),
  (35, 28241111460, (BR (H 54 .id 0) (C 33 1))),
  (34, 11061242276, (BR (H 1 .id 26) (H 55 .id 0))),
  (33, 2471307684, (BR (H 0 .id 26) (H 56 .id 0))),
  (32, 2471307684, (BR (H 57 .id 0) (H 46 .id 0))),
  (31, 323824036, (BR (C 29 1) (H 58 .id 0))),
  (30, 323824036, (BR (H 59 .id 0) (H 29 .id 14))),
  (30, 315251044, (BR (H 59 .rev 0) (H 45 .id 0))),
  (29, 323824036, (BR (H 60 .id 0) (H 23 .id 14))),
  (29, 315251044, (BR (H 61 .id 0) (H 20 .id 15))),
  (28, 55388580, (BR (C 26 1) (H 62 .id 0))),
  (28, 46815588, (BR (C 26 1) (H 63 .id 0))),
  (27, 55388580, (BR (H 64 .id 0) (H 34 .id 9))),
  (27, 46815588, (BR (H 65 .id 0) (H 13 .id 15))),
  (26, 55388580, (BR (H 66 .id 0) (C 24 1))),
  (26, 46815588, (BR (H 67 .id 0) (H 6 .flipRev 16))),
  (25, 5056932, (BR (C 23 1) (H 42 .id 0))),
  (25, 21834148, (BR (H 27 .id 9) (H 68 .id 0))),
  (25, 13789604, (BR (H 43 .id 0) (H 4 .id 15))),
  (25, 13261156, (BR (H 44 .id 0) (H 69 .id 0))),
  (24, 5056932, (BR (H 70 .id 0) (H 71 .id 0))),
  (24, 13789604, (BR (H 72 .id 0) (C 22 1))),
  (24, 4925796, (BR (H 70 .rev 0) (H 41 .id 0))),
  (24, 13261156, (BR (H 73 .id 0) (C 22 1))),
  (23, 5056932, (BR (H 74 .id 0) (H 18 .id 9))),
  (23, 5400996, (BR (H 1 .id 15) (H 75 .id 0))),
  (23, 6605412, (BR (H 39 .id 0) (C 21 1))),
  (23, 4925796, (BR (H 76 .id 0) (H 20 .id 9))),
  (23, 4872548, (BR (H 40 .id 0) (H 77 .id 0))),
  (22, 862628, (BR (C 20 1) (H 78 .id 0))),
  (22, 1206692, (BR (H 0 .id 15) (H 79 .id 0))),
  (22, 2411108, (BR (H 38 .id 0) (H 80 .id 0))),
  (22, 731492, (BR (C 20 1) (H 81 .id 0))),
  (22, 678244, (BR (C 20 1) (H 82 .id 0))),
  (21, 862628, (BR (H 83 .id 0) (H 36 .id 0))),
  (21, 1206692, (BR (H 84 .id 0) (H 37 .id 0)))
]

private theorem certM2Slice1_ok :
    checkSlice [M2_mask] certM2Tbl 45 certM2Slice1 = true := rfl

private def certM2Slice2 : List (ℕ × ℕ × DT) := [
  (21, 313956, (BR (C 19 1) (H 85 .id 0))),
  (21, 731492, (BR (H 86 .id 0) (H 13 .id 9))),
  (21, 678244, (BR (H 87 .id 0) (C 16 2))),
  (21, 632468, (BR (H 87 .rev 0) (H 29 .id 5))),
  (20, 862628, (BR (H 88 .id 0) (C 18 1))),
  (20, 158116, (BR (C 18 1) (H 89 .id 0))),
  (20, 313956, (BR (H 90 .id 0) (H 15 .id 7))),
  (20, 731492, (BR (H 91 .id 0) (H 6 .flipRev 10))),
  (20, 678244, (BR (H 92 .id 0) (H 10 .flipRev 9))),
  (20, 632468, (BR (H 93 .id 0) (H 23 .id 5))),
  (19, 338340, (BR (H 7 .id 9) (H 94 .id 0))),
  (19, 158116, (BR (H 95 .id 0) (H 29 .id 3))),
  (19, 313956, (BR (H 96 .id 0) (H 11 .flipRev 8))),
  (19, 207204, (BR (H 35 .id 0) (H 97 .id 0))),
  (19, 153956, (BR (H 95 .rev 0) (H 98 .id 0))),
  (19, 108180, (BR (C 17 1) (H 99 .id 0))),
  (18, 76196, (BR (H 1 .rev 10) (H 100 .id 0))),
  (18, 158116, (BR (H 101 .id 0) (H 23 .id 3))),
  (18, 51812, (BR (C 16 1) (H 102 .id 0))),
  (18, 207204, (BR (H 103 .id 0) (C 16 1))),
  (18, 153956, (BR (H 104 .id 0) (C 1 6))),
  (18, 108180, (BR (H 105 .id 0) (H 34 .id 0))),
  (17, 76196, (BR (H 106 .id 0) (H 30 .id 0))),
  (17, 27044, (BR (C 15 1) (H 107 .id 0))),
  (17, 51812, (BR (H 108 .id 0) (H 31 .id 0))),
  (17, 76132, (BR (H 32 .id 0) (H 109 .id 0))),
  (17, 22884, (BR (C 15 1) (H 110 .id 0))),
  (17, 108180, (BR (H 111 .id 0) (C 15 1))),
  (17, 38548, (BR (H 4 .rev 7) (H 33 .id 0))),
  (16, 10660, (BR (C 14 1) (H 112 .id 0))),
  (16, 27044, (BR (H 113 .id 0) (H 25 .id 0))),
  (16, 51812, (BR (H 114 .id 0) (C 14 1))),
  (16, 10596, (BR (C 14 1) (H 115 .id 0))),
  (16, 22884, (BR (H 116 .id 0) (H 26 .id 0))),
  (16, 42644, (BR (H 27 .id 0) (H 117 .id 0))),
  (16, 38548, (BR (H 118 .id 0) (H 10 .id 5))),
  (16, 42388, (BR (H 28 .id 0) (H 10 .flipRev 5))),
  (16, 19764, (BR (H 116 .rev 0) (H 29 .id 0))),
  (16, 44340, (BR (C 11 2) (H 117 .flipRev 0))),
  (15, 10660, (BR (H 119 .id 0) (C 10 2))),
  (15, 27044, (BR (H 120 .id 0) (C 13 1))),
  (15, 19044, (BR (H 21 .id 0) (H 121 .id 0))),
  (15, 10596, (BR (H 122 .id 0) (C 10 2))),
  (15, 22884, (BR (H 123 .id 0) (H 22 .id 0))),
  (15, 9876, (BR (H 122 .rev 0) (H 124 .id 0)))
]

private theorem certM2Slice2_ok :
    checkSlice [M2_mask] certM2Tbl 90 certM2Slice2 = true := rfl

private def certM2Slice3 : List (ℕ × ℕ × DT) := [
  (15, 5780, (BR (C 13 1) (H 125 .id 0))),
  (15, 9620, (BR (H 119 .rev 0) (H 126 .id 0))),
  (15, 19764, (BR (H 127 .id 0) (H 23 .id 0))),
  (15, 11572, (BR (H 10 .rev 4) (H 128 .id 0))),
  (15, 21300, (BR (H 11 .flip 4) (H 24 .id 0))),
  (14, 10660, (BR (H 129 .id 0) (H 130 .id 0))),
  (14, 2660, (BR (C 12 1) (H 131 .id 0))),
  (14, 10596, (BR (H 132 .id 0) (H 10 .flipRev 3))),
  (14, 6500, (BR (H 17 .id 0) (H 133 .id 0))),
  (14, 9876, (BR (H 134 .id 0) (H 18 .id 0))),
  (14, 5780, (BR (H 135 .id 0) (H 19 .id 0))),
  (14, 9620, (BR (H 136 .id 0) (H 20 .id 0))),
  (14, 3380, (BR (C 12 1) (H 137 .id 0))),
  (14, 11572, (BR (H 138 .id 0) (H 130 .flipRev 0))),
  (14, 4916, (BR (H 5 .rev 4) (H 139 .id 0))),
  (14, 5300, (BR (H 135 .rev 0) (C 9 2))),
  (13, 2468, (BR (H 14 .id 0) (H 140 .id 0))),
  (13, 2660, (BR (H 141 .id 0) (C 8 2))),
  (13, 2404, (BR (H 14 .rev 0) (H 142 .id 0))),
  (13, 6500, (BR (H 143 .id 0) (C 11 1))),
  (13, 1684, (BR (C 11 1) (H 144 .id 0))),
  (13, 5780, (BR (H 145 .id 0) (H 4 .flipRev 3))),
  (13, 2452, (BR (H 141 .rev 0) (H 15 .id 0))),
  (13, 1428, (BR (C 11 1) (H 146 .id 0))),
  (13, 3380, (BR (H 147 .id 0) (H 148 .id 0))),
  (13, 4916, (BR (H 149 .id 0) (H 3 .flip 4))),
  (13, 5300, (BR (H 150 .id 0) (H 16 .id 0))),
  (12, 2468, (BR (H 151 .id 0) (H 12 .id 0))),
  (12, 2660, (BR (H 152 .id 0) (H 9 .flipRev 1))),
  (12, 2404, (BR (H 153 .id 0) (H 154 .id 0))),
  (12, 1684, (BR (H 155 .id 0) (H 156 .id 0))),
  (12, 2452, (BR (H 157 .id 0) (H 11 .flipRev 1))),
  (12, 1428, (BR (H 158 .id 0) (H 13 .id 0))),
  (12, 1332, (BR (H 158 .rev 0) (C 7 2))),
  (12, 3380, (BR (H 159 .id 0) (C 10 1))),
  (12, 820, (BR (C 10 1) (H 160 .id 0))),
  (12, 1204, (BR (H 4 .rev 2) (H 161 .id 0))),
  (11, 420, (BR (C 9 1) (H 162 .id 0))),
  (11, 612, (BR (H 8 .id 0) (H 163 .id 0))),
  (11, 356, (BR (C 9 1) (H 164 .id 0))),
  (11, 1684, (BR (H 165 .id 0) (C 9 1))),
  (11, 404, (BR (C 9 1) (H 166 .id 0))),
  (11, 1428, (BR (H 167 .id 0) (H 6 .flipRev 1))),
  (11, 1332, (BR (H 168 .id 0) (H 169 .id 0))),
  (11, 820, (BR (H 170 .id 0) (H 9 .id 0)))
]

private theorem certM2Slice3_ok :
    checkSlice [M2_mask] certM2Tbl 135 certM2Slice3 = true := rfl

private def certM2Slice4 : List (ℕ × ℕ × DT) := [
  (11, 1204, (BR (H 171 .id 0) (H 10 .id 0))),
  (11, 716, (BR (H 170 .rev 0) (H 11 .id 0))),
  (10, 420, (BR (H 172 .id 0) (H 4 .id 0))),
  (10, 612, (BR (H 173 .id 0) (H 5 .id 0))),
  (10, 356, (BR (H 174 .id 0) (H 6 .id 0))),
  (10, 660, (BR (H 7 .id 0) (H 175 .id 0))),
  (10, 404, (BR (H 176 .id 0) (H 177 .id 0))),
  (10, 308, (BR (H 174 .rev 0) (H 178 .id 0))),
  (10, 820, (BR (H 179 .id 0) (C 8 1))),
  (10, 180, (BR (C 8 1) (H 180 .id 0))),
  (10, 692, (BR (C 5 2) (H 175 .flipRev 0))),
  (10, 332, (BR (H 176 .rev 0) (C 5 2))),
  (10, 716, (BR (H 181 .id 0) (H 5 .flipRev 0))),
  (9, 420, (BR (H 182 .id 0) (C 7 1))),
  (9, 100, (BR (C 7 1) (H 183 .id 0))),
  (9, 356, (BR (H 184 .id 0) (H 2 .id 0))),
  (9, 148, (BR (H 1 .rev 1) (H 185 .id 0))),
  (9, 404, (BR (H 186 .id 0) (C 7 1))),
  (9, 308, (BR (H 187 .id 0) (H 188 .id 0))),
  (9, 180, (BR (H 189 .id 0) (H 190 .id 0))),
  (9, 332, (BR (H 191 .id 0) (H 188 .flipRev 0))),
  (9, 204, (BR (H 3 .id 0) (H 192 .id 0))),
  (8, 164, (BR (H 1 .id 0) (H 193 .id 0))),
  (8, 100, (BR (H 194 .id 0) (H 195 .id 0))),
  (8, 148, (BR (H 196 .id 0) (H 197 .id 0))),
  (8, 52, (BR (C 6 1) (H 198 .id 0))),
  (8, 180, (BR (H 199 .id 0) (H 193 .flipRev 0))),
  (8, 76, (BR (H 194 .rev 0) (H 200 .id 0))),
  (8, 204, (BR (H 201 .id 0) (C 6 1))),
  (8, 172, (BR (C 3 2) (H 197 .flipRev 0))),
  (7, 36, (BR (H 0 .id 0) (H 202 .id 0))),
  (7, 100, (BR (H 203 .id 0) (C 5 1))),
  (7, 20, (BR (C 5 1) (H 204 .id 0))),
  (7, 52, (BR (H 205 .id 0) (H 206 .id 0))),
  (7, 76, (BR (H 207 .id 0) (H 208 .id 0))),
  (7, 44, (BR (H 205 .rev 0) (H 209 .id 0))),
  (6, 36, (BR (H 210 .id 0) (H 211 .id 0))),
  (6, 20, (BR (H 212 .id 0) (C 1 2))),
  (6, 52, (BR (H 213 .id 0) (C 4 1))),
  (6, 12, (BR (C 4 1) (H 214 .id 0))),
  (6, 44, (BR (H 215 .id 0) (H 211 .flipRev 0))),
  (5, 4, (BR (C 3 1) (H 216 .id 0))),
  (5, 20, (BR (H 217 .id 0) (H 218 .id 0))),
  (5, 12, (BR (H 219 .id 0) (H 220 .id 0))),
  (5, 10, (BR (H 217 .rev 0) (C 0 2)))
]

private theorem certM2Slice4_ok :
    checkSlice [M2_mask] certM2Tbl 180 certM2Slice4 = true := rfl

private def certM2Slice5 : List (ℕ × ℕ × DT) := [
  (4, 4, (BR (H 221 .id 0) (H 222 .id 0))),
  (4, 12, (BR (H 223 .id 0) (C 2 1))),
  (4, 10, (BR (H 224 .id 0) (H 222 .flipRev 0))),
  (3, 4, (BR (H 225 .id 0) (H 226 .id 0))),
  (3, 2, (BR (H 225 .rev 0) (H 227 .id 0))),
  (2, 0, (BR (C 0 1) (H 228 .id 0))),
  (2, 2, (BR (H 229 .id 0) (H 228 .flipRev 0))),
  (1, 0, (BR (H 230 .id 0) (H 231 .id 0)))
]

private theorem certM2Slice5_ok :
    checkSlice [M2_mask] certM2Tbl 225 certM2Slice5 = true := rfl

theorem certM2_dead_false : DeadAny [M2_mask] [false] := by
  have hall : ∀ i < 233, ∀ len bits, certM2Tbl.get i = some (len, bits) →
      DeadAny [M2_mask] (decodeBits len bits) := by
    apply deadAny_of_idx_lt [M2_mask] certM2Tbl 233
    intro i hi
    by_cases h0 : i < 45
    · exact hstep_of_checkSlice certM2Slice0_ok i (by omega) h0
    by_cases h1 : i < 90
    · exact hstep_of_checkSlice certM2Slice1_ok i (by omega) h1
    by_cases h2 : i < 135
    · exact hstep_of_checkSlice certM2Slice2_ok i (by omega) h2
    by_cases h3 : i < 180
    · exact hstep_of_checkSlice certM2Slice3_ok i (by omega) h3
    by_cases h4 : i < 225
    · exact hstep_of_checkSlice certM2Slice4_ok i (by omega) h4
    · exact hstep_of_checkSlice certM2Slice5_ok i (by omega) hi
  have hget : certM2Tbl.get 232 = some (1, 0) := rfl
  exact hall 232 (by omega) 1 0 hget

theorem M2_not_avoidable2 : ¬ Avoidable2 (maskToDigraph M2_mask) :=
  not_avoidable2_of_deadAny_false certM2_dead_false

end certM2Cert

end XYXAvoid
