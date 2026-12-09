/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.MaxLeanUnavoidBase

import Mathlib.Tactic

/-!
# Pure-Kernel Unavoidability Certificate for Boundary Digraph `M3`

Pure-kernel verified two-sided factor-learning DAG (891 lemmas).
-/

@[expose] public section

namespace XYXAvoid

section certM3Cert

private abbrev F := false
private abbrev T := true
private abbrev E : BinMap (ℕ × ℕ) := BinMap.empty
private abbrev N := @BinMap.node (ℕ × ℕ)
private abbrev C := DT.cube
private abbrev O := DT.occ
private abbrev H := DT.hit
private abbrev BR := DT.branchR
private abbrev BL := DT.branchL

private def certM3Tbl : BinMap (ℕ × ℕ) :=
  (N (some (8,36)) (N (some (9,164)) (N (some (10,204)) (N (some (12,3252)) (N (some (15,10660)) (N (some (25,9745046)) (N (some (21,1364788)) (N (some (50,731889485948521)) (N (some (65,14527036356213658406)) (N (some (27,87333476)) E E) (N none (N (some (15,5732)) E E) E)) (N none (N (some (36,27065096804)) E E) (N none (N (some (21,733796)) E E) E))) (N none (N (some (32,2993265252)) (N (some (31,644455012)) E E) (N none (N (some (18,209508)) E E) E)) (N none (N (some (44,10609864514148)) (N (some (11,1636)) E E) E) (N none (N (some (24,6658404)) E E) E)))) (N none (N (some (24,4925844)) (N (some (36,19757584996)) (N (some (29,308910692)) E E) (N none (N (some (17,22932)) E E) E)) (N none (N (some (40,714259864164)) (N (some (8,52)) E E) E) (N none (N (some (22,2410916)) E E) E))) (N none (N (some (52,3701287494166121)) (N (some (33,2590298724)) E E) (N none (N (some (20,207252)) E E) E)) (N none (N (some (48,169653798490724)) (N (some (13,6564)) E E) E) (N none (N (some (25,6607460)) E E) E))))) (N none (N (some (18,76180)) (N (some (34,11160164659)) (N (some (40,357126740580)) (N (some (28,40475236)) E E) (N none (N (some (16,38548)) E E) E)) (N none (N (some (38,164504050276)) (N (some (5,4)) E E) E) (N none (N (some (22,2464100)) E E) E))) (N none (N (some (29,374969956)) (N (some (32,1295293028)) E E) (N none (N (some (19,301668)) E E) E)) (N none (N (some (46,10609864514148)) (N (some (12,2468)) E E) E) (N none (N (some (24,10799524)) E E) E)))) (N none (N (some (23,5400996)) (N (some (43,5714077764902)) (N (some (30,643405412)) E E) (N none (N (some (17,39332)) E E) E)) (N none (N (some (42,1813771491940)) (N (some (10,180)) E E) E) (N none (N (some (23,4928100)) E E) E))) (N none (N (some (27,105683364)) (N (some (34,2570373540)) E E) (N none (N (some (20,215460)) E E) E)) (N none (N (some (51,1295553692750436)) (N (some (14,12900)) E E) E) (N none (N (some (26,38589028)) E E) E)))))) (N none (N (some (15,11572)) (N (some (28,106534089)) (N (some (42,1814247459993)) (N (some (64,2781312323197029670)) (N (some (27,20236708)) E E) (N none (N (some (16,54068)) E E) E)) (N none (N (some (37,27065096804)) (N (some (3,2)) E E) E) (N none (N (some (21,1264036)) E E) E))) (N none (N (some (46,40463534077082)) (N (some (31,1295149476)) E E) (N none (N (some (19,416148)) E E) E)) (N none (N (some (45,10609864514148)) (N (some (12,1332)) E E) E) (N none (N (some (24,4928100)) E E) E)))) (N none (N (some (24,11692452)) (N (some (44,10528200477990)) (N (some (29,221407652)) E E) (N none (N (some (17,104036)) E E) E)) (N none (N (some (41,1813771491940)) (N (some (9,404)) E E) E) (N none (N (some (23,6658404)) E E) E))) (N none (N (some (27,105697892)) (N (some (34,6791834004)) E E) (N none (N (some (20,307812)) E E) E)) (N none (N (some (49,168451187722660)) (N (some (14,6548)) E E) E) (N none (N (some (26,13265300)) E E) E))))) (N none (N (some (18,78436)) (N (some (26,53635492)) (N (some (44,2857448413517)) (N (some (28,221407652)) E E) (N none (N (some (16,12900)) E E) E)) (N none (N (some (39,164504050276)) (N (some (7,52)) E E) E) (N none (N (some (22,733796)) E E) E))) (N none (N (some (28,215165332)) (N (some (32,1765067172)) E E) (N none (N (some (19,215460)) E E) E)) (N none (N (some (47,80978608691812)) (N (some (13,5780)) E E) E) (N none (N (some (25,5871204)) E E) E)))) (N none (N (some (22,2725476)) (N (some (57,29724630385478054)) (N (some (30,441227684)) E E) (N none (N (some (18,207252)) E E) E)) (N none (N (some (43,1813771491940)) (N (some (11,716)) E E) E) (N none (N (some (23,2410916)) E E) E))) (N none (N (some (50,731505192704613)) (N (some (35,19770167908)) E E) (N none (N (some (21,366948)) E E) E)) (N none (N (some (83,7977047259928959849483558)) (N (some (15,9620)) E E) E) (N none (N (some (26,20138404)) E E) E))))))) (N none (N (some (14,2868)) (N (some (17,92580)) (N (some (21,1362532)) (N (some (26,55351908)) (N (some (48,80978608691812)) (N (some (27,27578980)) E E) (N none (N (some (15,21092)) E E) E)) (N none (N (some (36,44244822436)) E E) (N none (N (some (21,1350052)) E E) E))) (N none (N (some (38,178884136102)) (N (some (31,374125156)) E E) (N none (N (some (18,51620)) E E) E)) (N none (N (some (44,7259789879716)) (N (some (12,1204)) E E) E) (N none (N (some (24,5020260)) E E) E)))) (N none (N (some (24,13408868)) (N (some (44,5305520246054)) (N (some (29,442815076)) E E) (N none (N (some (17,42644)) E E) E)) (N none (N (some (40,662720113060)) (N (some (9,204)) E E) E) (N none (N (some (23,2517396)) E E) E))) (N none (N (some (60,172494848377918246)) (N (some (33,2570373540)) E E) (N none (N (some (20,825956)) E E) E)) (N none (N (some (48,115674629491108)) (N (some (14,4916)) E E) E) (N none (N (some (25,20081060)) E E) E))))) (N none (N (some (18,170340)) (N (some (34,2577714470)) (N (some (52,1463229429140646)) (N (some (28,174379620)) E E) (N none (N (some (16,38500)) E E) E)) (N none (N (some (38,112964299172)) (N (some (6,20)) E E) E) (N none (N (some (22,825956)) E E) E))) (N none (N (some (37,80742016201)) (N (some (32,2577715812)) E E) (N none (N (some (19,316004)) E E) E)) (N none (N (some (46,42444161968548)) (N (some (13,3380)) E E) E) (N none (N (some (25,13265300)) E E) E)))) (N none (N (some (23,6605220)) (N (some (33,2496342420)) (N (some (30,422877796)) E E) (N none (N (some (18,54068)) E E) E)) (N none (N (some (42,2861743368612)) (N (some (10,660)) E E) E) (N none (N (some (23,5020068)) E E) E))) (N none (N (some (42,2857442159014)) (N (some (35,6791834004)) E E) (N none (N (some (21,420244)) E E) E)) (N none (N (some (51,1857301047986596)) (N (some (14,2468)) E E) E) (N none (N (some (26,20224420)) E E) E)))))) (N none (N (some (15,26260)) (N (some (19,154004)) (N (some (42,903714393241)) (N (some (44,5304929065572)) (N (some (28,80423316)) E E) (N none (N (some (16,42388)) E E) E)) (N none (N (some (37,112964299172)) (N (some (4,4)) E E) E) (N none (N (some (22,2517396)) E E) E))) (N none (N (some (46,42414036897062)) (N (some (32,2496342420)) E E) (N none (N (some (19,153956)) E E) E)) (N none (N (some (45,7259789879716)) (N (some (12,2404)) E E) E) (N none (N (some (24,5020068)) E E) E)))) (N none (N (some (23,6707604)) (N (some (35,23971178900)) (N (some (29,154356132)) E E) (N none (N (some (17,51812)) E E) E)) (N none (N (some (41,662720113060)) (N (some (9,420)) E E) E) (N none (N (some (23,5020260)) E E) E))) (N none (N (some (59,473764619063038758)) (N (some (34,2590298724)) E E) (N none (N (some (20,825764)) E E) E)) (N none (N (some (50,443329113004452)) (N (some (14,6500)) E E) E) (N none (N (some (26,39425636)) E E) E))))) (N none (N (some (17,85300)) (N (some (25,22648420)) (N (some (36,47889095268)) (N (some (29,348858772)) E E) (N none (N (some (16,51620)) E E) E)) (N none (N (some (39,112964299172)) (N (some (8,172)) E E) E) (N none (N (some (22,3447204)) E E) E))) (N none (N (some (28,161794468)) (N (some (33,4939422308)) E E) (N none (N (some (20,416148)) E E) E)) (N none (N (some (47,42444161968548)) (N (some (13,5732)) E E) E) (N none (N (some (25,20224612)) E E) E)))) (N none (N (some (22,2922916)) (N (some (41,879166329638)) (N (some (30,422791588)) E E) (N none (N (some (18,105060)) E E) E)) (N none (N (some (43,7259789879716)) (N (some (11,1428)) E E) E) (N none (N (some (24,10906004)) E E) E))) (N none (N (some (26,46766692)) (N (some (35,19750242724)) E E) (N none (N (some (21,825956)) E E) E)) (N none (N (some (75,5692636422786262912294)) (N (some (15,5780)) E E) E) (N none (N (some (27,40212836)) E E) E)))))))) (N none (N (some (11,1380)) (N (some (22,3515813)) (N (some (17,92564)) (N (some (21,1468820)) (N (some (50,679061790470757)) (N (some (57,43459954590143270)) (N (some (27,105689700)) E E) (N none (N (some (15,19044)) E E) E)) (N none (N (some (36,54117323364)) E E) (N none (N (some (21,316004)) E E) E))) (N none (N (some (30,885680532)) (N (some (31,1295293028)) E E) (N none (N (some (18,39332)) E E) E)) (N none (N (some (44,11324111508068)) (N (some (11,420)) E E) E) (N none (N (some (24,6920804)) E E) E)))) (N none (N (some (24,14259812)) (N (some (36,54109981092)) (N (some (29,422877796)) E E) (N none (N (some (17,76180)) E E) E)) (N none (N (some (40,328995230308)) (N (some (8,100)) E E) E) (N none (N (some (23,5034804)) E E) E))) (N none (N (some (52,2591315448145097)) (N (some (33,2588711332)) E E) (N none (N (some (20,628324)) E E) E)) (N none (N (some (48,161854136293796)) (N (some (14,5300)) E E) E) (N none (N (some (25,5020068)) E E) E))))) (N none (N (some (26,38982294)) (N (some (42,2633660445285)) (N (some (36,41151048084)) (N (some (28,154442340)) E E) (N none (N (some (16,22884)) E E) E)) (N none (N (some (38,54117323364)) (N (some (6,12)) E E) E) (N none (N (some (22,2726500)) E E) E))) (N none (N (some (29,154442340)) (N (some (32,2521608804)) E E) (N none (N (some (19,307812)) E E) E)) (N none (N (some (46,28916297552484)) (N (some (13,2868)) E E) E) (N none (N (some (25,10901908)) E E) E)))) (N none (N (some (39,453736876454)) (N (some (34,2573513316)) (N (some (30,845781604)) E E) (N none (N (some (17,51620)) E E) E)) (N none (N (some (42,2528018485860)) (N (some (10,308)) E E) E) (N none (N (some (23,6607460)) E E) E))) (N none (N (some (26,10906004)) (N (some (34,2570275236)) E E) (N none (N (some (21,681364)) E E) E)) (N none (N (some (59,165676219489373478)) (N (some (14,6564)) E E) E) (N none (N (some (26,27578980)) E E) E)))))) (N none (N (some (23,5073318)) (N (some (19,419220)) (N (some (50,221664953706089)) (N (some (80,695611053587836678917414)) (N (some (27,20138404)) E E) (N none (N (some (16,19764)) E E) E)) (N none (N (some (37,54117323364)) (N (some (4,10)) E E) E) (N none (N (some (22,840500)) E E) E))) (N none (N (some (30,691227044)) (N (some (31,1765067172)) E E) (N none (N (some (19,158100)) E E) E)) (N none (N (some (45,28916297552484)) (N (some (12,2452)) E E) E) (N none (N (some (24,6607460)) E E) E)))) (N none (N (some (31,1298569638)) (N (some (60,227037282436436585)) (N (some (29,154454436)) E E) (N none (N (some (17,105060)) E E) E)) (N none (N (some (41,328995230308)) (N (some (9,356)) E E) E) (N none (N (some (23,6920804)) E E) E))) (N none (N (some (43,7048886915878)) (N (some (34,9885227620)) E E) (N none (N (some (20,840292)) E E) E)) (N none (N (some (50,169653798490724)) (N (some (14,5780)) E E) E) (N none (N (some (26,13838740)) E E) E))))) (N none (N (some (18,170404)) (N (some (25,21812020)) (N (some (60,455753781631100499)) (N (some (28,154356132)) E E) (N none (N (some (16,39332)) E E) E)) (N none (N (some (39,328995230308)) (N (some (7,100)) E E) E) (N none (N (some (22,2413156)) E E) E))) (N none (N (some (28,40161892)) (N (some (33,6791309716)) E E) (N none (N (some (20,316212)) E E) E)) (N none (N (some (47,28916297552484)) (N (some (13,6500)) E E) E) (N none (N (some (25,13212260)) E E) E)))) (N none (N (some (22,2929252)) (N (some (65,14530417329127499417)) (N (some (30,422889892)) E E) (N none (N (some (18,104804)) E E) E)) (N none (N (some (43,2528018485860)) (N (some (11,820)) E E) E) (N none (N (some (24,5034804)) E E) E))) (N none (N (some (50,679037772142925)) (N (some (35,19768580516)) E E) (N none (N (some (21,628324)) E E) E)) (N none (N (some (59,86493789955968294)) (N (some (15,27028)) E E) E) (N none (N (some (27,80423316)) E E) E))))))) (N none (N (some (14,13924)) (N (some (16,55652)) (N (some (21,1364580)) (N (some (42,2858943328873)) (N (some (48,42444161968548)) (N (some (27,20224420)) E E) (N none (N (some (15,27044)) E E) E)) (N none (N (some (36,19750144420)) (N (some (2,2)) E E) E) (N none (N (some (21,1362340)) E E) E))) (N none (N (some (30,691313060)) (N (some (31,430232164)) E E) (N none (N (some (19,316212)) E E) E)) (N none (N (some (44,10121513224612)) (N (some (12,820)) E E) E) (N none (N (some (24,6605412)) E E) E)))) (N none (N (some (24,13316708)) (N (some (60,331688381201665318)) (N (some (29,441227684)) E E) (N none (N (some (17,104804)) E E) E)) (N none (N (some (40,225908574628)) (N (some (9,180)) E E) E) (N none (N (some (23,4925844)) E E) E))) (N none (N (some (27,107321700)) (N (some (33,2570275236)) E E) (N none (N (some (20,313956)) E E) E)) (N none (N (some (49,169653785907812)) (N (some (14,3380)) E E) E) (N none (N (some (25,27576740)) E E) E))))) (N none (N (some (18,170596)) (N (some (42,3614656221801)) (N (some (52,2926018585506506)) (N (some (28,172792228)) E E) (N none (N (some (16,51812)) E E) E)) (N none (N (some (38,225908574628)) (N (some (7,44)) E E) E) (N none (N (some (22,2411108)) E E) E))) (N none (N (some (29,422877604)) (N (some (32,1295149476)) E E) (N none (N (some (19,158116)) E E) E)) (N none (N (some (46,45305885313444)) (N (some (13,6548)) E E) E) (N none (N (some (25,13838740)) E E) E)))) (N none (N (some (22,3352980)) (N (some (41,453442851622)) (N (some (30,442815076)) E E) (N none (N (some (18,154004)) E E) E)) (N none (N (some (42,1325420202404)) (N (some (10,612)) E E) E) (N none (N (some (23,3303844)) E E) E))) (N none (N (some (50,365752596353833)) (N (some (35,27065096804)) E E) (N none (N (some (21,731540)) E E) E)) (N none (N (some (67,84826646591025073446)) (N (some (15,19764)) E E) E) (N none (N (some (26,20236708)) E E) E)))))) (N none (N (some (15,23140)) (N (some (19,367204)) (N (some (26,53779044)) (N (some (50,673804830592294)) (N (some (28,106534500)) E E) (N none (N (some (16,27028)) E E) E)) (N none (N (some (37,88469621156)) (N (some (5,12)) E E) E) (N none (N (some (22,731540)) E E) E))) (N none (N (some (54,10358664723733068)) (N (some (32,644455012)) E E) (N none (N (some (19,104036)) E E) E)) (N none (N (some (45,10121513224612)) (N (some (12,2660)) E E) E) (N none (N (some (24,3303844)) E E) E)))) (N none (N (some (23,2726500)) (N (some (35,9885227620)) (N (some (30,348858772)) E E) (N none (N (some (17,78436)) E E) E)) (N none (N (some (41,1325420202404)) (N (some (10,332)) E E) E) (N none (N (some (23,6605412)) E E) E))) (N none (N (some (27,38589028)) (N (some (34,2588711332)) E E) (N none (N (some (20,158116)) E E) E)) (N none (N (some (50,678624582912420)) (N (some (14,6756)) E E) E) (N none (N (some (26,20224612)) E E) E))))) (N none (N (some (17,42388)) (N (some (25,21797284)) (N (some (44,10122325971750)) (N (some (29,106534500)) E E) (N none (N (some (17,54068)) E E) E)) (N none (N (some (39,225908574628)) (N (some (8,76)) E E) E) (N none (N (some (22,1206692)) E E) E))) (N none (N (some (36,39537161369)) (N (some (33,2570361444)) E E) (N none (N (some (20,682388)) E E) E)) (N none (N (some (47,115674629491108)) (N (some (13,2660)) E E) E) (N none (N (some (25,5026404)) E E) E)))) (N none (N (some (22,1264036)) (N (some (33,6883678628)) (N (some (31,349383060)) E E) (N none (N (some (18,51812)) E E) E)) (N none (N (some (43,1325420202404)) (N (some (11,1684)) E E) E) (N none (N (some (24,13314452)) E E) E))) (N none (N (some (34,7085019942)) (N (some (35,19750144420)) E E) (N none (N (some (21,313956)) E E) E)) (N none (N (some (49,365944742976100)) (N (some (15,22884)) E E) E) (N none (N (some (27,107584100)) E E) E))))))))) (N none (N (some (10,868)) (N (some (11,660)) (N (some (14,13492)) (N (some (17,88468)) (N (some (21,1464724)) (N (some (50,168939532527209)) (N (some (73,5696124211058755556134)) (N (some (27,20224612)) E E) (N none (N (some (15,6756)) E E) E)) (N none (N (some (36,54129906276)) E E) (N none (N (some (21,840292)) E E) E))) (N none (N (some (32,3442633124)) (N (some (31,845781604)) E E) (N none (N (some (18,53860)) E E) E)) (N none (N (some (44,11324124090980)) (N (some (11,612)) E E) E) (N none (N (some (24,5871204)) E E) E)))) (N none (N (some (24,5450132)) (N (some (36,54128318884)) (N (some (29,221551204)) E E) (N none (N (some (17,27028)) E E) E)) (N none (N (some (40,329007813220)) (N (some (8,148)) E E) E) (N none (N (some (22,3361188)) E E) E))) (N none (N (some (44,14510164437298)) (N (some (33,2577715812)) E E) (N none (N (some (20,366948)) E E) E)) (N none (N (some (48,169653785907812)) (N (some (13,2468)) E E) E) (N none (N (some (25,27578980)) E E) E))))) (N none (N (some (18,169620)) (N (some (34,11160164658)) (N (some (38,219687787108)) (N (some (28,221551204)) E E) (N none (N (some (16,42644)) E E) E)) (N none (N (some (38,54129906276)) (N (some (6,44)) E E) E) (N none (N (some (22,1676900)) E E) E))) (N none (N (some (29,376019556)) (N (some (32,2570361444)) E E) (N none (N (some (19,313956)) E E) E)) (N none (N (some (46,28916310135396)) (N (some (13,5300)) E E) E) (N none (N (some (24,3361188)) E E) E)))) (N none (N (some (31,1294375501)) (N (some (34,4939422308)) (N (some (30,644455012)) E E) (N none (N (some (17,27044)) E E) E)) (N none (N (some (42,2528031068772)) (N (some (10,820)) E E) E) (N none (N (some (23,5034596)) E E) E))) (N none (N (some (27,87333284)) (N (some (34,10355001764)) E E) (N none (N (some (21,840500)) E E) E)) (N none (N (some (51,443329113004452)) (N (some (14,4708)) E E) E) (N none (N (some (26,40161892)) E E) E)))))) (N none (N (some (23,2976166)) (N (some (20,838052)) (N (some (42,3463514901657)) (N (some (72,1423180605998832504102)) (N (some (27,27576740)) E E) (N none (N (some (16,21300)) E E) E)) (N none (N (some (37,54129906276)) (N (some (3,4)) E E) E) (N none (N (some (22,2937652)) E E) E))) (N none (N (some (46,40463534077081)) (N (some (31,422889892)) E E) (N none (N (some (19,420244)) E E) E)) (N none (N (some (45,28916310135396)) (N (some (12,1428)) E E) E) (N none (N (some (24,5034596)) E E) E)))) (N none (N (some (23,2937652)) (N (some (52,679031270165798)) (N (some (29,422889892)) E E) (N none (N (some (17,38500)) E E) E)) (N none (N (some (41,329007813220)) (N (some (9,148)) E E) E) (N none (N (some (23,5871204)) E E) E))) (N none (N (some (35,9875072201)) (N (some (34,13529356900)) E E) (N none (N (some (20,733796)) E E) E)) (N none (N (some (49,115674629491108)) (N (some (14,10644)) E E) E) (N none (N (some (26,13314452)) E E) E))))) (N none (N (some (26,43594329)) (N (some (26,53791140)) (N (some (52,1780288209496486)) (N (some (28,154454436)) E E) (N none (N (some (16,53860)) E E) E)) (N none (N (some (39,329007813220)) (N (some (7,20)) E E) E) (N none (N (some (22,840292)) E E) E))) (N none (N (some (36,20622514509)) (N (some (32,2570275236)) E E) (N none (N (some (20,840500)) E E) E)) (N none (N (some (47,28916310135396)) (N (some (13,1684)) E E) E) (N none (N (some (25,6920804)) E E) E)))) (N none (N (some (22,2923108)) (N (some (65,11071652815306958489)) (N (some (30,221407652)) E E) (N none (N (some (18,153956)) E E) E)) (N none (N (some (43,2528031068772)) (N (some (11,1204)) E E) E) (N none (N (some (23,3361188)) E E) E))) (N none (N (some (42,1813872167525)) (N (some (35,19757584996)) E E) (N none (N (some (21,1676900)) E E) E)) (N none (N (some (51,1804524489755044)) (N (some (15,22932)) E E) E) (N none (N (some (27,80374164)) E E) E))))))) (N none (N (some (14,10596)) (N (some (16,52532)) (N (some (29,212226854)) (N (some (34,6885266214)) (N (some (56,46886803351352521)) (N (some (27,38574500)) E E) (N none (N (some (15,6564)) E E) E)) (N none (N (some (36,19750242724)) (N (some (1,0)) E E) E) (N none (N (some (21,1206692)) E E) E))) (N none (N (some (30,308910692)) (N (some (31,442815076)) E E) (N none (N (some (18,215460)) E E) E)) (N none (N (some (44,10121513322916)) (N (some (12,2868)) E E) E) (N none (N (some (24,3447396)) E E) E)))) (N none (N (some (24,13415012)) (N (some (52,2925608403619110)) (N (some (29,430232164)) E E) (N none (N (some (17,22884)) E E) E)) (N none (N (some (40,225908672932)) (N (some (9,332)) E E) E) (N none (N (some (23,4876692)) E E) E))) (N none (N (some (44,10112117926194)) (N (some (33,1765067172)) E E) (N none (N (some (20,301668)) E E) E)) (N none (N (some (49,169653798490724)) (N (some (14,11572)) E E) E) (N none (N (some (25,20236708)) E E) E))))) (N none (N (some (18,169572)) (N (some (42,865877152361)) (N (some (44,11429760099634)) (N (some (28,161796708)) E E) (N none (N (some (16,39524)) E E) E)) (N none (N (some (38,225908672932)) (N (some (6,36)) E E) E) (N none (N (some (22,3447396)) E E) E))) (N none (N (some (45,21083081559193)) (N (some (32,2588711332)) E E) (N none (N (some (19,301476)) E E) E)) (N none (N (some (46,27713699367332)) (N (some (13,1428)) E E) E) (N none (N (some (25,13314452)) E E) E)))) (N none (N (some (31,858148134)) (N (some (33,5140748900)) (N (some (30,374125156)) E E) (N none (N (some (18,157076)) E E) E)) (N none (N (some (42,1325420300708)) (N (some (10,356)) E E) E) (N none (N (some (23,3447204)) E E) E))) (N none (N (some (50,928702549775145)) (N (some (35,13529356900)) E E) (N none (N (some (21,682388)) E E) E)) (N none (N (some (59,86916002421820710)) (N (some (15,21300)) E E) E) (N none (N (some (26,20081060)) E E) E)))))) (N none (N (some (15,22116)) (N (some (19,366180)) (N (some (26,21797476)) (N (some (42,662720113060)) (N (some (28,80947604)) E E) (N none (N (some (16,22932)) E E) E)) (N none (N (some (37,88469719460)) (N (some (5,10)) E E) E) (N none (N (some (22,682388)) E E) E))) (N none (N (some (54,10358664723733069)) (N (some (32,2496866708)) E E) (N none (N (some (19,366948)) E E) E)) (N none (N (some (45,27713699367332)) (N (some (12,1636)) E E) E) (N none (N (some (24,3447204)) E E) E)))) (N none (N (some (31,751514265)) (N (some (43,3490304314534)) (N (some (30,348809620)) E E) (N none (N (some (17,45668)) E E) E)) (N none (N (some (41,1325420300708)) (N (some (10,716)) E E) E) (N none (N (some (23,3447396)) E E) E))) (N none (N (some (43,2650840404774)) (N (some (34,2577715812)) E E) (N none (N (some (20,301476)) E E) E)) (N none (N (some (50,731401141143972)) (N (some (14,5732)) E E) E) (N none (N (some (26,40475236)) E E) E))))) (N none (N (some (17,91540)) (N (some (25,23382628)) (N (some (36,28340165220)) (N (some (29,349383060)) E E) (N none (N (some (16,18852)) E E) E)) (N none (N (some (39,225908672932)) (N (some (8,204)) E E) E) (N none (N (some (22,3303844)) E E) E))) (N none (N (some (36,20621708582)) (N (some (33,1295293028)) E E) (N none (N (some (20,420244)) E E) E)) (N none (N (some (47,27713699367332)) (N (some (13,6756)) E E) E) (N none (N (some (25,6605412)) E E) E)))) (N none (N (some (22,1362340)) (N (some (41,1317642062998)) (N (some (31,348858772)) E E) (N none (N (some (18,39524)) E E) E)) (N none (N (some (43,1325420300708)) (N (some (11,404)) E E) E) (N none (N (some (24,13265300)) E E) E))) (N none (N (some (26,13212260)) (N (some (35,10355001764)) E E) (N none (N (some (21,1350244)) E E) E)) (N none (N (some (83,7750373668329004413373734)) (N (some (15,9876)) E E) E) (N none (N (some (27,106534500)) E E) E)))))))) (N none (N (some (11,1444)) (N (some (22,2467237)) (N (some (17,88420)) (N (some (21,1415524)) (N (some (34,2790052646)) (N (some (49,84469766265444)) (N (some (27,40161892)) E E) (N none (N (some (15,12900)) E E) E)) (N none (N (some (36,19768580516)) E E) (N none (N (some (21,825764)) E E) E))) (N none (N (some (38,110164659366)) (N (some (31,422877796)) E E) (N none (N (some (18,158116)) E E) E)) (N none (N (some (44,3524461894052)) (N (some (12,2764)) E E) E) (N none (N (some (24,13212260)) E E) E)))) (N none (N (some (24,4823652)) (N (some (36,44714740132)) (N (some (29,374125156)) E E) (N none (N (some (17,38548)) E E) E)) (N none (N (some (40,225927010724)) (N (some (8,164)) E E) E) (N none (N (some (23,2513300)) E E) E))) (N none (N (some (60,748955600681341734)) (N (some (33,1295149476)) E E) (N none (N (some (20,629348)) E E) E)) (N none (N (some (48,168451187722660)) (N (some (14,11060)) E E) E) (N none (N (some (25,20224420)) E E) E))))) (N none (N (some (34,7066167657)) (N (some (26,53778852)) (N (some (44,3077987454118)) (N (some (28,105689700)) E E) (N none (N (some (16,39268)) E E) E)) (N none (N (some (38,225927010724)) (N (some (6,52)) E E) E) (N none (N (some (22,629348)) E E) E))) (N none (N (some (29,105689700)) (N (some (32,2590298724)) E E) (N none (N (some (19,209508)) E E) E)) (N none (N (some (46,21116647938468)) (N (some (13,4916)) E E) E) (N none (N (some (25,10906004)) E E) E)))) (N none (N (some (39,316297922982)) (N (some (34,11160308132)) (N (some (30,221551204)) E E) (N none (N (some (17,84388)) E E) E)) (N none (N (some (42,3524461894052)) (N (some (10,404)) E E) E) (N none (N (some (23,2413156)) E E) E))) (N none (N (some (34,10287795366)) (N (some (35,6791309716)) E E) (N none (N (some (21,416148)) E E) E)) (N none (N (some (67,84905406808092626214)) (N (some (14,10660)) E E) E) (N none (N (some (26,38574500)) E E) E)))))) (N none (N (some (15,22164)) (N (some (27,78851238)) (N (some (34,2590298918)) (N (some (45,10121513322916)) (N (some (28,80374164)) E E) (N none (N (some (16,26004)) E E) E)) (N none (N (some (37,88488057252)) (N (some (4,12)) E E) E) (N none (N (some (22,2513300)) E E) E))) (N none (N (some (38,82839227686)) (N (some (31,422791588)) E E) (N none (N (some (19,207252)) E E) E)) (N none (N (some (45,21116647938468)) (N (some (12,1684)) E E) E) (N none (N (some (24,10801764)) E E) E)))) (N none (N (some (39,220547410331)) (N (some (60,947613222815715945)) (N (some (29,422791588)) E E) (N none (N (some (17,39524)) E E) E)) (N none (N (some (41,1325438638500)) (N (some (9,100)) E E) E) (N none (N (some (23,4823652)) E E) E))) (N none (N (some (51,886658189136678)) (N (some (34,11160296036)) E E) (N none (N (some (20,316004)) E E) E)) (N none (N (some (50,169653785907812)) (N (some (14,9876)) E E) E) (N none (N (some (26,40212836)) E E) E))))) (N none (N (some (18,182692)) (N (some (25,23435620)) (N (some (68,243453703211272975001)) (N (some (29,348809620)) E E) (N none (N (some (16,27044)) E E) E)) (N none (N (some (39,225927010724)) (N (some (7,36)) E E) E) (N none (N (some (22,825764)) E E) E))) (N none (N (some (28,87189924)) (N (some (33,6791834004)) E E) (N none (N (some (20,681364)) E E) E)) (N none (N (some (47,21116647938468)) (N (some (13,2404)) E E) E) (N none (N (some (25,21797476)) E E) E)))) (N none (N (some (30,844719305)) (N (some (33,6816576100)) (N (some (30,691325348)) E E) (N none (N (some (18,104036)) E E) E)) (N none (N (some (43,3524461894052)) (N (some (11,1332)) E E) E) (N none (N (some (24,10901908)) E E) E))) (N none (N (some (26,46819732)) (N (some (35,9885084068)) E E) (N none (N (some (21,629348)) E E) E)) (N none (N (some (67,84826224378559221030)) (N (some (15,10644)) E E) E) (N none (N (some (27,80947604)) E E) E))))))) (N none (N (some (13,5524)) (N (some (16,19044)) (N (some (20,838244)) (N (some (42,659920073321)) (N (some (56,43123749755768102)) (N (some (27,87189924)) E E) (N none (N (some (15,18852)) E E) E)) (N none (N (some (37,82248833636)) (N (some (2,0)) E E) E) (N none (N (some (21,313764)) E E) E))) (N none (N (some (38,220278869286)) (N (some (31,441227684)) E E) (N none (N (some (19,157076)) E E) E)) (N none (N (some (45,14101022087780)) (N (some (12,3380)) E E) E) (N none (N (some (24,5026404)) E E) E)))) (N none (N (some (24,13408676)) (N (some (36,10355001764)) (N (some (29,154442148)) E E) (N none (N (some (17,39268)) E E) E)) (N none (N (some (41,906882554468)) (N (some (9,308)) E E) E) (N none (N (some (23,5450132)) E E) E))) (N none (N (some (27,38580836)) (N (some (34,6791309716)) E E) (N none (N (some (20,832100)) E E) E)) (N none (N (some (49,443329113004452)) (N (some (14,9620)) E E) E) (N none (N (some (25,20138404)) E E) E))))) (N none (N (some (18,182884)) (N (some (42,1315980915865)) (N (some (36,41151572372)) (N (some (28,154442148)) E E) (N none (N (some (16,45668)) E E) E)) (N none (N (some (39,357126740580)) (N (some (7,76)) E E) E) (N none (N (some (22,832100)) E E) E))) (N none (N (some (28,214591892)) (N (some (32,2570373540)) E E) (N none (N (some (19,313764)) E E) E)) (N none (N (some (47,84469766265444)) (N (some (13,2452)) E E) E) (N none (N (some (25,6658404)) E E) E)))) (N none (N (some (30,630803622)) (N (some (49,112808201892457)) (N (some (30,430232164)) E E) (N none (N (some (18,158100)) E E) E)) (N none (N (some (43,5304929065572)) (N (some (10,420)) E E) E) (N none (N (some (23,3459492)) E E) E))) (N none (N (some (42,2857442159002)) (N (some (35,28340165220)) E E) (N none (N (some (21,1255828)) E E) E)) (N none (N (some (75,5692636844998728764710)) (N (some (15,26004)) E E) E) (N none (N (some (26,27576740)) E E) E)))))) (N none (N (some (15,22948)) (N (some (18,185140)) (N (some (26,40159844)) (N (some (42,3524443556260)) (N (some (28,107584100)) E E) (N none (N (some (16,10644)) E E) E)) (N none (N (some (38,82248833636)) (N (some (5,20)) E E) E) (N none (N (some (22,1255828)) E E) E))) (N none (N (some (62,1389811616168096921)) (N (some (32,845781604)) E E) (N none (N (some (19,105060)) E E) E)) (N none (N (some (46,14101022087780)) (N (some (12,612)) E E) E) (N none (N (some (24,3459492)) E E) E)))) (N none (N (some (23,2411108)) (N (some (35,27064953252)) (N (some (30,349383060)) E E) (N none (N (some (17,53860)) E E) E)) (N none (N (some (42,906882554468)) (N (some (10,692)) E E) E) (N none (N (some (23,5026404)) E E) E))) (N none (N (some (35,5177451721)) (N (some (34,9885084068)) E E) (N none (N (some (20,313764)) E E) E)) (N none (N (some (51,1295553705333348)) (N (some (14,2660)) E E) E) (N none (N (some (26,38580836)) E E) E))))) (N none (N (some (25,26522262)) (N (some (24,4876692)) (N (some (36,19770167908)) (N (some (29,107584100)) E E) (N none (N (some (17,26004)) E E) E)) (N none (N (some (40,906882554468)) (N (some (8,180)) E E) E) (N none (N (some (22,3459492)) E E) E))) (N none (N (some (44,5264099615949)) (N (some (33,2521608804)) E E) (N none (N (some (20,731540)) E E) E)) (N none (N (some (48,84469766265444)) (N (some (13,4708)) E E) E) (N none (N (some (25,5034596)) E E) E)))) (N none (N (some (30,647646502)) (N (some (41,329947335974)) (N (some (31,643405412)) E E) (N none (N (some (18,45668)) E E) E)) (N none (N (some (44,14101022087780)) (N (some (11,356)) E E) E) (N none (N (some (24,13838740)) E E) E))) (N none (N (some (42,2639680195737)) (N (some (36,13529356900)) E E) (N none (N (some (21,832100)) E E) E)) (N none (N (some (57,115517548628071206)) (N (some (15,6500)) E E) E) (N none (N (some (27,40475236)) E E) E))))))))))

private def certM3Slice0 : List (ℕ × ℕ × DT) := [
  (8, 36, (BR (C 6 1) (C 0 3))),
  (9, 164, (BR (BL (C 0 1) (BR (C 9 1) (BL (C 0 3) (BL (BR (O 0 [F] [F,T] [T,F] [F,T,F] [3,4,3,4,0,7,2,0,5,0,0,7]) (BR (O 0 [F] [T,F] [F,T] [F,T,F] [4,3,3,2,10,5,4,0,7,0,0,4]) (C 13 1))) (C 0 1))))) (C 4 2))),
  (10, 868, (BR (BL (C 0 1) (O 0 [T] [T,F] [F] [F,T] [6,7,7,7,0,3,2,0,1,0,0,2])) (C 8 1))),
  (10, 204, (BR (C 8 1) (BL (C 0 1) (C 0 4)))),
  (11, 1444, (BL (C 0 1) (BL (C 0 3) (BL (O 0 [T] [F,T] [F] [T,F] [8,8,10,9,4,0,4,0,4,0,0,2]) (C 0 1))))),
  (11, 1380, (BR (C 6 2) (BL (C 0 1) (BR (O 0 [T] [T,F] [F] [F,T] [6,7,9,9,0,3,2,0,1,0,0,2]) (C 11 1))))),
  (11, 660, (BR (BL (C 0 1) (BR (C 11 1) (BL (C 0 5) (BR (C 1 5) (BL (BR (O 0 [T,F] [F,T] [F] [T,F,F,T] [12,2,10,0,6,0,6,0,6,0,0,2]) (C 15 1)) (C 0 1)))))) (C 6 2))),
  (12, 3252, (BR (BL (C 0 1) (O 0 [F] [T,F] [T] [F,T] [7,2,1,0,3,8,3,0,3,0,0,4])) (C 10 1))),
  (13, 5524, (BR (C 8 2) (BL (C 0 1) (BR (O 0 [T] [T,F] [F] [F,T] [8,3,11,11,0,5,2,0,1,0,0,4]) (C 13 1))))),
  (14, 13924, (O 0 [T] [F] [F,T] [T,F] [10,10,9,1,0,1,8,0,4,0,0,2])),
  (14, 10596, (BR (BL (C 0 1) (BR (BR (C 15 1) (O 0 [F] [T,F] [F,T] [F,T,F] [2,1,1,0,3,9,2,0,11,0,0,8])) (C 11 2))) (H 7 .flipRev 3))),
  (14, 2868, (O 0 [T] [F] [T,F] [F,T] [2,8,2,1,10,0,2,0,5,0,0,3])),
  (22, 2467237, (BR (BR (H 4 .rev 13) (C 0 8)) (H 7 .id 11))),
  (22, 3515813, (BR (BL (BL (O 0 [T] [T,F] [F] [F,T,F,T] [9,2,18,7,4,4,1,0,0,0,0,1]) (C 0 2)) (BL (BL (H 7 .flipRev 0) (BL (C 0 8) (H 4 .flip 0))) (C 0 1))) (C 20 1))),
  (14, 13492, (BR (BL (C 0 1) (BR (H 7 .flip 5) (BL (BR (BL (H 4 .id 0) (BR (BR (C 19 1) (H 12 .id 0)) (BR (C 16 2) (H 13 .id 0)))) (H 4 .flipRev 8)) (H 7 .rev 0)))) (C 12 1))),
  (15, 10660, (BR (BL (C 0 1) (BR (C 15 1) (BL (C 0 3) (BL (BR (O 0 [F] [F,T] [T,F] [F,T,F] [3,4,3,4,0,13,2,0,11,0,0,13]) (BR (O 0 [F] [T,F] [F,T] [T,F,F,T] [4,3,4,2,16,14,4,0,9,0,0,5]) (C 19 1))) (C 0 1))))) (C 10 2))),
  (15, 22948, (O 0 [T] [T,F] [F] [F,T] [11,5,5,5,2,8,1,0,0,0,0,1])),
  (15, 23140, (O 0 [T] [T,F] [F] [F,T] [11,9,9,9,6,2,1,0,0,0,0,1])),
  (15, 22116, (BR (C 10 2) (O 0 [T] [F] [F,T] [T,F] [10,12,9,1,0,1,8,0,4,0,0,2]))),
  (15, 26260, (BR (BL (C 0 1) (BR (BR (C 16 1) (BR (BL (BL (H 1 .id 0) (BL (H 6 .rev 0) (O 0 [F] [T] [F,T] [T,F] [2,4,2,1,11,0,2,0,12,0,0,14]))) (BL (O 0 [F] [T] [F,T] [T,F,F,T] [4,3,6,5,10,12,6,0,0,0,0,7]) (C 0 1))) (H 3 .flip 10))) (O 0 [T] [T,F] [F] [F,T] [14,3,8,8,0,11,2,0,1,0,0,4]))) (C 13 1))),
  (15, 22164, (BR (C 10 2) (O 0 [T] [T,F] [F] [F,T,F,T] [9,2,10,7,4,4,1,0,0,0,0,1]))),
  (23, 5073318, (BL (O 0 [T] [F] [F,T] [F,T,T,F] [6,6,12,5,4,0,13,0,5,0,0,1]) (BL (C 0 6) (O 0 [T] [F,T] [T,F] [T,F,T] [1,0,0,14,2,14,1,0,16,0,0,13])))),
  (23, 2976166, (BR (BR (C 22 1) (O 0 [F] [F,T] [T] [T,F] [3,4,20,20,12,0,5,0,13,0,0,5])) (H 6 .flip 13))),
  (15, 11572, (BR (H 7 .rev 4) (BL (C 0 1) (BR (C 12 2) (BR (BL (O 0 [T] [F,T] [F] [T,F] [4,4,12,11,0,5,0,0,0,0,0,1]) (BL (BR (BR (C 20 1) (H 21 .id 0)) (BR (H 22 .id 0) (H 1 .flipRev 14))) (C 0 1))) (C 16 1)))))),
  (16, 19044, (O 0 [F] [F,T] [T,F] [F,T,F] [0,1,0,1,4,8,6,0,6,0,0,8])),
  (16, 55652, (BR (BL (C 0 1) (O 0 [T] [T,F] [F] [F,T] [6,7,13,13,0,3,2,0,1,0,0,2])) (C 14 1))),
  (16, 52532, (BR (BL (C 0 1) (BR (BR (C 17 1) (BR (BL (O 0 [F] [T] [F,T] [T,F,F,T] [0,2,0,4,4,12,0,0,5,0,0,1]) (BL (C 0 6) (C 0 1))) (H 3 .flip 11))) (BL (O 0 [T] [T,F] [F] [F,T] [16,4,4,4,1,13,0,0,2,0,0,0]) (BL (C 0 6) (C 0 1))))) (C 14 1))),
  (17, 92580, (O 0 [T] [F,T] [F] [T,F] [5,5,13,12,1,6,1,0,1,0,0,2])),
  (17, 88420, (BR (C 12 2) (BL (C 0 1) (BR (O 0 [T] [T,F] [F] [F,T] [6,7,15,15,0,3,2,0,1,0,0,2]) (C 17 1))))),
  (17, 92564, (O 0 [T] [T,F] [F] [F,T] [13,2,11,11,8,4,1,0,0,0,0,3])),
  (17, 88468, (BR (C 12 2) (O 0 [T] [F] [F,T] [T,F] [2,14,11,1,0,3,10,0,6,0,0,4]))),
  (25, 9745046, (BR (H 1 .rev 17) (BR (H 6 .id 16) (BR (O 0 [T] [T,F] [F] [F,T] [1,2,23,23,4,9,3,0,5,0,0,3]) (C 25 1))))),
  (25, 26522262, (BR (BL (BL (C 0 1) (BL (BL (H 10 .id 0) (BL (BL (BL (C 0 1) (C 0 11)) (C 0 2)) (H 23 .flip 0))) (H 19 .rev 0))) (O 0 [F] [T,F] [T] [F,T] [4,4,6,5,0,10,0,0,0,0,0,1])) (C 23 1))),
  (17, 42388, (BR (BL (C 0 1) (BR (C 17 1) (BL (BL (H 1 .id 0) (BL (H 6 .rev 0) (BL (BR (H 31 .id 0) (H 32 .id 0)) (C 0 1)))) (BL (O 0 [F] [F,T] [T,F] [T,F,F,T] [3,6,12,6,0,0,2,0,5,0,0,7]) (C 0 1))))) (C 12 2))),
  (17, 91540, (BR (BL (C 0 1) (BR (BR (C 18 1) (C 3 6)) (BR (C 15 2) (O 0 [T] [F] [F,T] [T,F,T,F] [3,17,14,2,1,2,7,0,7,0,0,3])))) (H 28 .flipRev 1)))
]

private theorem certM3Slice0_ok :
    checkSlice [M3_mask] certM3Tbl 0 certM3Slice0 = true := rfl

private def certM3Slice1 : List (ℕ × ℕ × DT) := [
  (17, 85300, (BL (C 0 1) (C 0 6))),
  (18, 182692, (O 0 [T] [T,F] [F] [F,T] [14,5,5,5,2,11,1,0,0,0,0,1])),
  (18, 170404, (O 0 [F] [T] [F,T] [T,F,F,T] [1,0,1,5,5,7,1,0,10,0,0,2])),
  (26, 43594329, (BR (BR (BR (C 26 1) (BR (H 24 .id 14) (BR (O 0 [F] [F,T] [T,F] [T,F,F,T] [7,5,5,5,11,18,6,0,23,0,0,0]) (C 28 1)))) (C 22 2)) (O 0 [T] [F,T] [F] [T,F] [23,4,3,2,5,11,5,0,5,0,0,6]))),
  (18, 78436, (BL (C 0 1) (BR (BR (C 18 1) (C 0 7)) (BL (BL (H 0 .id 0) (BL (H 1 .rev 0) (BL (BL (BL (C 0 1) (H 38 .id 0)) (H 4 .rev 0)) (C 0 1)))) (BL (C 0 7) (C 0 1)))))),
  (18, 182884, (BR (BL (C 0 1) (BR (BR (C 19 1) (BL (O 0 [F] [F,T] [T,F] [T,F,F,T] [2,0,0,0,6,6,1,0,11,0,0,13]) (BL (BR (O 0 [F] [F,T] [T,F] [T,F,F,T] [3,4,19,4,0,7,2,0,12,0,0,14]) (BR (O 0 [T,F] [F] [F,T,T,F] [F,T,F] [2,14,9,4,6,3,16,0,0,0,0,4]) (C 23 1))) (C 0 1)))) (H 8 .id 8))) (H 5 .flipRev 8))),
  (18, 170596, (BR (BL (C 0 1) (BR (BR (C 19 1) (BL (BL (H 0 .id 0) (BL (H 1 .rev 0) (O 0 [F] [T] [T,F] [F,T] [2,2,4,1,0,13,3,0,6,0,0,8]))) (BL (O 0 [F,T] [F] [F,T,T,F] [F,T,F] [4,11,17,3,6,3,7,0,0,0,0,4]) (C 0 1)))) (C 15 2))) (H 26 .flipRev 3))),
  (18, 169572, (BR (BR (H 19 .rev 5) (C 14 2)) (H 7 .flipRev 7))),
  (18, 170340, (BR (BL (C 0 1) (BR (BR (C 19 1) (BL (O 0 [F] [F,T] [T,F] [T,F,F,T] [2,0,0,0,12,12,1,0,8,0,0,4]) (BL (O 0 [T,F] [F] [F,T,T,F] [F,T,F] [2,5,15,4,12,3,7,0,0,0,0,10]) (C 0 1)))) (C 15 2))) (H 11 .flip 5))),
  (34, 7066167657, (BL (BL (H 4 .id 0) (BL (BL (BL (C 0 1) (C 0 13)) (C 0 2)) (H 14 .flip 0))) (H 7 .rev 0))),
  (26, 38982294, (BR (BR (H 1 .rev 19) (BR (H 6 .id 18) (BR (BL (BL (C 0 1) (O 0 [T] [T,F] [F] [F,T] [3,4,14,14,6,0,5,0,7,0,0,5])) (BL (BL (BL (C 0 1) (H 44 .id 0)) (H 20 .rev 0)) (H 4 .flip 0))) (C 27 1)))) (BR (O 0 [F] [T,F] [T] [F,T] [3,3,5,4,12,22,2,0,12,0,0,0]) (C 25 1)))),
  (18, 169620, (BR (BL (C 0 1) (BR (BR (C 19 1) (BL (BL (H 1 .id 0) (BL (H 6 .rev 0) (BL (H 45 .id 0) (C 0 1)))) (BL (O 0 [F] [F,T] [T] [T,F] [3,4,6,6,11,0,5,0,12,0,0,10]) (C 0 1)))) (C 15 2))) (H 14 .id 5))),
  (18, 76180, (O 0 [F,T] [T,F] [F] [T,F,F,T] [6,3,6,4,8,2,0,0,12,0,0,8])),
  (18, 185140, (O 0 [T] [F] [F,T] [F,T,T,F] [2,2,12,1,0,6,13,0,1,0,0,7])),
  (19, 367204, (O 0 [T] [T,F] [F] [F,T] [15,9,9,9,6,2,1,0,0,0,0,1])),
  (19, 366180, (BL (C 0 1) (BR (BR (H 26 .rev 6) (BR (C 17 2) (O 0 [T] [F,T] [F] [T,F] [19,11,10,9,2,5,2,0,2,0,0,0]))) (O 0 [T] [F,T] [F] [T,F] [17,11,10,9,2,5,2,0,2,0,0,0])))),
  (19, 154004, (O 0 [F] [T] [T,F] [T,F,F,T] [1,3,13,2,11,7,14,0,2,0,0,8])),
  (27, 78851238, (BR (H 48 .flip 10) (BR (O 0 [T,F] [F] [F,T,T,F] [T,F,F,T,T,F] [2,7,5,6,14,12,9,0,9,0,0,13]) (C 26 1)))),
  (19, 419220, (BR (BL (C 0 1) (BR (H 3 .id 12) (BR (BL (O 0 [F] [T] [T,F] [T,F,F,T] [0,0,0,4,9,15,1,0,4,0,0,6]) (BL (BR (BR (C 24 1) (H 52 .id 0)) (BR (C 21 2) (O 0 [T] [F,T] [F] [T,F] [23,5,10,9,6,0,4,0,6,0,0,2]))) (C 0 1))) (H 50 .flipRev 4)))) (C 17 1))),
  (20, 838052, (BR (BL (C 0 1) (BR (H 3 .id 13) (O 0 [T] [T,F] [F] [F,T] [19,6,6,6,0,12,2,0,1,0,0,2]))) (C 18 1))),
  (28, 106534089, (BL (O 0 [F] [T] [T,F] [T,F,F,T] [0,0,0,11,20,16,1,0,11,0,0,17]) (BL (O 0 [F] [T,F] [F,T,T,F,F,T] [F,T,F] [4,6,3,2,14,9,0,0,7,0,0,4]) (C 0 1)))),
  (20, 838244, (BR (BL (C 0 1) (BR (H 3 .id 13) (BR (BR (BR (C 23 1) (BR (H 51 .id 8) (BR (H 55 .id 0) (C 25 1)))) (H 30 .id 8)) (H 18 .flipRev 9)))) (C 18 1))),
  (21, 1364580, (BR (H 15 .id 7) (BL (C 0 1) (BR (BR (BR (C 23 1) (BR (BR (BR (C 26 1) (O 0 [F] [T] [F,T] [F,T,T,F,F,T,F] [2,1,4,13,13,13,2,0,18,0,0,5])) (H 35 .id 11)) (H 26 .id 11))) (H 27 .id 8)) (C 21 1))))),
  (29, 212226854, (BR (BR (C 28 1) (C 4 9)) (BR (BR (BR (C 30 1) (BL (BL (C 0 1) (O 0 [F] [T,F] [T,F,F,T,T,F] [F,T,F] [6,6,5,4,23,11,0,0,7,0,0,13])) (O 0 [F] [T,F] [T] [F,T] [5,5,4,3,0,6,0,0,0,0,0,26]))) (H 8 .id 19)) (H 5 .flipRev 20)))),
  (21, 1362532, (BL (C 0 1) (BR (BR (BR (C 22 1) (BR (H 47 .id 8) (BR (BL (O 0 [T,F] [F,T] [F] [T,F,F,T] [4,1,11,6,0,6,0,0,0,0,0,8]) (BL (H 58 .id 0) (C 0 1))) (C 24 1)))) (C 18 2)) (BR (BR (BR (C 23 1) (BL (O 0 [F] [T,F] [F,T] [T,F,F,T] [0,2,0,1,4,11,0,0,6,0,0,17]) (BL (O 0 [F,T] [F] [F,T,T,F] [F,T,F] [4,20,11,3,6,3,16,0,0,0,0,4]) (C 0 1)))) (H 29 .id 8)) (C 21 1))))),
  (21, 1415524, (BR (C 16 2) (O 0 [T] [F] [F,T] [T,F] [6,18,5,1,0,1,4,0,10,0,0,2]))),
  (21, 1468820, (O 0 [T] [T,F] [F] [F,T] [17,2,11,11,8,4,1,0,0,0,0,3])),
  (21, 1464724, (BR (BL (C 0 1) (BR (H 26 .rev 8) (BR (C 19 2) (H 53 .flipRev 6)))) (H 60 .flipRev 1))),
  (21, 1364788, (BR (BR (H 53 .rev 4) (C 17 2)) (H 26 .flipRev 6))),
  (30, 647646502, (BR (BR (BR (C 30 1) (BL (O 0 [F] [T] [F,T] [F,T,T,F,F,T,F] [5,4,0,9,9,18,5,0,8,0,0,1]) (BL (C 0 9) (H 2 .flip 0)))) (H 35 .id 15)) (H 26 .id 15))),
  (22, 1264036, (BL (C 0 1) (BL (C 0 3) (BL (BR (BR (C 24 1) (C 0 9)) (BR (H 15 .id 12) (BR (BR (BR (C 27 1) (H 64 .id 0)) (H 27 .id 12)) (C 25 1)))) (C 0 1))))),
  (22, 1362340, (BR (BL (C 0 1) (BR (C 22 1) (BL (C 0 3) (BR (H 24 .id 11) (BL (BR (O 0 [F] [T,F] [F,T] [T,F,F,T] [4,3,4,2,14,21,4,0,16,0,0,5]) (C 26 1)) (C 0 1)))))) (C 17 2))),
  (22, 2922916, (O 0 [T] [T,F] [F] [F,T] [18,5,5,5,2,8,1,0,0,0,0,1])),
  (30, 844719305, (BR (O 0 [F] [T] [T,F] [F,T,F,F,T,T,F] [2,2,1,14,13,14,0,0,7,0,0,15]) (C 28 1))),
  (22, 2929252, (BR (BL (C 0 1) (BR (BR (C 23 1) (BR (BR (BR (C 26 1) (BR (C 21 3) (H 68 .id 0))) (H 23 .flip 13)) (C 9 6))) (H 28 .id 8))) (H 25 .id 7)))
]

private theorem certM3Slice1_ok :
    checkSlice [M3_mask] certM3Tbl 35 certM3Slice1 = true := rfl

private def certM3Slice2 : List (ℕ × ℕ × DT) := [
  (22, 2923108, (O 0 [T] [T,F] [F] [F,T] [18,9,9,9,6,2,1,0,0,0,0,1])),
  (22, 2725476, (BR (BL (C 0 1) (BR (BR (C 23 1) (BL (O 0 [F] [T] [T,F] [T,F,F,T] [0,0,0,12,11,7,1,0,12,0,0,8]) (BL (O 0 [T,F] [F] [F,T,T,F] [F,T,F] [2,9,19,4,6,3,11,0,0,0,0,14]) (C 0 1)))) (C 19 2))) (H 11 .flip 9))),
  (30, 630803622, (BR (H 51 .id 12) (BR (BR (BR (C 31 1) (BL (BL (C 0 1) (BL (C 0 9) (BL (O 0 [F] [F,T] [T,F] [T,F,F,T,T,F,F,T] [7,10,10,10,0,0,6,0,18,0,0,20]) (C 0 1)))) (O 0 [F] [T,F] [T] [F,T] [7,5,4,3,0,8,0,0,0,0,0,23]))) (H 62 .id 12)) (C 29 1)))),
  (22, 3352980, (BR (BL (C 0 1) (BR (H 3 .id 15) (BL (H 47 .rev 0) (BR (BL (BR (BR (C 27 1) (H 72 .id 0)) (H 30 .id 12)) (C 0 1)) (H 18 .flipRev 12))))) (C 20 1))),
  (31, 858148134, (BR (H 3 .id 22) (O 0 [T] [T,F] [F] [F,T] [28,8,8,8,2,14,4,0,3,0,0,4]))),
  (23, 6605220, (BR (BL (C 0 1) (BL (C 0 3) (BL (BR (BR (C 26 1) (BR (H 39 .id 12) (BR (H 74 .id 0) (C 28 1)))) (O 0 [T] [T,F] [F] [F,T] [24,8,8,8,2,14,4,0,3,0,0,4])) (C 0 1)))) (C 21 1))),
  (39, 316297922982, (BL (BL (C 0 1) (O 0 [T,F,F] [T] [T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F] [0,10,25,3,3,3,4,0,13,0,0,4])) (BL (BL (BL (C 0 1) (BL (BL (BL (C 0 1) (BL (C 0 3) (C 0 15))) (H 23 .flipRev 0)) (C 0 6))) (H 28 .rev 0)) (H 25 .flip 0)))),
  (39, 453736876454, (BR (BR (BR (C 39 1) (BR (BR (BR (C 42 1) (C 0 15)) (H 35 .id 27)) (H 26 .id 27))) (H 27 .id 24)) (C 37 1))),
  (31, 1294375501, (BL (BL (BL (C 0 1) (BR (BL (BL (H 65 .id 0) (H 10 .rev 0)) (BL (BR (BR (C 36 1) (H 76 .id 0)) (BR (H 15 .id 24) (H 77 .id 0))) (C 0 1))) (O 0 [F] [T] [F,T] [T,F,F,T] [2,1,8,3,3,29,8,0,13,0,0,0]))) (H 5 .rev 0)) (H 2 .flip 0))),
  (23, 5400996, (BR (H 1 .id 15) (BL (C 0 1) (BR (BL (C 0 3) (BR (BL (BR (C 27 1) (BL (O 0 [F] [T] [F,T] [F,T,T,F,F,T,F] [5,4,0,9,9,9,5,0,14,0,0,1]) (H 78 .id 0))) (C 0 1)) (H 4 .id 17))) (C 23 1))))),
  (23, 2411108, (O 0 [F,T] [T,F] [F] [T,F,F,T] [4,1,4,2,6,9,0,0,17,0,0,6])),
  (23, 2726500, (BR (BL (C 0 1) (BR (C 23 1) (BL (O 0 [F] [T] [F,T] [T,F,F,T] [0,2,0,11,11,13,0,0,6,0,0,8]) (BL (O 0 [F,T] [F] [F,T,T,F] [F,T,F] [4,11,21,3,6,3,7,0,0,0,0,4]) (C 0 1))))) (C 18 2))),
  (31, 751514265, (BR (BR (C 30 1) (BR (H 48 .flip 16) (BR (BL (BL (H 56 .id 0) (BR (BR (C 36 1) (C 9 10)) (BR (H 63 .flip 18) (O 0 [T] [F,T] [F] [T,F] [35,0,18,17,1,4,1,0,1,0,0,6])))) (BL (BL (H 3 .id 0) (O 0 [F] [T,F] [T] [F,T] [11,9,8,7,0,3,0,0,0,0,0,18])) (C 0 1))) (C 32 1)))) (BR (C 27 2) (O 0 [T] [F,T] [F] [T,F] [29,7,16,15,8,2,6,0,8,0,0,4])))),
  (23, 6707604, (BR (BL (C 0 1) (BR (H 3 .id 16) (BL (O 0 [F] [T] [T,F] [T,F,F,T] [0,0,0,4,13,9,1,0,4,0,0,10]) (BL (BR (BL (BL (C 0 1) (H 82 .id 0)) (O 0 [F] [T,F] [T] [F,T] [7,5,4,3,0,8,0,0,0,0,0,14])) (O 0 [T] [F,T] [F] [T,F] [25,5,14,13,6,0,4,0,6,0,0,2])) (C 0 1))))) (C 21 1))),
  (39, 220547410331, (BL (O 0 [F,T,T] [F] [F,T,F,T,T,F] [F,T,T,F] [3,27,0,6,10,6,21,0,11,0,0,7]) (C 0 1))),
  (31, 1298569638, (BL (BL (C 0 1) (BR (BR (H 5 .rev 24) (O 0 [F,T] [T] [T,F,F,T] [F,T,T,F,F,T] [22,2,25,7,9,7,4,0,4,0,0,8])) (BR (BL (O 0 [T] [F,T] [F] [T,F] [8,8,24,23,0,3,0,0,0,0,0,5]) (BL (BL (H 3 .id 0) (BL (C 0 10) (H 84 .id 0))) (C 0 1))) (C 32 1)))) (BL (H 63 .flipRev 0) (BL (BR (BR (H 5 .rev 25) (O 0 [F,T] [T] [T,F,F,T] [F,T,T,F,F,T] [0,3,26,2,10,8,5,0,5,0,0,9])) (BR (BL (BL (C 0 1) (O 0 [F,T] [T] [T,F,F,T] [T,F,T] [2,5,25,4,12,3,7,0,0,0,0,20])) (O 0 [T] [F] [F,T] [F,T,T,F] [0,0,0,8,7,13,1,0,8,0,0,4])) (C 33 1))) (C 0 1))))),
  (23, 2937652, (BR (H 11 .id 10) (BL (C 0 1) (BR (C 20 2) (BL (H 48 .flipRev 0) (BR (BL (BR (BR (C 28 1) (H 85 .id 0)) (O 0 [T] [F] [F,T] [F,T,T,F] [5,5,24,4,3,9,20,0,4,0,0,0])) (C 0 1)) (C 25 1))))))),
  (24, 11692452, (O 0 [T] [T,F] [F] [F,T] [20,5,5,5,2,17,1,0,0,0,0,1])),
  (24, 13408676, (BR (BL (C 0 1) (BR (H 3 .id 17) (O 0 [T] [T,F] [F] [F,T] [23,6,6,6,0,9,2,0,1,0,0,2]))) (C 22 1))),
  (24, 13316708, (BR (BL (C 0 1) (BR (BR (C 25 1) (BL (O 0 [F] [T] [T,F] [T,F,F,T] [0,0,0,19,18,14,1,0,19,0,0,15]) (BL (BL (C 0 7) (O 0 [F] [T,F] [T] [F,T] [5,5,4,3,0,6,0,0,0,0,0,19])) (C 0 1)))) (H 50 .id 8))) (C 22 1))),
  (24, 13415012, (BR (BL (C 0 1) (BR (H 3 .id 17) (BR (BR (BR (C 27 1) (O 0 [T,F,F] [T] [T,F,F,T] [T,F,F,T,T,F] [3,0,7,6,19,19,3,0,16,0,0,10])) (H 60 .id 8)) (H 50 .flipRev 9)))) (C 22 1))),
  (24, 13408868, (BR (BL (C 0 1) (BR (H 3 .id 17) (O 0 [T] [T,F] [F] [F,T] [23,10,10,10,0,3,2,0,1,0,0,2]))) (C 22 1))),
  (24, 4823652, (O 0 [F] [T] [F,T] [T,F,F,T] [1,0,18,9,9,11,1,0,4,0,0,6])),
  (24, 14259812, (O 0 [T] [F] [F,T] [T,F] [10,20,9,1,0,1,8,0,4,0,0,2])),
  (24, 5450132, (BR (BL (C 0 1) (BR (C 24 1) (C 0 9))) (C 19 2))),
  (24, 4925844, (O 0 [F] [F,T] [T,F] [T,F,F,T] [0,3,18,3,6,6,8,0,2,0,0,13])),
  (24, 4876692, (O 0 [F] [T,F] [F,T] [T,F,F,T] [3,0,18,8,4,2,3,0,6,0,0,8])),
  (25, 21797284, (O 0 [F] [T] [F,T] [T,F,F,T] [1,0,1,5,5,7,1,0,17,0,0,2])),
  (25, 23382628, (BR (O 0 [F] [T,F] [F,T] [F,T,F,F,T,T,F] [1,0,0,6,2,15,1,0,8,0,0,1]) (H 2 .id 16))),
  (25, 22648420, (BR (C 20 2) (H 83 .flipRev 3))),
  (25, 23435620, (BR (H 63 .flip 5) (O 0 [T] [F] [F,T] [T,F] [6,22,5,1,0,1,4,0,10,0,0,2]))),
  (25, 21812020, (BL (C 0 1) (BL (H 48 .flipRev 0) (BL (BR (BR (H 83 .rev 7) (C 24 2)) (BR (C 0 10) (C 27 1))) (C 0 1))))),
  (26, 53791140, (O 0 [F] [T] [F,T] [T,F,F,T] [1,0,1,5,5,20,1,0,13,0,0,2])),
  (26, 53635492, (O 0 [F] [T] [F,T] [T,F,F,T] [1,0,1,5,5,20,1,0,6,0,0,2])),
  (42, 1315980915865, (BR (BR (C 41 1) (BL (O 0 [F] [T] [F,T] [T,F,F,T,T,F,F,T,F,F,T] [0,6,0,11,11,26,0,0,12,0,0,1]) (BL (C 0 13) (C 0 1)))) (H 97 .id 18)))
]

private theorem certM3Slice2_ok :
    checkSlice [M3_mask] certM3Tbl 70 certM3Slice2 = true := rfl

private def certM3Slice3 : List (ℕ × ℕ × DT) := [
  (42, 3614656221801, (BR (C 4 13) (C 40 1))),
  (42, 865877152361, (BR (C 40 1) (BR (BR (BR (C 43 1) (BL (BL (O 0 [F,F,T] [T] [T,F,F,T] [F,F,T,F,T,T,F,F,T] [18,18,0,17,16,11,34,0,8,0,0,12]) (H 10 .rev 0)) (O 0 [T,F,F] [T] [T,F,F,T,F,T] [T,F,F,T,T,F,F] [16,7,33,0,0,15,1,0,10,0,0,16]))) (H 97 .id 20)) (H 88 .id 20)))),
  (34, 2577714470, (BR (C 32 1) (BL (BL (C 0 1) (BR (BR (H 0 .id 31) (C 0 13)) (BR (BR (BR (C 38 1) (BR (H 104 .id 0) (H 88 .id 18))) (H 67 .id 18)) (C 36 1)))) (BL (BL (BL (C 0 1) (BR (BR (H 0 .id 33) (BR (H 1 .id 33) (H 105 .id 0))) (BR (BR (H 106 .id 0) (H 67 .id 20)) (C 38 1)))) (H 5 .rev 0)) (H 2 .flip 0))))),
  (26, 53778852, (BR (BL (C 0 1) (BR (BL (C 0 3) (BR (C 28 1) (BL (BR (BR (H 107 .id 0) (H 37 .id 16)) (H 3 .flip 23)) (C 0 1)))) (H 16 .id 14))) (C 24 1))),
  (42, 2633660445285, (BR (BR (BR (C 42 1) (BR (H 80 .id 23) (BR (BR (C 0 16) (H 98 .id 23)) (C 44 1)))) (H 59 .id 23)) (H 56 .id 23))),
  (34, 11160164658, (BL (H 39 .id 0) (BR (BR (BR (C 35 1) (BR (H 24 .id 23) (BR (BR (BR (C 39 1) (H 109 .id 0)) (H 40 .id 23)) (C 37 1)))) (C 31 2)) (BR (BR (BR (C 36 1) (O 0 [F,T] [F] [F,T,T,F] [F,T,F] [1,31,15,7,3,7,27,0,4,0,0,1])) (H 17 .id 23)) (C 34 1))))),
  (34, 11160164659, (BL (O 0 [F] [F,T] [T,F,F,T,T,F] [F,T,F] [7,8,7,8,0,15,2,0,9,0,0,15]) (C 0 1))),
  (26, 40159844, (BL (C 0 1) (BL (H 80 .rev 0) (BL (BL (BL (C 0 1) (BR (BR (H 39 .rev 15) (BL (H 110 .id 0) (H 111 .id 0))) (BR (O 0 [F] [T,F] [F,T,T,F,F,T] [F,T,F] [6,1,5,4,23,11,2,0,9,0,0,6]) (C 30 1)))) (H 98 .rev 0)) (C 0 1))))),
  (26, 53779044, (O 0 [F] [T] [F,T] [T,F,F,T] [1,0,14,9,9,20,1,0,4,0,0,6])),
  (26, 21797476, (BR (BL (C 0 1) (BR (C 26 1) (O 0 [F,T] [F] [F,T,T,F] [F,T,F] [2,9,22,1,4,1,5,0,11,0,0,2]))) (C 21 2))),
  (42, 903714393241, (BR (C 40 1) (BR (BL (BL (H 39 .id 0) (O 0 [F] [T,F] [F,T] [T,F,F,T] [1,7,34,6,2,0,1,0,11,0,0,13])) (O 0 [F] [T] [F,T] [T,F,F,T] [7,6,33,15,15,0,7,0,10,0,0,12])) (H 113 .id 18)))),
  (34, 2590298918, (BR (C 32 1) (BL (BL (C 0 1) (BR (BR (H 0 .id 31) (BR (H 1 .id 31) (BR (BR (H 115 .id 0) (H 4 .id 31)) (C 38 1)))) (BR (BR (BR (C 38 1) (C 2 13)) (H 70 .id 18)) (C 36 1)))) (BL (BL (BL (C 0 1) (C 0 13)) (H 5 .rev 0)) (H 2 .flip 0))))),
  (50, 221664953706089, (BR (C 48 1) (O 0 [F,T] [F] [F,T,T,F] [F,T,T,F,F,T,F,F,T,T,F,F,T] [12,2,19,1,7,7,15,0,4,0,0,21]))),
  (42, 3463514901657, (BR (BL (BL (H 39 .id 0) (BR (BR (C 44 1) (BL (O 0 [F,T] [F] [F,T,T,F] [F,T,F] [2,16,0,8,4,8,12,0,5,0,0,2]) (O 0 [F] [T] [T,F] [F,T] [2,2,8,1,0,17,7,0,3,0,0,5]))) (O 0 [T] [T,F] [F] [F,T] [42,0,16,16,6,2,1,0,7,0,0,1]))) (BL (BL (H 3 .id 0) (BL (BL (BL (C 0 1) (BR (H 117 .id 0) (O 0 [T] [T,F] [F] [F,T] [46,3,3,3,0,6,2,0,1,0,0,12]))) (H 18 .rev 0)) (H 9 .flip 0))) (C 0 1))) (C 40 1))),
  (42, 1814247459993, (BR (BR (C 41 1) (O 0 [F,F,T] [T] [T,F,F,T] [F,T,T,F,F,T] [1,1,12,0,29,27,4,0,24,0,0,28])) (H 48 .id 25))),
  (42, 659920073321, (BR (C 40 1) (BR (H 92 .id 20) (BR (BL (O 0 [F] [T] [F,T] [T,F,F,T] [0,2,0,4,4,32,0,0,12,0,0,1]) (BL (BL (C 0 13) (O 0 [F] [T] [F,T,T,F,F,T] [F,T,T,F,F,T,F] [5,13,36,0,32,0,7,0,1,0,0,7])) (C 0 1))) (C 42 1))))),
  (42, 2858943328873, (BR (H 81 .id 20) (BR (BR (BR (C 43 1) (BL (O 0 [F] [T] [F,T] [T,F,F,T] [0,2,0,4,4,32,0,0,12,0,0,1]) (BL (BL (C 0 13) (BL (O 0 [F] [F,T] [F,T,T,F,F,T] [F,T,T,F] [5,14,14,12,0,0,8,0,28,0,0,34]) (H 25 .flip 0))) (C 0 1)))) (H 48 .id 27)) (C 41 1)))),
  (34, 6885266214, (BR (BR (C 33 1) (BR (BL (BL (C 0 1) (BR (BR (C 38 1) (BR (H 92 .id 18) (H 118 .id 0))) (BR (H 81 .id 18) (BR (H 119 .id 0) (C 39 1))))) (BL (BL (BL (C 0 1) (BR (H 120 .id 0) (H 121 .id 0))) (H 5 .rev 0)) (H 2 .flip 0))) (H 3 .flip 27))) (H 49 .id 16))),
  (26, 55351908, (BR (BL (C 0 1) (BR (BR (C 27 1) (BL (O 0 [T] [F] [T,F,F,T,F] [F,T] [11,7,11,0,0,2,8,0,1,0,0,12]) (BL (BR (BR (H 116 .id 0) (H 41 .id 16)) (BR (H 122 .id 0) (C 31 1))) (C 0 1)))) (H 17 .id 14))) (C 24 1))),
  (34, 2790052646, (BR (C 32 1) (O 0 [F,T] [F] [F,T,T,F] [F,T,F] [4,11,28,3,6,3,7,0,0,0,0,4]))),
  (50, 679061790470757, (BL (O 0 [F,T] [F] [F,T,T,F] [F,T,F] [2,16,0,8,4,8,12,0,5,0,0,2]) (O 0 [T] [T,F] [F] [F,T] [0,1,17,17,7,3,2,0,8,0,0,2]))),
  (50, 168939532527209, (BR (C 48 1) (C 0 17))),
  (50, 731889485948521, (BR (H 81 .id 28) (BR (BR (BR (C 51 1) (BL (O 0 [F] [T] [F,T] [T,F,F,T] [0,2,0,4,4,6,0,0,16,0,0,1]) (BL (C 0 17) (C 0 1)))) (H 48 .id 35)) (C 49 1)))),
  (42, 2639680195737, (BR (BL (BL (H 39 .id 0) (BR (BR (C 44 1) (BR (H 92 .id 24) (BR (BL (O 0 [F,T] [F] [F,T,T,F] [F,T,F] [2,16,0,8,4,8,12,0,5,0,0,2]) (O 0 [F] [T] [T,F] [F,T] [2,2,8,1,0,17,7,0,3,0,0,5])) (C 46 1)))) (BR (H 81 .id 24) (BR (BR (BR (C 47 1) (H 125 .id 0)) (H 48 .id 31)) (C 45 1))))) (BL (BL (H 3 .id 0) (BL (BL (BL (C 0 1) (BR (H 126 .id 0) (H 127 .id 0))) (H 18 .rev 0)) (H 9 .flip 0))) (C 0 1))) (H 3 .flip 33))),
  (34, 7085019942, (BR (BR (C 33 1) (BL (BL (C 0 1) (BR (BR (BR (C 38 1) (O 0 [F,F,T] [T] [T,F,F,T] [F,F,T,T,F,F,T,F,T,T,F,F,T] [1,1,22,0,16,7,4,0,4,0,0,8])) (H 41 .id 22)) (BR (BR (BR (C 39 1) (H 128 .id 0)) (H 49 .id 22)) (C 37 1)))) (BL (O 0 [F,T] [F] [F,T,T,F] [F,T,T,F,F,T,F,F,T,T,F,F,T] [6,0,0,5,8,18,9,0,15,0,0,2]) (H 2 .flip 0)))) (H 17 .id 20))),
  (26, 13212260, (BR (C 24 1) (BL (C 0 1) (BR (BR (H 89 .rev 6) (BL (O 0 [F] [T] [F,T] [T,F,F,T] [0,2,0,11,11,13,0,0,6,0,0,8]) (BL (BR (BR (H 124 .id 0) (C 28 2)) (BR (H 129 .id 0) (C 31 1))) (C 0 1)))) (BR (BR (H 3 .id 21) (O 0 [T] [T,F] [F] [F,T] [27,10,10,10,0,3,2,0,1,0,0,2])) (C 27 1)))))),
  (26, 46766692, (O 0 [T] [T,F] [F] [F,T] [22,9,9,9,6,2,1,0,0,0,0,1])),
  (26, 46819732, (O 0 [T] [T,F] [F] [F,T] [22,2,11,11,8,4,1,0,0,0,0,3])),
  (50, 679037772142925, (BL (O 0 [F,T] [F] [F,T,T,F] [F,T,T,F,F,T,F,T,F,F,T,T,F,F,T] [8,0,0,5,10,10,20,0,26,0,0,11]) (H 5 .flip 0))),
  (42, 1813872167525, (BR (BR (C 41 1) (BL (BL (BL (C 0 1) (BL (H 47 .rev 0) (BL (BL (C 0 9) (H 133 .id 0)) (C 0 1)))) (C 0 2)) (O 0 [T] [T,F] [F] [F,T] [0,1,19,19,7,3,2,0,8,0,0,2]))) (H 29 .id 26))),
  (50, 731505192704613, (BL (BL (BL (C 0 1) (BR (BR (H 73 .rev 33) (C 49 2)) (BR (BR (BR (C 54 1) (C 0 19)) (H 29 .id 39)) (C 52 1)))) (C 0 2)) (H 11 .flip 0))),
  (42, 2857442159002, (BL (BL (C 0 1) (BL (H 51 .rev 0) (BL (BL (BL (C 0 1) (BL (BL (H 81 .id 0) (H 135 .id 0)) (H 83 .rev 0))) (H 62 .rev 0)) (C 0 1)))) (H 30 .rev 0))),
  (50, 365752596353833, (BR (H 73 .rev 29) (C 45 2))),
  (50, 928702549775145, (BR (O 0 [F,T] [F] [F,T,T,F] [F,T,T,F,F,T,F,T,F,F,T,T,F,F,T] [4,11,11,1,6,31,7,0,28,0,0,13]) (C 48 1))),
  (42, 2857442159014, (BL (BL (C 0 1) (BL (BL (H 41 .id 0) (BL (BL (BL (C 0 1) (BR (H 137 .id 0) (H 138 .id 0))) (C 0 2)) (H 11 .flip 0))) (H 53 .rev 0))) (H 34 .rev 0)))
]

private theorem certM3Slice3_ok :
    checkSlice [M3_mask] certM3Tbl 105 certM3Slice3 = true := rfl

private def certM3Slice4 : List (ℕ × ℕ × DT) := [
  (34, 10287795366, (BL (BL (C 0 1) (BR (BR (H 56 .rev 18) (BL (BL (H 59 .id 0) (BR (BR (H 73 .rev 20) (C 36 2)) (BR (H 134 .id 0) (C 39 1)))) (BL (BL (H 3 .id 0) (BL (H 136 .id 0) (H 18 .flip 0))) (C 0 1)))) (BR (O 0 [F] [T,F] [F,T] [T,F,F,T,T,F,F,T] [8,5,8,4,0,26,8,0,17,0,0,9]) (C 35 1)))) (BL (BL (BL (C 0 1) (BR (BR (H 56 .rev 20) (BL (O 0 [F] [T] [F,T] [T,F,F,T] [0,2,0,4,4,21,0,0,5,0,0,1]) (BL (H 139 .id 0) (C 0 1)))) (BR (O 0 [F] [T,F] [F,T] [T,F,F,T,T,F,F,T] [10,1,10,0,11,28,10,0,19,0,0,11]) (C 37 1)))) (H 8 .rev 0)) (H 5 .flip 0)))),
  (26, 10906004, (BR (C 24 1) (BL (C 0 1) (BR (O 0 [F] [T] [F,T] [T,F,F,T] [2,1,23,3,12,14,4,0,7,0,0,9]) (BR (BL (O 0 [F] [T] [F,T] [T,F,F,T] [0,2,0,4,13,15,0,0,8,0,0,10]) (BL (BR (BR (C 31 1) (H 140 .id 0)) (O 0 [T] [T,F] [F] [F,T] [29,5,14,14,2,7,4,0,3,0,0,6])) (C 0 1))) (C 27 1)))))),
  (27, 87333284, (O 0 [F] [T] [F,T] [T,F,F,T] [1,0,1,5,5,7,1,0,19,0,0,2])),
  (27, 105683364, (BR (BL (C 0 1) (BR (C 9 7) (O 0 [T] [T,F] [F] [F,T] [26,6,6,6,0,9,2,0,1,0,0,2]))) (C 25 1))),
  (35, 5177451721, (BR (C 33 1) (O 0 [F,F,T] [T] [T,F,F,T] [F,F,T,F,T,T,F,F,T] [4,4,21,3,15,10,0,0,7,0,0,11]))),
  (27, 38589028, (BR (H 0 .id 20) (BL (C 0 1) (BR (H 1 .id 21) (BR (BR (BR (C 30 1) (BR (BR (H 144 .id 0) (H 142 .id 8)) (H 108 .id 8))) (H 4 .id 21)) (C 28 1)))))),
  (43, 2650840404774, (BR (BR (C 42 1) (O 0 [F,F,T] [T] [T,F,F,T] [F,F,T,T,F,F,T,F,F,T,F,T,T,F,F,T] [6,6,23,5,17,5,2,0,2,0,0,6])) (H 57 .id 23))),
  (59, 473764619063038758, (BR (C 0 20) (C 57 1))),
  (51, 886658189136678, (BR (BR (C 50 1) (BR (BR (BR (C 53 1) (BR (BR (H 0 .id 50) (BR (H 1 .id 50) (H 147 .id 0))) (H 143 .id 30))) (H 97 .id 30)) (H 88 .id 30))) (H 67 .id 30))),
  (43, 7048886915878, (BR (BR (BR (C 43 1) (BR (BR (BR (C 46 1) (BR (H 145 .id 23) (BR (H 148 .id 0) (C 48 1)))) (H 37 .id 30)) (H 3 .flip 37))) (H 16 .id 30)) (C 41 1))),
  (35, 9875072201, (BR (H 0 .id 28) (BR (H 1 .id 28) (BR (BR (BR (C 37 1) (BL (BL (H 0 .id 0) (BL (H 1 .rev 0) (O 0 [T] [T,F] [F] [F,T] [0,1,16,16,3,6,2,0,4,0,0,2]))) (BL (BR (H 146 .id 0) (H 149 .id 0)) (C 0 1)))) (H 4 .id 28)) (C 35 1))))),
  (27, 105697892, (BR (BL (C 0 1) (BR (BR (C 28 1) (BR (BR (BR (C 31 1) (BR (H 150 .id 0) (H 143 .id 8))) (H 97 .id 8)) (H 88 .id 8))) (H 67 .id 8))) (C 25 1))),
  (27, 38580836, (O 0 [F] [T] [T,F] [F,T,F,F,T] [1,1,20,13,12,13,6,0,6,0,0,1])),
  (27, 107321700, (BR (BL (C 0 1) (BR (H 3 .id 20) (BR (H 101 .flip 6) (O 0 [T] [F,T] [F] [T,F] [27,7,6,5,2,11,2,0,2,0,0,0])))) (C 25 1))),
  (44, 10112117926194, (BR (BR (H 0 .id 38) (BR (H 1 .id 38) (BR (C 0 16) (C 45 1)))) (H 75 .id 22))),
  (60, 172494848377918246, (BR (C 58 1) (BL (O 0 [F] [T] [F,T] [F,T,T,F,F,T,F,F,T,T,F,F,T,F] [5,4,0,16,16,32,5,0,15,0,0,1]) (BL (C 0 16) (H 2 .flip 0))))),
  (60, 748955600681341734, (BR (H 114 .id 35) (H 123 .id 35))),
  (52, 2591315448145097, (BR (BR (H 0 .id 46) (O 0 [F,T] [F] [T,F,F,T] [F,T,T,F,F,T,F,F,T] [2,37,41,1,9,4,10,0,10,0,0,30])) (BR (BR (BR (C 53 1) (BR (BL (O 0 [F] [T] [F,T] [T,F,F,T,F] [0,2,0,14,14,39,0,0,6,0,0,1]) (BL (BR (H 155 .id 0) (H 156 .id 0)) (C 0 1))) (H 91 .id 33))) (H 70 .id 33)) (C 51 1)))),
  (44, 14510164437298, (BR (BR (BR (C 44 1) (BR (BR (BR (C 47 1) (BL (BL (C 0 1) (H 157 .id 0)) (O 0 [F] [T,F] [F,T] [T,F,F,T] [1,7,8,6,2,0,1,0,36,0,0,9]))) (H 41 .id 31)) (H 102 .id 22))) (H 17 .id 31)) (C 42 1))),
  (52, 3701287494166121, (BR (BR (C 6 16) (H 4 .id 43)) (C 50 1))),
  (44, 5264099615949, (BL (BL (BL (C 0 1) (BR (BR (C 46 1) (BR (BR (H 0 .id 43) (BR (H 1 .id 43) (H 159 .id 0))) (H 75 .id 27))) (O 0 [F] [T] [F,T] [T,F,F,T] [2,1,12,3,3,5,12,0,40,0,0,0]))) (H 18 .rev 0)) (H 9 .flip 0))),
  (36, 39537161369, (BR (BR (H 0 .id 30) (O 0 [F,T] [F] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F,F,T] [6,9,25,5,1,1,2,0,11,0,0,2])) (BR (BR (BR (C 37 1) (BR (BL (BR (BR (C 41 1) (H 154 .id 0)) (BR (H 66 .id 22) (H 158 .id 0))) (BL (BL (H 3 .id 0) (H 160 .id 0)) (C 0 1))) (H 54 .id 21))) (H 36 .id 21)) (C 35 1)))),
  (36, 20621708582, (BR (BR (C 35 1) (BR (H 145 .id 12) (H 151 .id 12))) (H 37 .id 19))),
  (28, 161794468, (BL (C 0 1) (BL (C 0 3) (BL (BR (BR (BR (C 31 1) (BL (BL (C 0 1) (H 161 .id 0)) (BL (O 0 [F,T] [F] [F,T,T,F,F,T,F] [F,T,T,F,F,T,F,F,T] [6,0,0,5,17,17,2,0,11,0,0,2]) (H 2 .flip 0)))) (H 57 .id 12)) (BR (BR (BR (C 32 1) (BR (H 162 .id 0) (H 3 .flip 26))) (H 16 .id 19)) (C 30 1))) (C 0 1))))),
  (28, 87189924, (BR (BL (C 0 1) (BR (C 28 1) (O 0 [F,T] [F] [F,T,T,F] [F,T,F] [2,5,24,1,19,1,7,0,13,0,0,17]))) (C 23 2))),
  (28, 40161892, (BR (C 26 1) (BL (C 0 1) (BR (BR (H 0 .id 24) (BR (H 1 .id 24) (BR (BR (BR (C 33 1) (H 163 .id 8)) (H 4 .id 24)) (C 31 1)))) (H 75 .id 8))))),
  (36, 20622514509, (BR (H 71 .rev 15) (BL (BR (BR (H 141 .id 14) (C 34 2)) (H 86 .flipRev 16)) (H 5 .flip 0)))),
  (28, 215165332, (BR (BL (C 0 1) (BR (BL (H 47 .rev 0) (BR (C 30 1) (BL (BR (BL (C 0 9) (H 166 .id 0)) (H 3 .flip 25)) (C 0 1)))) (H 61 .id 10))) (C 26 1))),
  (28, 214591892, (BR (BL (C 0 1) (BR (H 3 .id 21) (O 0 [T] [T,F] [F] [F,T] [27,3,12,12,0,5,2,0,1,0,0,4]))) (C 26 1))),
  (29, 422877604, (BR (BL (C 0 1) (BR (BL (C 0 3) (BR (C 31 1) (O 0 [F,F,T] [T] [T,F,F,T] [F,F,T,F,T,T,F,F,T] [11,11,15,10,9,4,23,0,1,0,0,5]))) (H 36 .id 14))) (C 27 1))),
  (45, 21083081559193, (BL (H 39 .rev 0) (BL (BL (H 3 .id 0) (O 0 [F] [T,F] [T] [F,T] [9,9,8,7,0,3,0,0,0,0,0,19])) (C 0 1)))),
  (37, 80742016201, (BL (O 0 [F] [T] [T,F] [T,F,F,T] [0,0,0,15,14,27,1,0,15,0,0,11]) (BL (BR (O 0 [F] [T] [T,F] [T,F,F,T] [4,4,34,16,15,28,2,0,16,0,0,12]) (BR (BR (BR (C 40 1) (BL (BL (C 0 1) (H 170 .id 0)) (O 0 [F] [T,F] [T] [F,T] [5,5,4,3,0,6,0,0,0,0,0,15]))) (H 50 .id 23)) (C 38 1))) (C 0 1)))),
  (29, 105689700, (BR (C 27 1) (BL (C 0 1) (BR (BR (H 39 .rev 15) (BL (O 0 [F] [F,T] [T,F] [T,F,F,T] [2,0,0,0,6,26,1,0,15,0,0,11]) (BL (BR (O 0 [T,F] [F] [F,T,T,F] [F,T,F] [2,12,29,4,6,3,14,0,0,0,0,4]) (O 0 [T] [F,T] [F] [T,F] [32,16,15,14,4,0,4,0,4,0,0,2])) (C 0 1)))) (BR (BR (H 3 .id 24) (BR (BR (BR (C 34 1) (H 171 .id 0)) (H 18 .id 21)) (H 9 .id 21))) (C 30 1)))))),
  (29, 154442340, (BR (H 0 .id 22) (BL (C 0 1) (BR (H 1 .id 23) (BR (BR (C 7 9) (H 4 .id 23)) (C 30 1)))))),
  (29, 376019556, (O 0 [T] [T,F] [F] [F,T] [25,9,9,9,6,2,1,0,0,0,0,1]))
]

private theorem certM3Slice4_ok :
    checkSlice [M3_mask] certM3Tbl 140 certM3Slice4 = true := rfl

private def certM3Slice5 : List (ℕ × ℕ × DT) := [
  (29, 374969956, (BR (H 63 .flip 9) (H 153 .flipRev 3))),
  (62, 1389811616168096921, (BR (BR (C 61 1) (BR (BR (H 0 .id 58) (C 0 22)) (H 169 .id 36))) (H 142 .id 36))),
  (54, 10358664723733068, (BL (C 0 1) (BR (BR (H 0 .id 49) (BR (H 1 .id 49) (BR (BR (BR (C 58 1) (BR (H 176 .id 0) (H 108 .id 36))) (H 4 .id 49)) (C 56 1)))) (BR (BR (BR (C 56 1) (O 0 [F,F,T] [T] [T,F,F,T] [F,F,T,F,T,T,F,F,T] [1,1,5,0,21,16,48,0,13,0,0,17])) (H 67 .id 36)) (C 54 1))))),
  (54, 10358664723733069, (BL (BL (C 0 9) (H 5 .rev 0)) (H 2 .flip 0))),
  (46, 42414036897062, (BR (H 65 .id 25) (BR (BR (BR (C 47 1) (BR (BR (BR (C 50 1) (BL (H 177 .id 0) (H 178 .id 0))) (H 37 .id 34)) (H 3 .flip 41))) (H 16 .id 34)) (C 45 1)))),
  (38, 82839227686, (BR (BR (C 37 1) (BR (BR (H 0 .id 34) (BR (H 1 .id 34) (BR (BR (BR (C 43 1) (H 179 .id 0)) (H 4 .id 34)) (C 41 1)))) (H 169 .id 12))) (H 142 .id 12))),
  (30, 691227044, (BR (H 1 .id 22) (BL (C 0 1) (BR (BL (C 0 3) (BR (BL (BR (C 34 1) (BR (H 180 .id 0) (H 108 .id 12))) (C 0 1)) (H 4 .id 24))) (C 30 1))))),
  (46, 40463534077081, (BR (BR (H 0 .id 40) (H 181 .id 18)) (BR (BR (BR (C 47 1) (O 0 [F,F,T] [T] [T,F,F,T] [F,F,T,F,T,T,F,F,T] [1,1,18,0,12,7,39,0,4,0,0,8])) (H 67 .id 27)) (C 45 1)))),
  (46, 40463534077082, (BL (BL (C 0 1) (BR (BR (H 0 .id 42) (H 181 .id 20)) (BR (BR (BR (C 49 1) (O 0 [F,F,T] [T] [T,F,F,T] [F,F,T,F,T,T,F,F,T] [16,16,20,15,14,9,41,0,6,0,0,10])) (H 67 .id 29)) (C 47 1)))) (H 5 .rev 0))),
  (38, 220278869286, (BR (BR (BR (C 38 1) (BR (BR (BR (C 41 1) (BL (BL (C 0 1) (H 182 .id 0)) (BL (H 183 .id 0) (H 2 .flip 0)))) (H 37 .id 25)) (H 3 .flip 32))) (H 16 .id 25)) (C 36 1))),
  (30, 691313060, (BR (H 1 .id 22) (BL (C 0 1) (BR (BL (C 0 3) (BR (BL (BR (C 34 1) (BR (H 65 .id 16) (H 184 .id 0))) (C 0 1)) (H 4 .id 24))) (C 30 1))))),
  (30, 308910692, (O 0 [F] [T] [F,T] [T,F,F,T] [1,0,24,9,9,11,1,0,4,0,0,6])),
  (38, 178884136102, (BR (BR (BR (C 38 1) (BR (H 96 .id 18) (BR (BR (BR (C 42 1) (C 0 15)) (H 132 .id 18)) (C 40 1)))) (C 34 2)) (H 26 .flipRev 23))),
  (38, 110164659366, (BR (BR (C 37 1) (BR (BR (H 71 .rev 20) (BR (BR (H 141 .id 18) (C 38 2)) (H 86 .flipRev 20))) (H 3 .flip 31))) (H 61 .id 18))),
  (30, 885680532, (BR (BL (C 0 1) (BR (BR (C 31 1) (BL (O 0 [F] [T,F] [F,T] [T,F,F,T] [0,2,0,1,6,4,0,0,8,0,0,10]) (BL (BR (BR (H 43 .rev 20) (H 187 .id 0)) (BR (H 188 .id 0) (C 35 1))) (C 0 1)))) (H 29 .id 16))) (C 28 1))),
  (32, 3442633124, (O 0 [F] [T] [F,T] [T,F,F,T] [1,0,1,5,5,26,1,0,6,0,0,2])),
  (32, 2993265252, (O 0 [T] [T,F] [F] [F,T] [28,9,9,9,6,2,1,0,0,0,0,1])),
  (41, 329947335974, (BR (C 39 1) (BR (H 145 .id 16) (H 151 .id 16)))),
  (33, 6883678628, (BR (BL (C 0 1) (BR (BL (C 0 3) (BR (C 35 1) (BL (BR (BR (H 192 .id 0) (H 37 .id 23)) (H 3 .flip 30)) (C 0 1)))) (H 16 .id 21))) (C 31 1))),
  (41, 1317642062998, (BL (BL (C 0 1) (BR (BR (H 123 .rev 19) (H 43 .id 27)) (O 0 [F] [T] [T,F] [T,F,F,T] [5,5,5,4,3,38,6,0,20,0,0,0]))) (H 4 .rev 0))),
  (41, 879166329638, (BR (H 3 .id 32) (BR (BR (BR (C 42 1) (O 0 [T,F,F] [T] [T,F,F,T] [T,F,F,T,T,F] [5,2,9,1,34,34,5,0,31,0,0,25])) (H 60 .id 23)) (H 50 .flipRev 24)))),
  (33, 6816576100, (BR (BL (C 0 1) (BR (BR (C 34 1) (BL (BL (H 0 .id 0) (BL (H 1 .rev 0) (BL (H 194 .id 0) (C 0 1)))) (BL (BR (BR (H 123 .rev 15) (H 43 .id 23)) (BR (H 195 .id 0) (C 38 1))) (C 0 1)))) (BR (O 0 [F] [T,F] [T,F,F,T,T,F] [F,T,F,F,T,T,F] [2,2,1,0,27,7,3,0,3,0,0,9]) (H 25 .id 21)))) (C 31 1))),
  (65, 14530417329127499417, (BR (BR (C 64 1) (BL (BL (H 123 .id 0) (H 43 .rev 0)) (BL (C 0 23) (C 0 1)))) (H 191 .id 34))),
  (65, 11071652815306958489, (BR (BR (C 64 1) (O 0 [F,F,T] [T] [T,F,F,T] [F,T,T,F,F,T] [1,57,5,0,22,20,10,0,17,0,0,21])) (H 101 .id 41))),
  (57, 29724630385478054, (BR (C 55 1) (BL (BL (C 0 1) (BR (BR (BR (C 60 1) (BR (H 186 .id 34) (BR (H 197 .id 0) (C 62 1)))) (H 63 .id 41)) (BR (BR (BR (C 61 1) (BR (H 198 .id 0) (H 3 .flip 55))) (H 174 .id 34)) (C 59 1)))) (BL (O 0 [F] [F,T] [F,T,T,F,F,T] [F,T,T,F] [5,14,14,12,0,0,8,0,15,0,0,21]) (H 25 .flip 0))))),
  (49, 112808201892457, (BR (C 47 1) (BR (BL (O 0 [F] [T] [F,T] [T,F,F,T] [0,2,0,4,4,19,0,0,12,0,0,1]) (BL (BR (BR (C 52 1) (O 0 [F,F,T] [T] [T,F,F,T] [F,T,T,F,F,T] [12,45,3,11,20,18,8,0,15,0,0,19])) (BR (H 81 .id 32) (BR (BR (H 199 .id 0) (H 48 .id 39)) (C 53 1)))) (C 0 1))) (H 3 .flip 41)))),
  (41, 453442851622, (BR (C 39 1) (BL (O 0 [F,F,T] [T] [T,F,F,T] [F,T,T,F,F,T] [0,0,21,6,15,13,3,0,10,0,0,14]) (BL (BL (BL (C 0 1) (BR (BR (BR (C 46 1) (O 0 [F,F,T] [T] [T,F,F,T,F,T,T,F,F,T] [F,F,T,T,F,F,T,F,T,T,F,F,T] [10,20,30,9,12,9,0,0,0,0,0,10])) (H 41 .id 30)) (BR (BR (H 200 .id 0) (H 49 .id 30)) (C 45 1)))) (H 5 .rev 0)) (H 2 .flip 0))))),
  (33, 5140748900, (BL (C 0 1) (BR (BR (H 90 .rev 12) (BL (O 0 [T] [F] [T,F,F,T,F] [F,T] [11,7,11,0,0,2,18,0,1,0,0,22]) (BL (BR (BR (BR (C 38 1) (O 0 [F,T] [F] [F,T,T,F] [F,T,F] [4,11,34,3,6,3,7,0,0,0,0,4])) (C 34 2)) (BR (BR (H 201 .id 0) (H 17 .id 26)) (C 37 1))) (C 0 1)))) (BR (BR (H 3 .id 27) (O 0 [T] [T,F] [F] [F,T] [33,10,10,10,0,3,2,0,1,0,0,2])) (C 33 1))))),
  (33, 2496342420, (O 0 [F] [F,T] [T,F] [T,F,F,T] [0,3,27,3,6,6,8,0,2,0,0,13])),
  (34, 11160308132, (BR (H 114 .id 9) (H 123 .id 9))),
  (34, 2573513316, (BR (C 32 1) (BL (C 0 1) (BL (BL (H 0 .id 0) (BL (H 1 .rev 0) (BL (BL (BL (C 0 1) (H 163 .rev 0)) (H 4 .rev 0)) (C 0 1)))) (H 75 .rev 0))))),
  (34, 4939422308, (O 0 [F] [T] [F,T] [T,F,F,T] [1,0,28,9,9,11,1,0,4,0,0,6])),
  (43, 5714077764902, (BR (H 114 .id 18) (H 123 .id 18))),
  (35, 27064953252, (BR (BL (C 0 1) (BR (BL (C 0 3) (BR (C 37 1) (BL (BR (BR (H 196 .rev 10) (H 207 .id 0)) (H 91 .id 18)) (C 0 1)))) (H 70 .id 16))) (C 33 1))),
  (35, 9885227620, (BR (H 0 .id 28) (H 79 .id 13)))
]

private theorem certM3Slice5_ok :
    checkSlice [M3_mask] certM3Tbl 175 certM3Slice5 = true := rfl

private def certM3Slice6 : List (ℕ × ℕ × DT) := [
  (43, 3490304314534, (BR (BR (C 42 1) (BR (BR (H 41 .rev 29) (BR (BR (H 189 .rev 19) (C 43 2)) (H 11 .flip 34))) (H 53 .id 27))) (H 34 .id 27))),
  (35, 23971178900, (BR (BL (C 0 1) (BR (BL (H 47 .rev 0) (BR (C 37 1) (BL (BR (O 0 [F] [F,T] [T,F] [T,F,F,T] [3,6,36,6,0,0,2,0,5,0,0,16]) (BR (H 210 .id 0) (C 40 1))) (C 0 1)))) (H 8 .id 25))) (H 5 .flipRev 25))),
  (60, 947613222815715945, (BR (BR (BR (C 60 1) (BR (BL (BL (H 65 .id 0) (H 10 .rev 0)) (BL (C 0 22) (C 0 1))) (H 113 .id 38))) (H 4 .id 51)) (C 58 1))),
  (60, 227037282436436585, (BR (C 58 1) (O 0 [T,F,F,T] [F,T] [F,T,T,F,F,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,F,F,T] [0,9,40,20,2,20,13,0,13,0,0,0]))),
  (52, 679031270165798, (BR (C 50 1) (BL (O 0 [F,T] [F] [T,F,F,T] [F,T,T,F,F,T,F,F,T] [5,17,21,4,5,0,6,0,6,0,0,10]) (BL (BL (BL (C 0 1) (BR (BR (H 0 .id 51) (BR (H 1 .id 51) (H 212 .id 0))) (BR (BR (H 213 .id 0) (H 70 .id 38)) (C 56 1)))) (H 5 .rev 0)) (H 2 .flip 0))))),
  (44, 10528200477990, (BR (BR (H 205 .rev 12) (BR (H 66 .id 25) (BR (BR (BR (C 47 1) (BR (BR (H 214 .id 0) (H 41 .id 34)) (H 102 .id 25))) (H 17 .id 34)) (C 45 1)))) (H 54 .id 25))),
  (36, 10355001764, (BR (C 34 1) (BL (C 0 1) (BR (H 173 .id 10) (BL (C 0 3) (BR (BL (BR (BR (C 41 1) (H 215 .id 0)) (H 36 .id 25)) (C 0 1)) (C 38 1))))))),
  (60, 331688381201665318, (BR (H 0 .id 53) (O 0 [T,F,F] [T] [T,F,F,T,F,T] [T,F,F,T,F,T,T,F,F,T,F,F,T,T,F,F,T,F,T,T,F,F] [14,2,2,1,17,32,18,0,27,0,0,5]))),
  (52, 2925608403619110, (BR (H 164 .id 25) (BR (BR (BR (C 53 1) (BR (BR (BR (C 56 1) (BR (H 217 .id 0) (H 208 .id 25))) (H 41 .id 40)) (H 190 .id 25))) (H 17 .id 40)) (C 51 1)))),
  (44, 5305520246054, (BR (BR (C 43 1) (BR (H 209 .id 12) (BR (BR (BR (C 47 1) (BR (BR (H 69 .rev 30) (H 218 .id 0)) (H 103 .id 25))) (H 87 .id 25)) (C 45 1)))) (H 35 .id 28))),
  (36, 44714740132, (BR (H 15 .id 22) (BL (C 0 1) (BR (BL (C 0 3) (BR (BL (BR (C 40 1) (BR (H 219 .id 0) (H 26 .id 28))) (C 0 1)) (H 27 .id 24))) (C 36 1))))),
  (36, 54109981092, (BR (BL (C 0 1) (BL (C 0 3) (BL (BR (BR (C 39 1) (BR (H 39 .id 25) (O 0 [F] [T] [F,T] [T,F,F,T] [4,3,4,8,8,37,4,0,16,0,0,5]))) (O 0 [T] [T,F] [F] [F,T] [37,8,8,8,2,14,4,0,3,0,0,4])) (C 0 1)))) (C 34 1))),
  (36, 54128318884, (BR (BL (C 0 1) (BR (BL (C 0 3) (BR (C 38 1) (BL (BR (BR (H 165 .id 16) (O 0 [F] [T] [F,T] [T,F,F,T] [4,3,4,8,8,10,4,0,36,0,0,5])) (H 54 .id 23)) (C 0 1)))) (H 36 .id 21))) (C 34 1))),
  (36, 19757584996, (BR (H 0 .id 29) (H 181 .id 7))),
  (36, 19770167908, (BR (H 0 .id 29) (O 0 [F,T] [F] [T,F,F,T] [F,T,T,F,F,T,F,F,T] [1,20,24,0,8,3,9,0,9,0,0,13]))),
  (44, 10122325971750, (BR (BR (H 0 .id 38) (BR (H 1 .id 38) (BR (BR (BR (C 47 1) (BR (BR (H 216 .id 16) (H 220 .id 16)) (H 113 .id 25))) (H 4 .id 38)) (C 45 1)))) (BR (BR (BR (C 45 1) (O 0 [T,F,F,T] [F,T] [F,T,T,F,F,T,F,F,T] [T,F,F,T,F,T,T,F,F,T,F,F,T] [9,18,27,7,11,7,0,0,0,0,0,9])) (H 70 .id 25)) (C 43 1)))),
  (36, 28340165220, (BR (BL (C 0 1) (BR (C 36 1) (BR (BR (BR (C 39 1) (BL (O 0 [F] [T] [F,T] [T,F,F,T,F] [0,2,0,11,11,7,0,0,12,0,0,1]) (BL (H 225 .id 0) (C 0 1)))) (H 41 .id 23)) (H 102 .id 14)))) (H 17 .id 22))),
  (36, 47889095268, (O 0 [T] [T,F] [F] [F,T] [32,9,9,9,6,2,1,0,0,0,0,1])),
  (68, 243453703211272975001, (BR (BR (BR (C 68 1) (BR (C 0 24) (H 167 .id 44))) (H 29 .id 53)) (C 66 1))),
  (60, 455753781631100499, (BL (BL (BL (C 0 1) (BR (BR (C 62 1) (BR (BR (H 59 .rev 46) (BR (H 94 .id 44) (H 228 .id 0))) (H 73 .id 44))) (O 0 [T] [T,F] [F] [F,T] [60,7,16,16,4,0,6,0,5,0,0,8]))) (H 211 .rev 0)) (C 0 1))),
  (52, 1780288209496486, (BL (BL (C 0 1) (BL (BL (H 41 .id 0) (BL (BL (BL (C 0 1) (BL (H 203 .rev 0) (H 229 .id 0))) (C 0 2)) (H 11 .flip 0))) (H 53 .rev 0))) (H 34 .rev 0))),
  (44, 2857448413517, (BR (C 42 1) (BL (BR (H 47 .id 29) (BL (BR (BL (C 0 1) (BL (H 95 .rev 0) (BL (H 230 .id 0) (C 0 1)))) (C 46 1)) (H 8 .rev 0))) (H 5 .flip 0)))),
  (36, 41151572372, (BR (BL (C 0 1) (BR (H 40 .rev 21) (BL (H 47 .rev 0) (BR (BL (BR (BL (C 0 9) (H 231 .id 0)) (C 37 2)) (C 0 1)) (H 189 .id 11))))) (H 168 .id 9))),
  (52, 2926018585506506, (BL (BL (C 0 1) (BL (H 96 .rev 0) (BL (BL (BL (C 0 1) (H 232 .rev 0)) (H 132 .rev 0)) (C 0 1)))) (C 0 2))),
  (44, 11429760099634, (BL (H 59 .id 0) (BL (H 94 .rev 0) (BL (BL (BL (C 0 1) (BL (BL (H 43 .id 0) (BL (H 233 .id 0) (H 26 .flip 0))) (H 167 .rev 0))) (H 29 .rev 0)) (C 0 1))))),
  (52, 1463229429140646, (BR (H 141 .rev 27) (C 47 2))),
  (44, 3077987454118, (BR (C 42 1) (BR (H 51 .id 27) (BR (BR (BR (C 46 1) (BR (BR (H 81 .rev 28) (BR (H 235 .id 0) (H 11 .flip 38))) (H 83 .id 27))) (H 62 .id 27)) (C 44 1))))),
  (36, 41151048084, (BL (C 0 1) (BL (H 47 .rev 0) (BL (BR (BR (H 59 .rev 20) (BL (BL (C 0 1) (BL (H 234 .id 0) (H 73 .rev 0))) (O 0 [T] [F,T] [F] [T,F] [0,0,20,19,7,1,5,0,7,0,0,3]))) (BR (BR (H 3 .id 32) (BR (BR (H 236 .id 0) (H 30 .id 27)) (H 18 .flipRev 28))) (C 38 1))) (C 0 1))))),
  (38, 219687787108, (BR (BL (C 0 1) (BR (H 3 .id 31) (O 0 [T] [T,F] [F] [F,T] [37,10,10,10,0,3,2,0,1,0,0,2]))) (C 36 1))),
  (40, 357126740580, (BR (BL (C 0 1) (BR (C 40 1) (O 0 [F,T] [F] [F,T,T,F] [F,T,F] [2,9,36,1,4,1,5,0,25,0,0,2]))) (C 35 2))),
  (42, 3524443556260, (O 0 [F] [T] [F,T] [T,F,F,T] [1,0,1,5,5,36,1,0,13,0,0,2])),
  (50, 673804830592294, (BR (BR (H 205 .rev 18) (BR (H 66 .id 31) (BR (H 226 .id 18) (C 51 1)))) (H 54 .id 31))),
  (42, 662720113060, (BR (C 40 1) (BL (C 0 1) (BR (H 173 .id 16) (BL (C 0 3) (BR (BL (BR (BR (C 47 1) (H 241 .id 0)) (H 36 .id 31)) (C 0 1)) (C 44 1))))))),
  (44, 5304929065572, (BR (BL (C 0 1) (BR (C 44 1) (O 0 [F,F,T] [T] [T,F,F,T] [F,T,T,F,F,T] [4,24,35,3,12,10,0,0,7,0,0,11]))) (H 41 .id 27))),
  (45, 10121513322916, (BR (H 0 .id 38) (O 0 [F,T] [F] [T,F,F,T] [F,T,T,F,F,T,F,F,T] [1,13,33,0,1,25,2,0,2,0,0,6])))
]

private theorem certM3Slice6_ok :
    checkSlice [M3_mask] certM3Tbl 210 certM3Slice6 = true := rfl

private def certM3Slice7 : List (ℕ × ℕ × DT) := [
  (80, 695611053587836678917414, (BR (H 209 .id 46) (BR (BR (BR (C 81 1) (C 0 28)) (H 87 .id 59)) (C 79 1)))),
  (72, 1423180605998832504102, (BR (H 242 .id 31) (BR (H 15 .id 59) (BR (BR (BR (C 74 1) (BR (BR (BR (C 77 1) (H 245 .id 0)) (H 35 .id 62)) (H 26 .id 62))) (H 27 .id 59)) (C 72 1))))),
  (64, 2781312323197029670, (BR (C 62 1) (BR (BR (H 0 .id 59) (BR (H 1 .id 59) (BR (BR (BR (C 68 1) (BR (H 246 .id 0) (H 113 .id 46))) (H 4 .id 59)) (C 66 1)))) (H 208 .id 31)))),
  (56, 43123749755768102, (BR (BR (H 69 .rev 36) (BR (H 164 .id 31) (BR (BR (BR (C 59 1) (BR (BR (H 247 .id 0) (H 41 .id 46)) (H 190 .id 31))) (H 17 .id 46)) (C 57 1)))) (H 103 .id 31))),
  (48, 42444161968548, (BR (C 46 1) (BL (C 0 1) (BR (H 209 .id 16) (BL (C 0 3) (BR (BL (BR (BR (C 53 1) (H 248 .id 0)) (H 87 .id 31)) (C 0 1)) (C 50 1))))))),
  (56, 46886803351352521, (BR (H 15 .id 42) (BR (BR (BR (C 57 1) (BR (BR (H 249 .id 14) (H 35 .id 45)) (H 26 .id 45))) (H 27 .id 42)) (C 55 1)))),
  (48, 80978608691812, (BR (H 0 .id 41) (BL (C 0 1) (BR (H 1 .id 42) (BR (BR (BR (C 51 1) (BR (BR (H 242 .id 14) (H 250 .id 0)) (H 113 .id 29))) (H 4 .id 42)) (C 49 1)))))),
  (49, 84469766265444, (BR (C 47 1) (BL (C 0 1) (BR (H 92 .id 28) (BR (BR (H 130 .id 28) (H 131 .id 28)) (C 50 1)))))),
  (57, 43459954590143270, (BR (BR (C 56 1) (O 0 [F,F,T] [T] [T,F,F,T] [F,T,T,F,F,T] [6,26,47,5,14,12,2,0,9,0,0,13])) (H 63 .id 37))),
  (73, 5696124211058755556134, (BR (H 243 .id 30) (BR (BR (BR (C 74 1) (BR (BR (H 252 .id 30) (BR (H 81 .id 57) (BR (C 0 27) (C 78 1)))) (H 3 .flip 68))) (H 49 .id 57)) (C 72 1)))),
  (65, 14527036356213658406, (BR (BR (C 64 1) (BR (BR (H 89 .rev 45) (BR (H 239 .id 30) (BR (BR (BR (C 70 1) (H 254 .id 0)) (H 17 .id 57)) (C 68 1)))) (H 238 .id 30))) (H 227 .id 30))),
  (57, 115517548628071206, (BR (BR (BR (C 57 1) (BR (BR (BR (C 60 1) (BR (H 206 .id 30) (BR (H 255 .id 0) (C 62 1)))) (H 101 .id 37)) (H 3 .flip 51))) (H 174 .id 30)) (C 55 1))),
  (49, 365944742976100, (BR (H 81 .id 27) (BL (C 0 1) (BR (BR (BR (C 51 1) (BL (O 0 [F] [T] [F,T] [T,F,F,T] [0,2,0,11,11,13,0,0,6,0,0,8]) (BL (BR (H 253 .id 0) (H 256 .id 0)) (C 0 1)))) (H 48 .id 35)) (C 49 1))))),
  (83, 7750373668329004413373734, (BR (BR (BR (C 83 1) (BR (C 0 29) (H 3 .flip 77))) (H 16 .id 70)) (C 81 1))),
  (75, 5692636422786262912294, (BR (C 73 1) (BR (BR (H 0 .id 70) (BR (H 1 .id 70) (BR (BR (BR (C 79 1) (BR (H 65 .id 61) (H 258 .id 0))) (H 4 .id 70)) (C 77 1)))) (H 222 .id 41)))),
  (67, 84826224378559221030, (BR (BR (H 0 .id 61) (BR (H 1 .id 61) (BR (BR (BR (C 70 1) (BR (BR (H 259 .id 0) (H 57 .id 54)) (H 193 .id 41))) (H 4 .id 61)) (C 68 1)))) (H 143 .id 41))),
  (59, 86493789955968294, (BR (C 57 1) (BR (H 223 .id 25) (BR (BR (BR (C 61 1) (BR (BR (BR (C 64 1) (H 260 .id 0)) (H 97 .id 41)) (H 88 .id 41))) (H 67 .id 41)) (C 59 1))))),
  (51, 1804524489755044, (BR (BL (C 0 1) (BR (BL (C 0 3) (BR (C 53 1) (BL (BR (BR (H 261 .id 0) (H 37 .id 41)) (H 3 .flip 48)) (C 0 1)))) (H 16 .id 39))) (C 49 1))),
  (83, 7977047259928959849483558, (BR (BR (BR (C 83 1) (BR (C 0 29) (H 102 .id 61))) (H 17 .id 70)) (C 81 1))),
  (75, 5692636844998728764710, (BR (C 73 1) (BR (H 244 .id 32) (BR (BR (BR (C 77 1) (BR (BR (H 165 .id 54) (BR (H 66 .id 61) (H 263 .id 0))) (H 54 .id 61))) (H 36 .id 61)) (C 75 1))))),
  (67, 84826646591025073446, (BR (BR (H 0 .id 61) (BR (H 1 .id 61) (BR (BR (BR (C 70 1) (BR (BR (H 264 .id 0) (H 57 .id 54)) (H 240 .id 32))) (H 4 .id 61)) (C 68 1)))) (H 221 .id 32))),
  (59, 86916002421820710, (BR (C 57 1) (BR (H 224 .id 25) (BR (BR (BR (C 61 1) (BR (BR (BR (C 64 1) (H 265 .id 0)) (H 204 .id 32)) (H 91 .id 41))) (H 70 .id 41)) (C 59 1))))),
  (51, 1857301047986596, (BR (BL (C 0 1) (BR (BL (C 0 3) (BR (C 53 1) (BL (BR (BR (H 266 .id 0) (H 41 .id 41)) (H 102 .id 32)) (C 0 1)))) (H 17 .id 39))) (C 49 1))),
  (67, 84905406808092626214, (BR (BR (H 0 .id 61) (BR (H 1 .id 61) (BR (BR (BR (C 70 1) (BR (H 65 .id 52) (H 262 .id 23))) (H 4 .id 61)) (C 68 1)))) (H 222 .id 32))),
  (59, 165676219489373478, (BR (H 0 .id 52) (BR (H 1 .id 52) (BR (BR (BR (C 61 1) (BR (BR (BR (C 64 1) (H 268 .id 0)) (H 57 .id 45)) (H 193 .id 32))) (H 4 .id 52)) (C 59 1))))),
  (51, 443329113004452, (BR (C 49 1) (BL (C 0 1) (BR (BL (C 0 3) (BR (BL (BR (C 55 1) (BR (H 269 .id 0) (H 143 .id 32))) (C 0 1)) (H 97 .id 31))) (H 88 .id 30))))),
  (51, 1295553692750436, (BR (BL (C 0 1) (BR (H 0 .id 46) (BR (H 1 .id 46) (BR (BR (BR (C 55 1) (BR (H 65 .id 37) (H 262 .id 8))) (H 4 .id 46)) (C 53 1))))) (H 222 .id 16))),
  (51, 1295553705333348, (BR (H 244 .id 7) (BL (C 0 1) (BR (BR (BR (C 53 1) (BR (BR (H 165 .id 30) (BR (H 66 .id 37) (H 267 .id 8))) (H 54 .id 37))) (H 36 .id 37)) (C 51 1))))),
  (50, 678624582912420, (BR (H 65 .id 29) (H 262 .id 0))),
  (50, 731401141143972, (BR (H 66 .id 29) (H 267 .id 0))),
  (50, 443329113004452, (BR (H 270 .id 0) (H 67 .id 29))),
  (50, 169653785907812, (BR (C 48 1) (H 271 .id 0))),
  (50, 169653798490724, (BR (C 48 1) (H 272 .id 0))),
  (49, 115674629491108, (BR (C 47 1) (H 273 .id 0))),
  (49, 168451187722660, (BR (H 165 .id 22) (H 274 .id 0)))
]

private theorem certM3Slice7_ok :
    checkSlice [M3_mask] certM3Tbl 245 certM3Slice7 = true := rfl

private def certM3Slice8 : List (ℕ × ℕ × DT) := [
  (49, 443329113004452, (BR (H 275 .id 0) (C 47 1))),
  (49, 169653785907812, (BR (H 276 .id 0) (H 57 .id 29))),
  (49, 169653798490724, (BR (H 277 .id 0) (H 57 .id 29))),
  (48, 115674629491108, (BR (H 278 .id 0) (H 4 .id 38))),
  (48, 168451187722660, (BR (H 279 .id 0) (H 54 .id 29))),
  (48, 161854136293796, (BR (H 223 .id 13) (H 280 .id 0))),
  (48, 169653785907812, (BR (H 281 .id 0) (H 193 .id 16))),
  (48, 169653798490724, (BR (H 282 .id 0) (H 240 .id 7))),
  (48, 84469766265444, (BR (H 252 .id 0) (H 257 .id 0))),
  (47, 115674629491108, (BR (H 283 .id 0) (C 45 1))),
  (47, 27713699367332, (BR (C 45 1) (H 284 .id 0))),
  (47, 42444161968548, (BR (H 249 .id 0) (H 35 .id 31))),
  (47, 21116647938468, (BR (C 45 1) (H 285 .id 0))),
  (47, 28916297552484, (BR (C 45 1) (H 286 .id 0))),
  (47, 28916310135396, (BR (C 45 1) (H 287 .id 0))),
  (47, 80978608691812, (BR (H 251 .id 0) (H 208 .id 13))),
  (47, 84469766265444, (BR (H 288 .id 0) (H 3 .flip 38))),
  (46, 45305885313444, (BR (H 1 .id 38) (H 289 .id 0))),
  (46, 27713699367332, (BR (H 290 .id 0) (H 36 .id 29))),
  (46, 42444161968548, (BR (H 291 .id 0) (H 26 .id 31))),
  (46, 21116647938468, (BR (H 292 .id 0) (H 37 .id 29))),
  (46, 28916297552484, (BR (H 293 .id 0) (H 4 .id 36))),
  (46, 28916310135396, (BR (H 294 .id 0) (H 4 .id 36))),
  (46, 10609864514148, (BR (C 44 1) (H 295 .id 0))),
  (46, 14101022087780, (BR (C 44 1) (H 296 .id 0))),
  (45, 10121513224612, (BR (H 0 .id 38) (H 297 .id 0))),
  (45, 27713699367332, (BR (H 298 .id 0) (C 43 1))),
  (45, 7259789879716, (BR (C 43 1) (H 299 .id 0))),
  (45, 21116647938468, (BR (H 300 .id 0) (H 3 .flip 36))),
  (45, 28916297552484, (BR (H 301 .id 0) (C 43 1))),
  (45, 28916310135396, (BR (H 302 .id 0) (C 43 1))),
  (45, 10609864514148, (BR (H 303 .id 0) (H 41 .id 28))),
  (45, 14101022087780, (BR (H 304 .id 0) (H 49 .id 27))),
  (44, 10121513224612, (BR (H 305 .id 0) (H 222 .id 9))),
  (44, 10121513322916, (BR (H 244 .id 0) (H 306 .id 0)))
]

private theorem certM3Slice8_ok :
    checkSlice [M3_mask] certM3Tbl 280 certM3Slice8 = true := rfl

private def certM3Slice9 : List (ℕ × ℕ × DT) := [
  (44, 7259789879716, (BR (H 307 .id 0) (H 27 .id 28))),
  (44, 3524461894052, (BR (C 42 1) (H 308 .id 0))),
  (44, 11324111508068, (BR (H 1 .id 36) (H 309 .id 0))),
  (44, 11324124090980, (BR (H 1 .id 36) (H 310 .id 0))),
  (44, 10609864514148, (BR (H 311 .id 0) (H 190 .id 13))),
  (44, 14101022087780, (BR (H 312 .id 0) (C 42 1))),
  (43, 1325420202404, (BR (C 41 1) (H 313 .id 0))),
  (43, 1325420300708, (BR (C 41 1) (H 314 .id 0))),
  (43, 7259789879716, (BR (H 315 .id 0) (C 41 1))),
  (43, 3524461894052, (BR (H 316 .id 0) (H 16 .id 29))),
  (43, 2528018485860, (BR (H 0 .id 36) (H 317 .id 0))),
  (43, 2528031068772, (BR (H 0 .id 36) (H 318 .id 0))),
  (43, 1813771491940, (BR (C 41 1) (H 319 .id 0))),
  (43, 5304929065572, (BR (H 243 .id 0) (H 320 .id 0))),
  (42, 1325420202404, (BR (H 321 .id 0) (H 57 .id 22))),
  (42, 1325420300708, (BR (H 322 .id 0) (H 57 .id 22))),
  (42, 2861743368612, (BR (H 15 .id 28) (H 323 .id 0))),
  (42, 3524461894052, (BR (H 324 .id 0) (C 40 1))),
  (42, 2528018485860, (BR (H 325 .id 0) (H 143 .id 16))),
  (42, 2528031068772, (BR (H 326 .id 0) (H 221 .id 7))),
  (42, 1813771491940, (BR (H 327 .id 0) (H 17 .id 28))),
  (42, 906882554468, (BR (C 40 1) (H 328 .id 0))),
  (41, 1325420202404, (BR (H 329 .id 0) (H 193 .id 9))),
  (41, 1325420300708, (BR (H 330 .id 0) (H 240 .id 0))),
  (41, 662720113060, (BR (H 242 .id 0) (H 331 .id 0))),
  (41, 1325438638500, (BR (H 65 .id 20) (H 332 .id 0))),
  (41, 328995230308, (BR (C 39 1) (H 333 .id 0))),
  (41, 329007813220, (BR (C 39 1) (H 334 .id 0))),
  (41, 1813771491940, (BR (H 335 .id 0) (C 39 1))),
  (41, 906882554468, (BR (H 336 .id 0) (H 17 .id 27))),
  (40, 225908574628, (BR (C 38 1) (H 337 .id 0))),
  (40, 225908672932, (BR (C 38 1) (H 338 .id 0))),
  (40, 662720113060, (BR (H 339 .id 0) (H 113 .id 15))),
  (40, 225927010724, (BR (C 38 1) (H 340 .id 0))),
  (40, 328995230308, (BR (H 341 .id 0) (H 97 .id 16)))
]

private theorem certM3Slice9_ok :
    checkSlice [M3_mask] certM3Tbl 315 certM3Slice9 = true := rfl

private def certM3Slice10 : List (ℕ × ℕ × DT) := [
  (40, 329007813220, (BR (H 342 .id 0) (H 204 .id 7))),
  (40, 714259864164, (BR (H 164 .id 13) (H 343 .id 0))),
  (40, 906882554468, (BR (H 344 .id 0) (C 38 1))),
  (39, 225908574628, (BR (H 345 .id 0) (H 4 .id 29))),
  (39, 225908672932, (BR (H 346 .id 0) (H 4 .id 29))),
  (39, 112964299172, (BR (C 37 1) (H 347 .id 0))),
  (39, 225927010724, (BR (H 348 .id 0) (H 4 .id 29))),
  (39, 328995230308, (BR (H 349 .id 0) (H 88 .id 16))),
  (39, 329007813220, (BR (H 350 .id 0) (H 91 .id 16))),
  (39, 164504050276, (BR (H 69 .rev 18) (H 351 .id 0))),
  (39, 357126740580, (BR (H 239 .id 0) (H 352 .id 0))),
  (38, 225908574628, (BR (H 353 .id 0) (C 36 1))),
  (38, 225908672932, (BR (H 354 .id 0) (C 36 1))),
  (38, 112964299172, (BR (H 355 .id 0) (H 4 .id 28))),
  (38, 225927010724, (BR (H 356 .id 0) (C 36 1))),
  (38, 54117323364, (BR (C 36 1) (H 357 .id 0))),
  (38, 54129906276, (BR (C 36 1) (H 358 .id 0))),
  (38, 164504050276, (BR (H 359 .id 0) (H 103 .id 13))),
  (38, 82248833636, (BR (H 89 .rev 15) (H 360 .id 0))),
  (37, 88469621156, (BR (H 1 .id 29) (H 361 .id 0))),
  (37, 88469719460, (BR (H 1 .id 29) (H 362 .id 0))),
  (37, 112964299172, (BR (H 363 .id 0) (C 35 1))),
  (37, 88488057252, (BR (H 1 .id 29) (H 364 .id 0))),
  (37, 54117323364, (BR (H 365 .id 0) (H 67 .id 16))),
  (37, 54129906276, (BR (H 366 .id 0) (H 70 .id 16))),
  (37, 27065096804, (BR (C 35 1) (H 367 .id 0))),
  (37, 82248833636, (BR (H 368 .id 0) (H 238 .id 0))),
  (36, 19750144420, (BR (H 0 .id 29) (H 369 .id 0))),
  (36, 19750242724, (BR (H 0 .id 29) (H 370 .id 0))),
  (36, 44244822436, (BR (H 1 .id 28) (H 371 .id 0))),
  (36, 19768580516, (BR (H 0 .id 29) (H 372 .id 0))),
  (36, 54117323364, (BR (H 373 .id 0) (C 34 1))),
  (36, 54129906276, (BR (H 374 .id 0) (C 34 1))),
  (36, 27065096804, (BR (H 375 .id 0) (H 87 .id 13))),
  (36, 13529356900, (BR (C 34 1) (H 376 .id 0)))
]

private theorem certM3Slice10_ok :
    checkSlice [M3_mask] certM3Tbl 350 certM3Slice10 = true := rfl

private def certM3Slice11 : List (ℕ × ℕ × DT) := [
  (35, 19750144420, (BR (H 377 .id 0) (H 143 .id 9))),
  (35, 10355001764, (BR (H 216 .id 0) (H 220 .id 0))),
  (35, 19750242724, (BR (H 378 .id 0) (H 221 .id 0))),
  (35, 9885084068, (BR (H 0 .id 28) (H 379 .id 0))),
  (35, 19768580516, (BR (H 380 .id 0) (H 222 .id 0))),
  (35, 19757584996, (BR (H 223 .id 0) (H 381 .id 0))),
  (35, 19770167908, (BR (H 224 .id 0) (H 382 .id 0))),
  (35, 28340165220, (BR (H 226 .id 0) (C 33 1))),
  (35, 27065096804, (BR (H 383 .id 0) (C 33 1))),
  (35, 13529356900, (BR (H 384 .id 0) (H 227 .id 0))),
  (35, 6791834004, (BR (C 33 1) (H 232 .id 0))),
  (35, 6791309716, (BR (C 33 1) (H 237 .id 0))),
  (34, 2570275236, (BR (C 32 1) (H 385 .id 0))),
  (34, 10355001764, (BR (H 386 .id 0) (H 113 .id 9))),
  (34, 2570373540, (BR (C 32 1) (H 387 .id 0))),
  (34, 9885084068, (BR (H 388 .id 0) (H 208 .id 0))),
  (34, 2588711332, (BR (C 32 1) (H 389 .id 0))),
  (34, 2577715812, (BR (C 32 1) (H 390 .id 0))),
  (34, 2590298724, (BR (C 32 1) (H 391 .id 0))),
  (34, 11160296036, (BR (H 66 .id 13) (H 392 .id 0))),
  (34, 9885227620, (BR (H 209 .id 0) (H 393 .id 0))),
  (34, 13529356900, (BR (H 394 .id 0) (C 32 1))),
  (34, 6791834004, (BR (H 395 .id 0) (H 132 .id 9))),
  (34, 6791309716, (BR (H 396 .id 0) (H 211 .id 0))),
  (33, 2570275236, (BR (H 397 .id 0) (H 97 .id 9))),
  (33, 1765067172, (BR (C 31 1) (H 398 .id 0))),
  (33, 2570373540, (BR (H 399 .id 0) (H 204 .id 0))),
  (33, 1295149476, (BR (C 31 1) (H 400 .id 0))),
  (33, 2588711332, (BR (H 401 .id 0) (H 57 .id 13))),
  (33, 2577715812, (BR (H 402 .id 0) (H 37 .id 16))),
  (33, 2590298724, (BR (H 403 .id 0) (H 41 .id 16))),
  (33, 2521608804, (BR (H 399 .rev 0) (H 10 .id 20))),
  (33, 2570361444, (BR (H 205 .rev 0) (H 404 .id 0))),
  (33, 1295293028, (BR (C 31 1) (H 405 .id 0))),
  (33, 4939422308, (BR (H 206 .id 0) (H 406 .id 0)))
]

private theorem certM3Slice11_ok :
    checkSlice [M3_mask] certM3Tbl 385 certM3Slice11 = true := rfl

private def certM3Slice12 : List (ℕ × ℕ × DT) := [
  (33, 6791834004, (BR (H 407 .id 0) (C 31 1))),
  (33, 6791309716, (BR (H 408 .id 0) (C 31 1))),
  (32, 2570275236, (BR (H 409 .id 0) (H 88 .id 9))),
  (32, 1765067172, (BR (H 410 .id 0) (H 4 .id 22))),
  (32, 2570373540, (BR (H 411 .id 0) (H 91 .id 9))),
  (32, 1295149476, (BR (H 412 .id 0) (H 41 .id 15))),
  (32, 2588711332, (BR (H 413 .id 0) (H 193 .id 0))),
  (32, 2577715812, (BR (H 414 .id 0) (H 3 .flip 23))),
  (32, 2590298724, (BR (H 415 .id 0) (H 102 .id 7))),
  (32, 2521608804, (BR (H 416 .id 0) (H 196 .id 0))),
  (32, 2570361444, (BR (H 417 .id 0) (H 54 .id 13))),
  (32, 1295293028, (BR (H 418 .id 0) (H 35 .id 16))),
  (32, 845781604, (BR (C 30 1) (H 202 .id 0))),
  (32, 644455012, (BR (C 30 1) (H 419 .id 0))),
  (32, 2496866708, (BR (H 96 .id 9) (H 420 .id 0))),
  (32, 2496342420, (BR (H 203 .id 0) (H 421 .id 0))),
  (31, 422791588, (BR (C 29 1) (H 422 .id 0))),
  (31, 1765067172, (BR (H 423 .id 0) (C 29 1))),
  (31, 422889892, (BR (C 29 1) (H 424 .id 0))),
  (31, 1295149476, (BR (H 425 .id 0) (H 190 .id 0))),
  (31, 441227684, (BR (C 29 1) (H 426 .id 0))),
  (31, 430232164, (BR (C 29 1) (H 427 .id 0))),
  (31, 442815076, (BR (C 29 1) (H 428 .id 0))),
  (31, 374125156, (BR (C 29 1) (H 429 .id 0))),
  (31, 422877796, (BR (C 29 1) (H 430 .id 0))),
  (31, 1295293028, (BR (H 431 .id 0) (H 26 .id 16))),
  (31, 845781604, (BR (H 432 .id 0) (H 191 .id 0))),
  (31, 644455012, (BR (H 433 .id 0) (H 101 .id 7))),
  (31, 643405412, (BR (H 433 .rev 0) (H 86 .flip 9))),
  (31, 349383060, (BR (C 29 1) (H 434 .id 0))),
  (31, 348858772, (BR (C 29 1) (H 435 .id 0))),
  (30, 422791588, (BR (H 436 .id 0) (H 67 .id 9))),
  (30, 691325348, (BR (H 1 .id 22) (H 437 .id 0))),
  (30, 422889892, (BR (H 438 .id 0) (H 70 .id 9))),
  (30, 221407652, (BR (C 28 1) (H 439 .id 0)))
]

private theorem certM3Slice12_ok :
    checkSlice [M3_mask] certM3Tbl 420 certM3Slice12 = true := rfl

private def certM3Slice13 : List (ℕ × ℕ × DT) := [
  (30, 441227684, (BR (H 440 .id 0) (H 4 .id 20))),
  (30, 430232164, (BR (H 441 .id 0) (H 16 .id 16))),
  (30, 442815076, (BR (H 442 .id 0) (H 17 .id 16))),
  (30, 374125156, (BR (H 443 .id 0) (H 5 .id 20))),
  (30, 422877796, (BR (H 444 .id 0) (H 36 .id 13))),
  (30, 221551204, (BR (C 28 1) (H 445 .id 0))),
  (30, 845781604, (BR (H 446 .id 0) (C 28 1))),
  (30, 644455012, (BR (H 447 .id 0) (H 3 .flip 21))),
  (30, 643405412, (BR (H 448 .id 0) (C 1 10))),
  (30, 349383060, (BR (H 449 .id 0) (C 25 2))),
  (30, 348858772, (BR (H 450 .id 0) (C 25 2))),
  (30, 348809620, (BR (H 450 .rev 0) (C 25 2))),
  (29, 154356132, (BR (H 0 .id 22) (H 181 .id 0))),
  (29, 422791588, (BR (H 451 .id 0) (C 27 1))),
  (29, 154454436, (BR (H 0 .id 22) (H 452 .id 0))),
  (29, 422889892, (BR (H 453 .id 0) (C 27 1))),
  (29, 221407652, (BR (H 454 .id 0) (H 17 .id 15))),
  (29, 154442148, (BR (H 0 .id 22) (H 185 .id 0))),
  (29, 441227684, (BR (H 455 .id 0) (C 27 1))),
  (29, 430232164, (BR (H 456 .id 0) (C 27 1))),
  (29, 442815076, (BR (H 457 .id 0) (C 27 1))),
  (29, 374125156, (BR (H 458 .id 0) (H 2 .id 20))),
  (29, 422877796, (BR (H 459 .id 0) (C 27 1))),
  (29, 221551204, (BR (H 460 .id 0) (H 27 .id 13))),
  (29, 308910692, (BR (H 186 .id 0) (H 461 .id 0))),
  (29, 107584100, (BR (C 27 1) (H 462 .id 0))),
  (29, 106534500, (BR (C 27 1) (H 463 .id 0))),
  (29, 349383060, (BR (H 464 .id 0) (H 26 .flipRev 14))),
  (29, 348858772, (BR (H 465 .id 0) (H 11 .flip 16))),
  (29, 348809620, (BR (H 466 .id 0) (H 189 .id 0))),
  (28, 154356132, (BR (H 467 .id 0) (H 468 .id 0))),
  (28, 154454436, (BR (H 469 .id 0) (H 470 .id 0))),
  (28, 221407652, (BR (H 471 .id 0) (C 26 1))),
  (28, 154442148, (BR (H 472 .id 0) (H 169 .id 0))),
  (28, 172792228, (BR (H 1 .id 20) (H 473 .id 0)))
]

private theorem certM3Slice13_ok :
    checkSlice [M3_mask] certM3Tbl 455 certM3Slice13 = true := rfl

private def certM3Slice14 : List (ℕ × ℕ × DT) := [
  (28, 161796708, (BR (H 65 .id 7) (H 474 .id 0))),
  (28, 174379620, (BR (H 66 .id 7) (H 475 .id 0))),
  (28, 105689700, (BR (H 172 .id 0) (H 476 .id 0))),
  (28, 154442340, (BR (H 173 .id 0) (H 477 .id 0))),
  (28, 221551204, (BR (H 478 .id 0) (C 26 1))),
  (28, 40475236, (BR (C 26 1) (H 479 .id 0))),
  (28, 107584100, (BR (H 480 .id 0) (H 174 .id 0))),
  (28, 106534500, (BR (H 481 .id 0) (H 175 .id 0))),
  (28, 80947604, (BR (H 43 .rev 11) (H 482 .id 0))),
  (28, 80423316, (BR (H 41 .rev 11) (H 483 .id 0))),
  (28, 80374164, (BR (H 40 .rev 11) (H 484 .id 0))),
  (27, 20138404, (BR (C 25 1) (H 485 .id 0))),
  (27, 27576740, (BR (C 25 1) (H 163 .id 0))),
  (27, 20236708, (BR (C 25 1) (H 486 .id 0))),
  (27, 87189924, (BR (H 164 .id 0) (H 487 .id 0))),
  (27, 20224420, (BR (C 25 1) (H 488 .id 0))),
  (27, 38574500, (BR (H 0 .id 20) (H 489 .id 0))),
  (27, 27578980, (BR (C 25 1) (H 490 .id 0))),
  (27, 40161892, (BR (H 165 .id 0) (H 491 .id 0))),
  (27, 105689700, (BR (H 492 .id 0) (C 25 1))),
  (27, 20224612, (BR (C 25 1) (H 493 .id 0))),
  (27, 87333476, (BR (H 15 .id 13) (H 494 .id 0))),
  (27, 40475236, (BR (H 495 .id 0) (H 63 .id 7))),
  (27, 107584100, (BR (H 496 .id 0) (C 25 1))),
  (27, 106534500, (BR (H 497 .id 0) (C 25 1))),
  (27, 40212836, (BR (H 495 .rev 0) (H 86 .flip 5))),
  (27, 80947604, (BR (H 498 .id 0) (H 167 .id 0))),
  (27, 80423316, (BR (H 499 .id 0) (H 53 .id 9))),
  (27, 80374164, (BR (H 500 .id 0) (H 168 .id 0))),
  (26, 20138404, (BR (H 501 .id 0) (H 37 .id 9))),
  (26, 27576740, (BR (H 502 .id 0) (H 4 .id 16))),
  (26, 20236708, (BR (H 503 .id 0) (H 41 .id 9))),
  (26, 20081060, (BR (H 69 .rev 5) (H 504 .id 0))),
  (26, 20224420, (BR (H 505 .id 0) (H 142 .id 0))),
  (26, 38574500, (BR (H 506 .id 0) (H 143 .id 0)))
]

private theorem certM3Slice14_ok :
    checkSlice [M3_mask] certM3Tbl 490 certM3Slice14 = true := rfl

private def certM3Slice15 : List (ℕ × ℕ × DT) := [
  (26, 27578980, (BR (H 507 .id 0) (H 4 .id 16))),
  (26, 40161892, (BR (H 508 .id 0) (H 54 .id 7))),
  (26, 38589028, (BR (H 145 .id 0) (H 151 .id 0))),
  (26, 38580836, (BR (H 152 .id 0) (H 509 .id 0))),
  (26, 20224612, (BR (H 510 .id 0) (H 511 .id 0))),
  (26, 40475236, (BR (H 512 .id 0) (H 513 .id 0))),
  (26, 39425636, (BR (H 48 .flip 9) (H 514 .id 0))),
  (26, 40212836, (BR (H 515 .id 0) (H 153 .id 0))),
  (26, 13838740, (BR (C 24 1) (H 516 .id 0))),
  (26, 13314452, (BR (C 24 1) (H 517 .id 0))),
  (26, 13265300, (BR (C 24 1) (H 518 .id 0))),
  (25, 20138404, (BR (H 519 .id 0) (H 3 .flip 16))),
  (25, 27576740, (BR (H 520 .id 0) (C 23 1))),
  (25, 20236708, (BR (H 521 .id 0) (H 102 .id 0))),
  (25, 20081060, (BR (H 522 .id 0) (H 103 .id 0))),
  (25, 20224420, (BR (H 523 .id 0) (H 108 .id 0))),
  (25, 5020068, (BR (C 23 1) (H 524 .id 0))),
  (25, 27578980, (BR (H 525 .id 0) (C 23 1))),
  (25, 6607460, (BR (C 23 1) (H 526 .id 0))),
  (25, 5034596, (BR (C 23 1) (H 527 .id 0))),
  (25, 5026404, (BR (C 23 1) (H 528 .id 0))),
  (25, 6605412, (BR (C 23 1) (H 112 .id 0))),
  (25, 20224612, (BR (H 529 .id 0) (H 113 .id 0))),
  (25, 21797476, (BR (H 114 .id 0) (H 123 .id 0))),
  (25, 13212260, (BR (H 130 .id 0) (H 131 .id 0))),
  (25, 6920804, (BR (C 23 1) (H 530 .id 0))),
  (25, 5871204, (BR (C 23 1) (H 531 .id 0))),
  (25, 6658404, (BR (C 23 1) (H 532 .id 0))),
  (25, 13838740, (BR (H 533 .id 0) (H 29 .id 9))),
  (25, 13314452, (BR (H 534 .id 0) (H 34 .id 9))),
  (25, 13265300, (BR (H 535 .id 0) (H 132 .id 0))),
  (25, 10906004, (BR (H 141 .id 0) (C 20 2))),
  (25, 10901908, (BR (H 141 .rev 0) (C 20 2))),
  (24, 3361188, (BR (C 22 1) (H 536 .id 0))),
  (24, 10799524, (BR (H 1 .id 16) (H 537 .id 0)))
]

private theorem certM3Slice15_ok :
    checkSlice [M3_mask] certM3Tbl 525 certM3Slice15 = true := rfl

private def certM3Slice16 : List (ℕ × ℕ × DT) := [
  (24, 3459492, (BR (C 22 1) (H 538 .id 0))),
  (24, 3303844, (BR (C 22 1) (H 539 .id 0))),
  (24, 3447204, (BR (C 22 1) (H 540 .id 0))),
  (24, 5020068, (BR (H 541 .id 0) (H 97 .id 0))),
  (24, 10801764, (BR (H 1 .id 16) (H 542 .id 0))),
  (24, 6607460, (BR (H 543 .id 0) (H 36 .id 7))),
  (24, 5034596, (BR (H 544 .id 0) (H 37 .id 7))),
  (24, 4928100, (BR (H 541 .rev 0) (H 42 .id 7))),
  (24, 5026404, (BR (H 545 .id 0) (H 43 .id 7))),
  (24, 6605412, (BR (H 546 .id 0) (H 98 .id 0))),
  (24, 3447396, (BR (C 22 1) (H 547 .id 0))),
  (24, 5020260, (BR (H 545 .rev 0) (H 548 .id 0))),
  (24, 13212260, (BR (H 549 .id 0) (C 22 1))),
  (24, 6920804, (BR (H 550 .id 0) (H 48 .id 7))),
  (24, 5871204, (BR (H 551 .id 0) (H 99 .id 0))),
  (24, 6658404, (BR (H 552 .id 0) (H 100 .id 0))),
  (24, 13838740, (BR (H 553 .id 0) (C 22 1))),
  (24, 13314452, (BR (H 554 .id 0) (C 22 1))),
  (24, 13265300, (BR (H 555 .id 0) (C 22 1))),
  (24, 10906004, (BR (H 556 .id 0) (H 86 .flipRev 2))),
  (24, 10901908, (BR (H 557 .id 0) (H 11 .flip 11))),
  (24, 5034804, (BR (H 551 .rev 0) (H 101 .id 0))),
  (23, 3361188, (BR (H 558 .id 0) (H 16 .id 9))),
  (23, 2410916, (BR (H 0 .id 16) (H 559 .id 0))),
  (23, 3459492, (BR (H 560 .id 0) (H 17 .id 9))),
  (23, 3303844, (BR (H 561 .id 0) (H 87 .id 0))),
  (23, 3447204, (BR (H 562 .id 0) (H 4 .id 13))),
  (23, 5020068, (BR (H 563 .id 0) (H 88 .id 0))),
  (23, 2413156, (BR (H 0 .id 16) (H 564 .id 0))),
  (23, 6607460, (BR (H 565 .id 0) (C 21 1))),
  (23, 5034596, (BR (H 566 .id 0) (H 3 .flip 14))),
  (23, 4928100, (BR (H 567 .id 0) (H 89 .id 0))),
  (23, 5026404, (BR (H 568 .id 0) (H 90 .id 0))),
  (23, 6605412, (BR (H 569 .id 0) (C 21 1))),
  (23, 3447396, (BR (H 570 .id 0) (H 4 .id 13)))
]

private theorem certM3Slice16_ok :
    checkSlice [M3_mask] certM3Tbl 560 certM3Slice16 = true := rfl

private def certM3Slice17 : List (ℕ × ℕ × DT) := [
  (23, 5020260, (BR (H 571 .id 0) (H 91 .id 0))),
  (23, 4823652, (BR (H 92 .id 0) (H 572 .id 0))),
  (23, 6920804, (BR (H 573 .id 0) (C 21 1))),
  (23, 5871204, (BR (H 574 .id 0) (H 93 .id 0))),
  (23, 6658404, (BR (H 575 .id 0) (C 21 1))),
  (23, 5450132, (BR (H 94 .id 0) (H 576 .id 0))),
  (23, 4925844, (BR (H 95 .id 0) (H 577 .id 0))),
  (23, 4876692, (BR (H 96 .id 0) (H 578 .id 0))),
  (23, 2517396, (BR (H 71 .rev 2) (H 579 .id 0))),
  (23, 2513300, (BR (H 81 .rev 1) (H 580 .id 0))),
  (23, 5034804, (BR (H 581 .id 0) (H 3 .flip 14))),
  (22, 3361188, (BR (H 582 .id 0) (C 20 1))),
  (22, 2410916, (BR (H 583 .id 0) (H 75 .id 0))),
  (22, 3459492, (BR (H 584 .id 0) (C 20 1))),
  (22, 1206692, (BR (H 0 .id 15) (H 79 .id 0))),
  (22, 3303844, (BR (H 585 .id 0) (C 20 1))),
  (22, 3447204, (BR (H 586 .id 0) (C 20 1))),
  (22, 825764, (BR (C 20 1) (H 587 .id 0))),
  (22, 2413156, (BR (H 588 .id 0) (H 589 .id 0))),
  (22, 840292, (BR (C 20 1) (H 590 .id 0))),
  (22, 733796, (BR (C 20 1) (H 591 .id 0))),
  (22, 832100, (BR (C 20 1) (H 592 .id 0))),
  (22, 2411108, (BR (H 80 .id 0) (H 593 .id 0))),
  (22, 3447396, (BR (H 594 .id 0) (C 20 1))),
  (22, 825956, (BR (C 20 1) (H 595 .id 0))),
  (22, 629348, (BR (C 20 1) (H 596 .id 0))),
  (22, 2726500, (BR (H 81 .id 0) (H 597 .id 0))),
  (22, 1676900, (BR (H 3 .id 13) (H 598 .id 0))),
  (22, 2464100, (BR (H 48 .flip 5) (H 599 .id 0))),
  (22, 1255828, (BR (H 59 .rev 2) (H 600 .id 0))),
  (22, 731540, (BR (C 20 1) (H 601 .id 0))),
  (22, 682388, (BR (C 20 1) (H 602 .id 0))),
  (22, 2517396, (BR (H 603 .id 0) (H 3 .flip 13))),
  (22, 2513300, (BR (H 604 .id 0) (H 83 .id 0))),
  (22, 840500, (BR (C 20 1) (H 605 .id 0)))
]

private theorem certM3Slice17_ok :
    checkSlice [M3_mask] certM3Tbl 595 certM3Slice17 = true := rfl

private def certM3Slice18 : List (ℕ × ℕ × DT) := [
  (22, 2937652, (BR (H 86 .id 0) (H 597 .flipRev 0))),
  (21, 1264036, (BR (H 65 .id 0) (H 606 .id 0))),
  (21, 313764, (BR (C 19 1) (H 607 .id 0))),
  (21, 1362340, (BR (H 66 .id 0) (H 608 .id 0))),
  (21, 1206692, (BR (H 609 .id 0) (H 610 .id 0))),
  (21, 1350052, (BR (H 1 .id 13) (H 611 .id 0))),
  (21, 825764, (BR (H 612 .id 0) (H 67 .id 0))),
  (21, 316004, (BR (C 19 1) (H 613 .id 0))),
  (21, 840292, (BR (H 614 .id 0) (H 16 .id 7))),
  (21, 733796, (BR (H 615 .id 0) (H 18 .id 7))),
  (21, 832100, (BR (H 616 .id 0) (H 69 .id 0))),
  (21, 313956, (BR (C 19 1) (H 617 .id 0))),
  (21, 1350244, (BR (H 1 .id 13) (H 618 .id 0))),
  (21, 825956, (BR (H 619 .id 0) (H 70 .id 0))),
  (21, 629348, (BR (H 620 .id 0) (H 621 .id 0))),
  (21, 628324, (BR (H 620 .rev 0) (H 71 .id 0))),
  (21, 1676900, (BR (H 622 .id 0) (C 19 1))),
  (21, 366948, (BR (C 19 1) (H 623 .id 0))),
  (21, 1255828, (BR (H 624 .id 0) (H 73 .id 0))),
  (21, 731540, (BR (H 625 .id 0) (H 8 .id 9))),
  (21, 682388, (BR (H 626 .id 0) (C 16 2))),
  (21, 420244, (BR (C 19 1) (H 627 .id 0))),
  (21, 416148, (BR (C 19 1) (H 628 .id 0))),
  (21, 681364, (BR (H 626 .rev 0) (C 16 2))),
  (21, 840500, (BR (H 629 .id 0) (H 630 .id 0))),
  (20, 215460, (BR (C 18 1) (H 631 .id 0))),
  (20, 313764, (BR (H 632 .id 0) (H 633 .id 0))),
  (20, 158116, (BR (C 18 1) (H 634 .id 0))),
  (20, 301476, (BR (H 0 .id 13) (H 635 .id 0))),
  (20, 825764, (BR (H 636 .id 0) (C 18 1))),
  (20, 316004, (BR (H 637 .id 0) (H 57 .id 0))),
  (20, 840292, (BR (H 638 .id 0) (C 18 1))),
  (20, 733796, (BR (H 639 .id 0) (H 9 .id 7))),
  (20, 307812, (BR (H 632 .rev 0) (H 10 .id 7))),
  (20, 832100, (BR (H 640 .id 0) (C 18 1)))
]

private theorem certM3Slice18_ok :
    checkSlice [M3_mask] certM3Tbl 630 certM3Slice18 = true := rfl

private def certM3Slice19 : List (ℕ × ℕ × DT) := [
  (20, 313956, (BR (H 641 .id 0) (H 59 .id 0))),
  (20, 301668, (BR (H 0 .id 13) (H 642 .id 0))),
  (20, 825956, (BR (H 643 .id 0) (C 18 1))),
  (20, 629348, (BR (H 644 .id 0) (H 3 .flip 11))),
  (20, 628324, (BR (H 645 .id 0) (H 646 .id 0))),
  (20, 366948, (BR (H 647 .id 0) (H 60 .id 0))),
  (20, 207252, (BR (C 18 1) (H 648 .id 0))),
  (20, 731540, (BR (H 649 .id 0) (H 5 .flipRev 10))),
  (20, 682388, (BR (H 650 .id 0) (H 26 .flipRev 5))),
  (20, 420244, (BR (H 651 .id 0) (H 61 .id 0))),
  (20, 416148, (BR (H 652 .id 0) (H 62 .id 0))),
  (20, 681364, (BR (H 653 .id 0) (H 11 .flip 7))),
  (20, 316212, (BR (H 647 .rev 0) (H 63 .id 0))),
  (20, 840500, (BR (H 654 .id 0) (C 18 1))),
  (19, 215460, (BR (H 655 .id 0) (H 4 .id 9))),
  (19, 313764, (BR (H 656 .id 0) (H 54 .id 0))),
  (19, 158116, (BR (H 657 .id 0) (H 35 .id 3))),
  (19, 301476, (BR (H 658 .id 0) (H 659 .id 0))),
  (19, 316004, (BR (H 660 .id 0) (H 661 .id 0))),
  (19, 209508, (BR (H 3 .id 10) (H 662 .id 0))),
  (19, 307812, (BR (H 663 .id 0) (H 664 .id 0))),
  (19, 313956, (BR (H 665 .id 0) (H 56 .id 0))),
  (19, 301668, (BR (H 666 .id 0) (H 667 .id 0))),
  (19, 105060, (BR (C 17 1) (H 668 .id 0))),
  (19, 104036, (BR (C 17 1) (H 669 .id 0))),
  (19, 366948, (BR (H 670 .id 0) (H 50 .flipRev 1))),
  (19, 153956, (BR (H 657 .rev 0) (H 23 .flip 5))),
  (19, 207252, (BR (H 671 .id 0) (H 672 .id 0))),
  (19, 158100, (BR (H 43 .rev 2) (H 673 .id 0))),
  (19, 420244, (BR (H 674 .id 0) (C 17 1))),
  (19, 416148, (BR (H 675 .id 0) (C 17 1))),
  (19, 157076, (BR (H 41 .rev 2) (H 676 .id 0))),
  (19, 316212, (BR (H 677 .id 0) (H 678 .id 0))),
  (18, 215460, (BR (H 679 .id 0) (C 16 1))),
  (18, 51620, (BR (C 16 1) (H 680 .id 0)))
]

private theorem certM3Slice19_ok :
    checkSlice [M3_mask] certM3Tbl 665 certM3Slice19 = true := rfl

private def certM3Slice20 : List (ℕ × ℕ × DT) := [
  (18, 158116, (BR (H 681 .id 0) (H 26 .id 3))),
  (18, 39332, (BR (C 16 1) (H 682 .id 0))),
  (18, 53860, (BR (C 16 1) (H 683 .id 0))),
  (18, 209508, (BR (H 684 .id 0) (C 16 1))),
  (18, 45668, (BR (C 16 1) (H 685 .id 0))),
  (18, 51812, (BR (C 16 1) (H 686 .id 0))),
  (18, 39524, (BR (C 16 1) (H 687 .id 0))),
  (18, 105060, (BR (H 688 .id 0) (H 49 .id 0))),
  (18, 104036, (BR (H 689 .id 0) (H 50 .id 0))),
  (18, 104804, (BR (H 3 .id 9) (H 690 .id 0))),
  (18, 153956, (BR (H 691 .id 0) (C 1 6))),
  (18, 207252, (BR (H 692 .id 0) (C 16 1))),
  (18, 158100, (BR (H 693 .id 0) (H 694 .id 0))),
  (18, 154004, (BR (H 51 .id 0) (H 695 .id 0))),
  (18, 157076, (BR (H 696 .id 0) (H 53 .id 0))),
  (18, 54068, (BR (C 16 1) (H 697 .id 0))),
  (17, 84388, (BR (H 1 .id 9) (H 698 .id 0))),
  (17, 51620, (BR (H 699 .id 0) (H 36 .id 0))),
  (17, 27044, (BR (C 15 1) (H 700 .id 0))),
  (17, 39332, (BR (H 701 .id 0) (H 37 .id 0))),
  (17, 53860, (BR (H 702 .id 0) (H 4 .id 7))),
  (17, 78436, (BR (H 39 .id 0) (H 703 .id 0))),
  (17, 45668, (BR (H 704 .id 0) (H 5 .id 7))),
  (17, 51812, (BR (H 705 .id 0) (H 40 .id 0))),
  (17, 39524, (BR (H 706 .id 0) (H 41 .id 0))),
  (17, 105060, (BR (H 707 .id 0) (C 15 1))),
  (17, 38500, (BR (H 701 .rev 0) (H 42 .id 0))),
  (17, 104036, (BR (H 708 .id 0) (C 15 1))),
  (17, 39268, (BR (H 706 .rev 0) (H 43 .id 0))),
  (17, 104804, (BR (H 709 .id 0) (C 15 1))),
  (17, 22884, (BR (C 15 1) (H 710 .id 0))),
  (17, 42644, (BR (H 33 .rev 1) (C 12 2))),
  (17, 38548, (BR (H 4 .rev 7) (H 46 .id 0))),
  (17, 76180, (BR (H 47 .id 0) (H 711 .id 0))),
  (17, 27028, (BR (C 15 1) (H 712 .id 0)))
]

private theorem certM3Slice20_ok :
    checkSlice [M3_mask] certM3Tbl 700 certM3Slice20 = true := rfl

private def certM3Slice21 : List (ℕ × ℕ × DT) := [
  (17, 22932, (BR (C 15 1) (H 713 .id 0))),
  (17, 26004, (BR (C 15 1) (H 714 .id 0))),
  (17, 54068, (BR (H 715 .id 0) (H 48 .id 0))),
  (16, 18852, (BR (H 0 .id 9) (H 716 .id 0))),
  (16, 51620, (BR (H 717 .id 0) (C 14 1))),
  (16, 27044, (BR (H 718 .id 0) (H 27 .id 0))),
  (16, 39332, (BR (H 719 .id 0) (H 3 .flip 7))),
  (16, 53860, (BR (H 720 .id 0) (C 14 1))),
  (16, 12900, (BR (C 14 1) (H 721 .id 0))),
  (16, 45668, (BR (H 722 .id 0) (H 2 .id 7))),
  (16, 51812, (BR (H 723 .id 0) (C 14 1))),
  (16, 39524, (BR (H 724 .id 0) (H 725 .id 0))),
  (16, 38500, (BR (H 726 .id 0) (H 727 .id 0))),
  (16, 39268, (BR (H 728 .id 0) (H 729 .id 0))),
  (16, 22884, (BR (H 730 .id 0) (H 28 .id 0))),
  (16, 42644, (BR (H 731 .id 0) (H 23 .flipRev 2))),
  (16, 38548, (BR (H 732 .id 0) (H 7 .id 5))),
  (16, 10644, (BR (C 14 1) (H 733 .id 0))),
  (16, 27028, (BR (H 734 .id 0) (H 29 .id 0))),
  (16, 22932, (BR (H 735 .id 0) (H 30 .id 0))),
  (16, 42388, (BR (H 33 .id 0) (H 7 .flipRev 5))),
  (16, 26004, (BR (H 736 .id 0) (H 34 .id 0))),
  (16, 19764, (BR (H 730 .rev 0) (H 35 .id 0))),
  (16, 21300, (BR (H 735 .rev 0) (C 11 2))),
  (16, 54068, (BR (H 737 .id 0) (C 14 1))),
  (15, 18852, (BR (H 738 .id 0) (H 739 .id 0))),
  (15, 27044, (BR (H 740 .id 0) (C 13 1))),
  (15, 6564, (BR (C 13 1) (H 741 .id 0))),
  (15, 21092, (BR (H 1 .id 7) (H 742 .id 0))),
  (15, 12900, (BR (H 743 .id 0) (H 744 .id 0))),
  (15, 19044, (BR (H 24 .id 0) (H 745 .id 0))),
  (15, 6756, (BR (C 13 1) (H 746 .id 0))),
  (15, 5732, (BR (C 13 1) (H 747 .id 0))),
  (15, 6500, (BR (C 13 1) (H 748 .id 0))),
  (15, 22884, (BR (H 749 .id 0) (H 25 .id 0)))
]

private theorem certM3Slice21_ok :
    checkSlice [M3_mask] certM3Tbl 735 certM3Slice21 = true := rfl

private def certM3Slice22 : List (ℕ × ℕ × DT) := [
  (15, 9876, (BR (H 10 .rev 2) (H 750 .id 0))),
  (15, 5780, (BR (C 13 1) (H 751 .id 0))),
  (15, 10644, (BR (H 752 .id 0) (C 10 2))),
  (15, 27028, (BR (H 753 .id 0) (C 13 1))),
  (15, 22932, (BR (H 754 .id 0) (H 18 .flipRev 1))),
  (15, 9620, (BR (H 15 .rev 1) (H 755 .id 0))),
  (15, 26004, (BR (H 756 .id 0) (C 13 1))),
  (15, 19764, (BR (H 757 .id 0) (H 26 .id 0))),
  (15, 21300, (BR (H 758 .id 0) (H 759 .id 0))),
  (14, 2468, (BR (C 12 1) (H 760 .id 0))),
  (14, 10660, (BR (H 15 .id 0) (H 761 .id 0))),
  (14, 6564, (BR (H 762 .id 0) (H 16 .id 0))),
  (14, 4708, (BR (H 0 .id 7) (H 763 .id 0))),
  (14, 12900, (BR (H 764 .id 0) (C 12 1))),
  (14, 2660, (BR (C 12 1) (H 765 .id 0))),
  (14, 6756, (BR (H 766 .id 0) (H 17 .id 0))),
  (14, 5732, (BR (H 767 .id 0) (H 18 .id 0))),
  (14, 6500, (BR (H 768 .id 0) (H 769 .id 0))),
  (14, 9876, (BR (H 770 .id 0) (H 19 .id 0))),
  (14, 5780, (BR (H 771 .id 0) (H 20 .id 0))),
  (14, 10644, (BR (H 772 .id 0) (H 773 .id 0))),
  (14, 6548, (BR (H 3 .id 5) (H 774 .id 0))),
  (14, 9620, (BR (H 775 .id 0) (H 776 .id 0))),
  (14, 3380, (BR (C 12 1) (H 777 .id 0))),
  (14, 11572, (BR (H 23 .id 0) (H 761 .flipRev 0))),
  (14, 4916, (BR (H 767 .rev 0) (H 778 .id 0))),
  (14, 11060, (BR (C 9 2) (H 773 .flipRev 0))),
  (14, 5300, (BR (H 771 .rev 0) (C 9 2))),
  (13, 2468, (BR (H 779 .id 0) (H 780 .id 0))),
  (13, 6564, (BR (H 781 .id 0) (C 11 1))),
  (13, 4708, (BR (H 782 .id 0) (H 783 .id 0))),
  (13, 2660, (BR (H 784 .id 0) (C 8 2))),
  (13, 6756, (BR (H 785 .id 0) (C 11 1))),
  (13, 5732, (BR (H 786 .id 0) (H 9 .id 0))),
  (13, 2404, (BR (H 779 .rev 0) (H 10 .id 0)))
]

private theorem certM3Slice22_ok :
    checkSlice [M3_mask] certM3Tbl 770 certM3Slice22 = true := rfl

private def certM3Slice23 : List (ℕ × ℕ × DT) := [
  (13, 6500, (BR (H 787 .id 0) (C 11 1))),
  (13, 1684, (BR (C 11 1) (H 788 .id 0))),
  (13, 5780, (BR (H 789 .id 0) (H 4 .flipRev 3))),
  (13, 2452, (BR (H 784 .rev 0) (H 790 .id 0))),
  (13, 6548, (BR (H 791 .id 0) (C 11 1))),
  (13, 1428, (BR (C 11 1) (H 792 .id 0))),
  (13, 3380, (BR (H 793 .id 0) (H 794 .id 0))),
  (13, 4916, (BR (H 795 .id 0) (H 3 .flip 4))),
  (13, 2868, (BR (H 11 .id 0) (H 796 .id 0))),
  (13, 5300, (BR (H 797 .id 0) (H 14 .id 0))),
  (12, 2468, (BR (H 798 .id 0) (H 799 .id 0))),
  (12, 612, (BR (C 10 1) (H 800 .id 0))),
  (12, 2660, (BR (H 801 .id 0) (H 802 .id 0))),
  (12, 1636, (BR (H 3 .id 3) (H 803 .id 0))),
  (12, 2404, (BR (H 804 .id 0) (H 805 .id 0))),
  (12, 1684, (BR (H 806 .id 0) (H 807 .id 0))),
  (12, 2452, (BR (H 808 .id 0) (H 809 .id 0))),
  (12, 1428, (BR (H 810 .id 0) (H 8 .id 0))),
  (12, 1332, (BR (H 810 .rev 0) (C 7 2))),
  (12, 3380, (BR (H 811 .id 0) (C 10 1))),
  (12, 820, (BR (C 10 1) (H 812 .id 0))),
  (12, 2868, (BR (H 813 .id 0) (H 802 .flipRev 0))),
  (12, 1204, (BR (H 4 .rev 2) (H 814 .id 0))),
  (12, 2764, (BR (C 7 2) (H 809 .flipRev 0))),
  (11, 420, (BR (C 9 1) (H 815 .id 0))),
  (11, 612, (BR (H 816 .id 0) (H 817 .id 0))),
  (11, 1636, (BR (H 818 .id 0) (C 9 1))),
  (11, 356, (BR (C 9 1) (H 819 .id 0))),
  (11, 1684, (BR (H 820 .id 0) (C 9 1))),
  (11, 404, (BR (C 9 1) (H 821 .id 0))),
  (11, 1428, (BR (H 822 .id 0) (H 5 .flipRev 1))),
  (11, 1332, (BR (H 823 .id 0) (H 824 .id 0))),
  (11, 820, (BR (H 825 .id 0) (H 826 .id 0))),
  (11, 1204, (BR (H 827 .id 0) (H 7 .id 0))),
  (11, 716, (BR (H 825 .rev 0) (H 828 .id 0)))
]

private theorem certM3Slice23_ok :
    checkSlice [M3_mask] certM3Tbl 805 certM3Slice23 = true := rfl

private def certM3Slice24 : List (ℕ × ℕ × DT) := [
  (10, 420, (BR (H 829 .id 0) (H 4 .id 0))),
  (10, 612, (BR (H 830 .id 0) (H 831 .id 0))),
  (10, 356, (BR (H 832 .id 0) (H 5 .id 0))),
  (10, 660, (BR (H 6 .id 0) (H 833 .id 0))),
  (10, 404, (BR (H 834 .id 0) (H 835 .id 0))),
  (10, 308, (BR (H 832 .rev 0) (H 836 .id 0))),
  (10, 820, (BR (H 837 .id 0) (C 8 1))),
  (10, 180, (BR (C 8 1) (H 838 .id 0))),
  (10, 692, (BR (C 5 2) (H 833 .flipRev 0))),
  (10, 332, (BR (H 834 .rev 0) (C 5 2))),
  (10, 716, (BR (H 839 .id 0) (H 831 .flipRev 0))),
  (9, 420, (BR (H 840 .id 0) (C 7 1))),
  (9, 100, (BR (C 7 1) (H 841 .id 0))),
  (9, 356, (BR (H 842 .id 0) (H 2 .id 0))),
  (9, 148, (BR (H 1 .rev 1) (H 843 .id 0))),
  (9, 404, (BR (H 844 .id 0) (C 7 1))),
  (9, 308, (BR (H 845 .id 0) (H 846 .id 0))),
  (9, 180, (BR (H 847 .id 0) (H 848 .id 0))),
  (9, 332, (BR (H 849 .id 0) (H 846 .flipRev 0))),
  (9, 204, (BR (H 3 .id 0) (H 850 .id 0))),
  (8, 164, (BR (H 1 .id 0) (H 851 .id 0))),
  (8, 100, (BR (H 852 .id 0) (H 853 .id 0))),
  (8, 148, (BR (H 854 .id 0) (H 855 .id 0))),
  (8, 52, (BR (C 6 1) (H 856 .id 0))),
  (8, 180, (BR (H 857 .id 0) (H 851 .flipRev 0))),
  (8, 76, (BR (H 852 .rev 0) (H 858 .id 0))),
  (8, 204, (BR (H 859 .id 0) (C 6 1))),
  (8, 172, (BR (C 3 2) (H 855 .flipRev 0))),
  (7, 36, (BR (H 0 .id 0) (H 860 .id 0))),
  (7, 100, (BR (H 861 .id 0) (C 5 1))),
  (7, 20, (BR (C 5 1) (H 862 .id 0))),
  (7, 52, (BR (H 863 .id 0) (H 864 .id 0))),
  (7, 76, (BR (H 865 .id 0) (H 866 .id 0))),
  (7, 44, (BR (H 863 .rev 0) (H 867 .id 0))),
  (6, 36, (BR (H 868 .id 0) (H 869 .id 0)))
]

private theorem certM3Slice24_ok :
    checkSlice [M3_mask] certM3Tbl 840 certM3Slice24 = true := rfl

private def certM3Slice25 : List (ℕ × ℕ × DT) := [
  (6, 20, (BR (H 870 .id 0) (C 1 2))),
  (6, 52, (BR (H 871 .id 0) (C 4 1))),
  (6, 12, (BR (C 4 1) (H 872 .id 0))),
  (6, 44, (BR (H 873 .id 0) (H 869 .flipRev 0))),
  (5, 4, (BR (C 3 1) (H 874 .id 0))),
  (5, 20, (BR (H 875 .id 0) (H 876 .id 0))),
  (5, 12, (BR (H 877 .id 0) (H 878 .id 0))),
  (5, 10, (BR (H 875 .rev 0) (C 0 2))),
  (4, 4, (BR (H 879 .id 0) (H 880 .id 0))),
  (4, 12, (BR (H 881 .id 0) (C 2 1))),
  (4, 10, (BR (H 882 .id 0) (H 880 .flipRev 0))),
  (3, 4, (BR (H 883 .id 0) (H 884 .id 0))),
  (3, 2, (BR (H 883 .rev 0) (H 885 .id 0))),
  (2, 0, (BR (C 0 1) (H 886 .id 0))),
  (2, 2, (BR (H 887 .id 0) (H 886 .flipRev 0))),
  (1, 0, (BR (H 888 .id 0) (H 889 .id 0)))
]

private theorem certM3Slice25_ok :
    checkSlice [M3_mask] certM3Tbl 875 certM3Slice25 = true := rfl

theorem certM3_dead_false : DeadAny [M3_mask] [false] := by
  have hall : ∀ i < 891, ∀ len bits, certM3Tbl.get i = some (len, bits) →
      DeadAny [M3_mask] (decodeBits len bits) := by
    apply deadAny_of_idx_lt [M3_mask] certM3Tbl 891
    intro i hi
    by_cases h0 : i < 35
    · exact hstep_of_checkSlice certM3Slice0_ok i (by omega) h0
    by_cases h1 : i < 70
    · exact hstep_of_checkSlice certM3Slice1_ok i (by omega) h1
    by_cases h2 : i < 105
    · exact hstep_of_checkSlice certM3Slice2_ok i (by omega) h2
    by_cases h3 : i < 140
    · exact hstep_of_checkSlice certM3Slice3_ok i (by omega) h3
    by_cases h4 : i < 175
    · exact hstep_of_checkSlice certM3Slice4_ok i (by omega) h4
    by_cases h5 : i < 210
    · exact hstep_of_checkSlice certM3Slice5_ok i (by omega) h5
    by_cases h6 : i < 245
    · exact hstep_of_checkSlice certM3Slice6_ok i (by omega) h6
    by_cases h7 : i < 280
    · exact hstep_of_checkSlice certM3Slice7_ok i (by omega) h7
    by_cases h8 : i < 315
    · exact hstep_of_checkSlice certM3Slice8_ok i (by omega) h8
    by_cases h9 : i < 350
    · exact hstep_of_checkSlice certM3Slice9_ok i (by omega) h9
    by_cases h10 : i < 385
    · exact hstep_of_checkSlice certM3Slice10_ok i (by omega) h10
    by_cases h11 : i < 420
    · exact hstep_of_checkSlice certM3Slice11_ok i (by omega) h11
    by_cases h12 : i < 455
    · exact hstep_of_checkSlice certM3Slice12_ok i (by omega) h12
    by_cases h13 : i < 490
    · exact hstep_of_checkSlice certM3Slice13_ok i (by omega) h13
    by_cases h14 : i < 525
    · exact hstep_of_checkSlice certM3Slice14_ok i (by omega) h14
    by_cases h15 : i < 560
    · exact hstep_of_checkSlice certM3Slice15_ok i (by omega) h15
    by_cases h16 : i < 595
    · exact hstep_of_checkSlice certM3Slice16_ok i (by omega) h16
    by_cases h17 : i < 630
    · exact hstep_of_checkSlice certM3Slice17_ok i (by omega) h17
    by_cases h18 : i < 665
    · exact hstep_of_checkSlice certM3Slice18_ok i (by omega) h18
    by_cases h19 : i < 700
    · exact hstep_of_checkSlice certM3Slice19_ok i (by omega) h19
    by_cases h20 : i < 735
    · exact hstep_of_checkSlice certM3Slice20_ok i (by omega) h20
    by_cases h21 : i < 770
    · exact hstep_of_checkSlice certM3Slice21_ok i (by omega) h21
    by_cases h22 : i < 805
    · exact hstep_of_checkSlice certM3Slice22_ok i (by omega) h22
    by_cases h23 : i < 840
    · exact hstep_of_checkSlice certM3Slice23_ok i (by omega) h23
    by_cases h24 : i < 875
    · exact hstep_of_checkSlice certM3Slice24_ok i (by omega) h24
    · exact hstep_of_checkSlice certM3Slice25_ok i (by omega) hi
  have hget : certM3Tbl.get 890 = some (1, 0) := rfl
  exact hall 890 (by omega) 1 0 hget

theorem M3_not_avoidable2 : ¬ Avoidable2 (maskToDigraph M3_mask) :=
  not_avoidable2_of_deadAny_false certM3_dead_false

end certM3Cert

end XYXAvoid
