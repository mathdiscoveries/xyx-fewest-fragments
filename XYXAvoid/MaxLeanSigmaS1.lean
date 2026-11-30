/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XYXAvoid.MaxLeanSigmaS1P0
public import XYXAvoid.MaxLeanSigmaS1P1
public import XYXAvoid.MaxLeanSigmaS1P2
public import XYXAvoid.MaxLeanSigmaS1P3
public import XYXAvoid.MaxLeanSigmaS1P4
public import XYXAvoid.MaxLeanSigmaS1P5
public import XYXAvoid.MaxLeanSigmaS1P6
public import XYXAvoid.MaxLeanSigmaS1P7
public import XYXAvoid.MaxLeanSigmaS1P8
public import XYXAvoid.MaxLeanSigmaS1P9
public import XYXAvoid.MaxLeanSigmaS1P10
public import XYXAvoid.MaxLeanSigmaS1P11
public import XYXAvoid.MaxLeanSigmaS1P12
public import XYXAvoid.MaxLeanSigmaS1P13
public import XYXAvoid.MaxLeanSigmaS1P14
public import XYXAvoid.MaxLeanSigmaS1P15
public import XYXAvoid.MaxLeanSigmaS1P16
public import XYXAvoid.MaxLeanSigmaS1P17
public import XYXAvoid.MaxLeanSigmaS1P18
public import XYXAvoid.MaxLeanSigmaS1P19
public import XYXAvoid.MaxLeanSigmaS1P20
public import XYXAvoid.MaxLeanSigmaS1P21
public import XYXAvoid.MaxLeanSigmaS1P22
public import XYXAvoid.MaxLeanSigmaS1P23
public import XYXAvoid.MaxLeanSigmaS1P24
public import XYXAvoid.MaxLeanSigmaS1P25
public import XYXAvoid.MaxLeanSigmaS1P26
public import XYXAvoid.MaxLeanSigmaS1P27
public import XYXAvoid.MaxLeanSigmaS1P28
public import XYXAvoid.MaxLeanSigmaS1P29
public import XYXAvoid.MaxLeanSigmaS1P30
public import XYXAvoid.MaxLeanSigmaS1P31
public import XYXAvoid.MaxLeanSigmaS1P32
public import XYXAvoid.MaxLeanSigmaS1P33
public import XYXAvoid.MaxLeanSigmaS1P34
public import XYXAvoid.MaxLeanSigmaS1P35
public import XYXAvoid.MaxLeanSigmaS1P36
public import XYXAvoid.MaxLeanSigmaS1P37
public import XYXAvoid.MaxLeanSigmaS1P38

import Mathlib.Tactic

/-!
# Pure-Kernel Proof of `AvoidsDigraphInf S1 W_sigma` (2829 states)
-/

@[expose] public section

namespace XYXAvoid

theorem W_sigma_avoids_S1 : AvoidsDigraphInf S1_graph W_sigma := by
  apply avoids_W_sigma_of_cert S1_mask certSigmaS1Tbl 2829
  · intro i hi
    by_cases h0 : i < 1926
    · 
      by_cases h1 : i < 705
      · 
        by_cases h2 : i < 488
        · 
          by_cases h3 : i < 208
          · 
            by_cases h4 : i < 96
            · exact sigmaS1P0_ok i (by omega) (by omega)
            · exact sigmaS1P1_ok i (by omega) (by omega)
          · 
            by_cases h5 : i < 369
            · exact sigmaS1P2_ok i (by omega) (by omega)
            · exact sigmaS1P3_ok i (by omega) (by omega)
        · 
          by_cases h6 : i < 504
          · 
            by_cases h7 : i < 503
            · exact sigmaS1P4_ok i (by omega) (by omega)
            · exact sigmaS1P5_ok i (by omega) (by omega)
          · 
            by_cases h8 : i < 544
            · exact sigmaS1P6_ok i (by omega) (by omega)
            · 
              by_cases h9 : i < 606
              · exact sigmaS1P7_ok i (by omega) (by omega)
              · exact sigmaS1P8_ok i (by omega) (by omega)
      · 
        by_cases h10 : i < 1406
        · 
          by_cases h11 : i < 1048
          · 
            by_cases h12 : i < 879
            · exact sigmaS1P9_ok i (by omega) (by omega)
            · exact sigmaS1P10_ok i (by omega) (by omega)
          · 
            by_cases h13 : i < 1154
            · exact sigmaS1P11_ok i (by omega) (by omega)
            · 
              by_cases h14 : i < 1269
              · exact sigmaS1P12_ok i (by omega) (by omega)
              · exact sigmaS1P13_ok i (by omega) (by omega)
        · 
          by_cases h15 : i < 1603
          · 
            by_cases h16 : i < 1483
            · exact sigmaS1P14_ok i (by omega) (by omega)
            · exact sigmaS1P15_ok i (by omega) (by omega)
          · 
            by_cases h17 : i < 1735
            · exact sigmaS1P16_ok i (by omega) (by omega)
            · 
              by_cases h18 : i < 1810
              · exact sigmaS1P17_ok i (by omega) (by omega)
              · exact sigmaS1P18_ok i (by omega) (by omega)
    · 
      by_cases h19 : i < 2115
      · 
        by_cases h20 : i < 2006
        · 
          by_cases h21 : i < 1974
          · 
            by_cases h22 : i < 1927
            · exact sigmaS1P19_ok i (by omega) (by omega)
            · exact sigmaS1P20_ok i (by omega) (by omega)
          · 
            by_cases h23 : i < 1975
            · exact sigmaS1P21_ok i (by omega) (by omega)
            · 
              by_cases h24 : i < 2005
              · exact sigmaS1P22_ok i (by omega) (by omega)
              · exact sigmaS1P23_ok i (by omega) (by omega)
        · 
          by_cases h25 : i < 2038
          · 
            by_cases h26 : i < 2037
            · exact sigmaS1P24_ok i (by omega) (by omega)
            · exact sigmaS1P25_ok i (by omega) (by omega)
          · 
            by_cases h27 : i < 2067
            · exact sigmaS1P26_ok i (by omega) (by omega)
            · 
              by_cases h28 : i < 2068
              · exact sigmaS1P27_ok i (by omega) (by omega)
              · exact sigmaS1P28_ok i (by omega) (by omega)
      · 
        by_cases h29 : i < 2341
        · 
          by_cases h30 : i < 2140
          · 
            by_cases h31 : i < 2116
            · exact sigmaS1P29_ok i (by omega) (by omega)
            · exact sigmaS1P30_ok i (by omega) (by omega)
          · 
            by_cases h32 : i < 2186
            · exact sigmaS1P31_ok i (by omega) (by omega)
            · 
              by_cases h33 : i < 2287
              · exact sigmaS1P32_ok i (by omega) (by omega)
              · exact sigmaS1P33_ok i (by omega) (by omega)
        · 
          by_cases h34 : i < 2500
          · 
            by_cases h35 : i < 2416
            · exact sigmaS1P34_ok i (by omega) (by omega)
            · exact sigmaS1P35_ok i (by omega) (by omega)
          · 
            by_cases h36 : i < 2591
            · exact sigmaS1P36_ok i (by omega) (by omega)
            · 
              by_cases h37 : i < 2680
              · exact sigmaS1P37_ok i (by omega) (by omega)
              · exact sigmaS1P38_ok i (by omega) (by omega)
  · exact binMap_keys_lt_of_check certSigmaS1Tbl_keys_lt
  · exact certSigmaS1Tbl_get0
  · refine ⟨rfl, ?_⟩
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, 1, ⟨by decide, rfl⟩, rfl⟩
    · exact ⟨0, 2, ⟨by decide, rfl⟩, rfl⟩
    · exact ⟨0, 3, ⟨by decide, rfl⟩, rfl⟩
    · exact ⟨1, 0, ⟨by decide, rfl⟩, rfl⟩
    · exact ⟨1, 2, ⟨by decide, rfl⟩, rfl⟩
    · exact ⟨1, 3, ⟨by decide, rfl⟩, rfl⟩
    · exact ⟨2, 0, ⟨by decide, rfl⟩, rfl⟩
    · exact ⟨2, 1, ⟨by decide, rfl⟩, rfl⟩
    · exact ⟨2, 3, ⟨by decide, rfl⟩, rfl⟩

end XYXAvoid
