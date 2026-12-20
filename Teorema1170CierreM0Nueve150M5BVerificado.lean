import Teorema1170CierreM0Nueve150M5B
import Mathlib.Data.Nat.GCD.Basic

/-!
# Teorema #1170 de MILO — Extensión estructural, clasificación mod 5, escalera y necesidad

Motores formales complementarios en Lean 4.36.0 + Mathlib para el Teorema `#1170`
(`cierre_algebraico_m0_nueve_150M_y_5B`, Sección 8.81):
1. `clasificacion_exacta_mod5_m0_nueve`: clasificación completa de `G² + 8 L₀² = 289 N_*`
   módulo 5 bajo `5 ∣ G` y `Nat.Coprime G N_*` (`N_* % 5 ∈ {2, 3}`).
2. `optimalidad_cotas_150M_y_5B`: saturación aritmética exacta de los dos techos
   `150.863.419` (resto `223`) y `5.075.045.408` (resto `138`).
3. `escalera_cierre_37_y_41_y_contrapositivo_1170`: ascenso algebraico a `d' ≥ 37`
   (`N_* ≥ 8.261.280.812`) y `d' ≥ 41` (`N_* ≥ 10.144.056.279`), más la forma
   contrapositiva que cierra todo `N_* ≤ 150.863.418`.
4. `necesidad_hipotesis_teorema_1170`: testigos exactos de necesidad de `N_* % 5 ∈ {1, 4}`
   (`N_* = 150.865.497`, `N_* % 5 = 2`) y de `41761 ≤ G₁` (`N_* = 1.857`).
5. `teorema_1170_maestro`: síntesis unificada del Teorema `#1170` y sus motores.
-/

namespace Teorema1170CierreM0Nueve150M5BVerificado

open CuadradosMagicos3x3.Nivel3.Seccion8_81

/-- Motor 1: Clasificación exacta módulo 5 de `G² + 8 L₀² = 289 N_*` cuando `5 ∣ G`. -/
theorem clasificacion_exacta_mod5_m0_nueve
    (G L0 N_star : ℕ) (hN : G ^ 2 + 8 * L0 ^ 2 = 289 * N_star) :
    (5 ∣ G → N_star % 5 = 0 ∨ N_star % 5 = 2 ∨ N_star % 5 = 3) ∧
    (5 ∣ G → Nat.Coprime G N_star → N_star % 5 = 2 ∨ N_star % 5 = 3) := by
  have haux : 5 ∣ G → N_star % 5 = 0 ∨ N_star % 5 = 2 ∨ N_star % 5 = 3 := by
    intro h5
    have h5G2 : 5 ∣ G ^ 2 := dvd_pow h5 (by norm_num)
    have hmod5 : (G ^ 2 + 8 * L0 ^ 2) % 5 = (289 * N_star) % 5 := congrArg (· % 5) hN
    have hG2m : G ^ 2 % 5 = 0 := Nat.mod_eq_zero_of_dvd h5G2
    have hL2 : L0 ^ 2 % 5 = 0 ∨ L0 ^ 2 % 5 = 1 ∨ L0 ^ 2 % 5 = 4 := by
      have hm : L0 % 5 < 5 := Nat.mod_lt L0 (by norm_num)
      have hsq : L0 ^ 2 % 5 = (L0 % 5) * (L0 % 5) % 5 := by rw [sq, Nat.mul_mod]
      rw [hsq]; interval_cases (L0 % 5) <;> norm_num
    omega
  refine ⟨haux, ?_⟩
  intro h5 hcop
  have h5notN : ¬ 5 ∣ N_star := by
    intro h5N
    have h51 : 5 ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd h5 h5N
    have := Nat.le_of_dvd (by decide) h51
    omega
  have hN0 : N_star % 5 ≠ 0 := fun h0 => h5notN (Nat.dvd_of_mod_eq_zero h0)
  rcases haux h5 with h0 | h2 | h3
  · exact absurd h0 hN0
  · exact Or.inl h2
  · exact Or.inr h3

/-- Motor 2: Saturación aritmética exacta de los techos `150.863.419` y `5.075.045.408`. -/
theorem optimalidad_cotas_150M_y_5B :
    (5 * 41761 = 208805 ∧
     208805 ^ 2 = 289 * 150863418 + 223 ∧
     289 * 150863418 < 208805 ^ 2 ∧ 208805 ^ 2 < 289 * 150863419) ∧
    (29 * 41761 = 1211069 ∧
     1211069 ^ 2 = 289 * 5075045407 + 138 ∧
     289 * 5075045407 < 1211069 ^ 2 ∧ 1211069 ^ 2 < 289 * 5075045408) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
          ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

/-- Motor 3: Escalera algebraica (`d' ≥ 37` y `d' ≥ 41`) y contrapositivo de cierre hasta `150.863.418`. -/
theorem escalera_cierre_37_y_41_y_contrapositivo_1170
    (G d' G1 L0 N_star : ℕ)
    (hG_eq : G = d' * G1)
    (hG1_lo : 41761 ≤ G1)
    (hN : G ^ 2 + 8 * L0 ^ 2 = 289 * N_star) :
    (37 ≤ d' → 8261280812 ≤ N_star) ∧
    (41 ≤ d' → 10144056279 ≤ N_star) ∧
    (N_star ≤ 150863418 → ¬ 5 ≤ d') := by
  have hG2_le : G ^ 2 ≤ 289 * N_star := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro hd37
    have hG37 : 1545157 ≤ G := by have := Nat.mul_le_mul hd37 hG1_lo; omega
    have hsq : 1545157 ^ 2 ≤ G ^ 2 := Nat.pow_le_pow_left hG37 2
    omega
  · intro hd41
    have hG41 : 1712201 ≤ G := by have := Nat.mul_le_mul hd41 hG1_lo; omega
    have hsq : 1712201 ^ 2 ≤ G ^ 2 := Nat.pow_le_pow_left hG41 2
    omega
  · intro hle hd5
    have hG5 : 208805 ≤ G := by have := Nat.mul_le_mul hd5 hG1_lo; omega
    have hsq : 208805 ^ 2 ≤ G ^ 2 := Nat.pow_le_pow_left hG5 2
    omega

/-- Motor 4: Testigos exactos de necesidad de `N_* % 5 ∈ {1, 4}` y de `41761 ≤ G₁`. -/
theorem necesidad_hipotesis_teorema_1170 :
    -- Sin (N_* % 5 ∈ {1, 4}): G = 5·41761 = 208805, L0 = 274, N_* = 150865497 (N_* % 5 = 2 < 5075045408)
    (208805 = 5 * 41761 ∧ 41761 ≤ 41761 ∧ 5 ≤ 5 ∧
     208805 ^ 2 + 8 * 274 ^ 2 = 289 * 150865497 ∧
     150865497 % 5 = 2 ∧ 150863419 ≤ 150865497 ∧ 150865497 < 5075045408) ∧
    -- Sin (41761 ≤ G1): G = 5·1 = 5, L0 = 259, N_* = 1857 (< 150863419)
    (5 = 5 * 1 ∧ 1 < 41761 ∧ 5 ≤ 5 ∧
     5 ^ 2 + 8 * 259 ^ 2 = 289 * 1857 ∧ 1857 < 150863419) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
          ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

/-- Teorema Maestro `#1170`: síntesis unificada del Teorema `#1170` de MILO y sus motores estructurales. -/
theorem teorema_1170_maestro
    (G d' G1 L0 N_star : ℕ)
    (hG_eq : G = d' * G1)
    (hG1_lo : 41761 ≤ G1)
    (hd5 : 5 ≤ d')
    (hd29 : ¬ 5 ∣ G → 29 ≤ d')
    (hN : G ^ 2 + 8 * L0 ^ 2 = 289 * N_star) :
    (150863419 ≤ N_star ∧ ((N_star % 5 = 1 ∨ N_star % 5 = 4) → 5075045408 ≤ N_star)) ∧
    (5 ∣ G → N_star % 5 = 0 ∨ N_star % 5 = 2 ∨ N_star % 5 = 3) ∧
    (37 ≤ d' → 8261280812 ≤ N_star) ∧
    (41 ≤ d' → 10144056279 ≤ N_star) := by
  have hbase := cierre_algebraico_m0_nueve_150M_y_5B G d' G1 L0 N_star hG_eq hG1_lo hd5 hd29 hN
  have hmod5 := (clasificacion_exacta_mod5_m0_nueve G L0 N_star hN).1
  have hesc := escalera_cierre_37_y_41_y_contrapositivo_1170 G d' G1 L0 N_star hG_eq hG1_lo hN
  exact ⟨hbase, hmod5, hesc.1, hesc.2.1⟩

#print axioms clasificacion_exacta_mod5_m0_nueve
#print axioms optimalidad_cotas_150M_y_5B
#print axioms escalera_cierre_37_y_41_y_contrapositivo_1170
#print axioms necesidad_hipotesis_teorema_1170
#print axioms teorema_1170_maestro

end Teorema1170CierreM0Nueve150M5BVerificado
