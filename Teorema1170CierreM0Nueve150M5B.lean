import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Teorema #1170 de MILO (`cierre_algebraico_m0_nueve_150M_y_5B`)

Extracto autocontenido en Lean 4.36.0 + Mathlib de la Sección 8.81
(`FORMAL_N3/CierreAlgebraicoM0Nueve_8_81.lean`, líneas 195–230).
-/

namespace CuadradosMagicos3x3.Nivel3.Seccion8_81

theorem cierre_algebraico_m0_nueve_150M_y_5B
    (G d' G1 L0 N_star : ℕ)
    (hG_eq : G = d' * G1)
    (hG1_lo : 41761 ≤ G1)
    (hd5 : 5 ≤ d')
    (hd29 : ¬ 5 ∣ G → 29 ≤ d')
    (hN : G ^ 2 + 8 * L0 ^ 2 = 289 * N_star) :
    150863419 ≤ N_star ∧
    ((N_star % 5 = 1 ∨ N_star % 5 = 4) → 5075045408 ≤ N_star) := by
  have hG2_le : G ^ 2 ≤ 289 * N_star := by omega
  have hG_ge5 : 208805 ≤ G := by
    have := Nat.mul_le_mul hd5 hG1_lo
    omega
  have hN150 : 150863419 ≤ N_star := by
    have hsq : 208805 ^ 2 ≤ G ^ 2 := Nat.pow_le_pow_left hG_ge5 2
    omega
  refine ⟨hN150, ?_⟩
  intro hN5
  have h5G : ¬ 5 ∣ G := by
    intro h5
    have h5G2 : 5 ∣ G ^ 2 := dvd_pow h5 (by norm_num)
    have hmod5 : (G ^ 2 + 8 * L0 ^ 2) % 5 = (289 * N_star) % 5 := congrArg (· % 5) hN
    have hG2m : G ^ 2 % 5 = 0 := Nat.mod_eq_zero_of_dvd h5G2
    have hL2 : L0 ^ 2 % 5 = 0 ∨ L0 ^ 2 % 5 = 1 ∨ L0 ^ 2 % 5 = 4 := by
      have hm : L0 % 5 < 5 := Nat.mod_lt L0 (by norm_num)
      have hsq : L0 ^ 2 % 5 = (L0 % 5) * (L0 % 5) % 5 := by
        rw [sq, Nat.mul_mod]
      rw [hsq]
      interval_cases (L0 % 5) <;> norm_num
    omega
  have hd29' : 29 ≤ d' := hd29 h5G
  have hG_ge29 : 1211069 ≤ G := by
    have := Nat.mul_le_mul hd29' hG1_lo
    omega
  have hsq : 1211069 ^ 2 ≤ G ^ 2 := Nat.pow_le_pow_left hG_ge29 2
  omega

#print axioms cierre_algebraico_m0_nueve_150M_y_5B

end CuadradosMagicos3x3.Nivel3.Seccion8_81
