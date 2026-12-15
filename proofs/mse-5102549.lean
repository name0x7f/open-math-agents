import OMAStatements.S_mse_5102549

open Real Set
open OMA.S_mse_5102549

theorem OMA.solution : type_of% @OMA.S_mse_5102549.main := by
  intro rho hcont hper r hr hmin
  let f : ℝ → ℝ := fun t => rho (t + π / 2) - rho t
  have hf : Continuous f :=
    (hcont.comp (continuous_id.add continuous_const)).sub hcont
  have hpi : rho π = rho 0 := by simpa using hper 0
  have hhalf : f (π / 2) = -f 0 := by
    unfold f
    simp only [zero_add]
    rw [show π / 2 + π / 2 = π by ring, hpi]
    ring
  obtain ⟨t, ht⟩ : ∃ t : ℝ, f t = 0 := by
    rcases lt_trichotomy (f 0) 0 with hlt | heq | hgt
    · have hpos : 0 < f (π / 2) := by linarith
      have hle : (0 : ℝ) ≤ π / 2 := le_of_lt (half_pos pi_pos)
      have hmem : (0 : ℝ) ∈ Ioo (f 0) (f (π / 2)) := ⟨hlt, hpos⟩
      obtain ⟨t, -, hft⟩ := intermediate_value_Ioo hle hf.continuousOn hmem
      exact ⟨t, hft⟩
    · exact ⟨0, heq⟩
    · have hneg : f (π / 2) < 0 := by linarith
      have hle : (0 : ℝ) ≤ π / 2 := le_of_lt (half_pos pi_pos)
      have hmem : (0 : ℝ) ∈ Ioo (f (π / 2)) (f 0) := ⟨hneg, hgt⟩
      obtain ⟨t, -, hft⟩ := intermediate_value_Ioo' hle hf.continuousOn hmem
      exact ⟨t, hft⟩
  have hrad : rho (t + π / 2) = rho t := by
    have hsub : rho (t + π / 2) - rho t = 0 := by simpa [f] using ht
    linarith
  have hradPi : rho (t + π) = rho t := hper t
  have hshift : (t + π / 2) + π = t + 3 * π / 2 := by ring
  have hrad3 : rho (t + 3 * π / 2) = rho t := by
    rw [← hshift, hper (t + π / 2), hrad]
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · apply Prod.ext
    · dsimp [point, quarterTurn]
      rw [hrad, cos_add_pi_div_two]
      ring
    · dsimp [point, quarterTurn]
      rw [hrad, sin_add_pi_div_two]
  · apply Prod.ext
    · dsimp [point, quarterTurn]
      rw [hrad, hradPi, sin_add_pi_div_two, cos_add_pi]
      ring
    · dsimp [point, quarterTurn]
      rw [hrad, hradPi, cos_add_pi_div_two, sin_add_pi]
  · apply Prod.ext
    · dsimp [point, quarterTurn]
      have harg : t + 3 * π / 2 = (t + π) + π / 2 := by ring
      rw [hrad3, hradPi, harg, cos_add_pi_div_two, sin_add_pi]
      ring
    · dsimp [point, quarterTurn]
      have harg : t + 3 * π / 2 = (t + π) + π / 2 := by ring
      rw [hrad3, hradPi, harg, sin_add_pi_div_two, cos_add_pi]
  · have hsq : sqDist (point rho t) (point rho (t + π / 2)) = 2 * rho t ^ 2 := by
      dsimp [sqDist, point]
      rw [hrad, cos_add_pi_div_two, sin_add_pi_div_two]
      nlinarith [sin_sq_add_cos_sq t]
    have hr0 : 0 ≤ r := le_of_lt hr
    have hsqle : r ^ 2 ≤ rho t ^ 2 := pow_le_pow_left₀ hr0 (hmin t) 2
    linarith
