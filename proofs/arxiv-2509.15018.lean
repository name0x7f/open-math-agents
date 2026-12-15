import OMAStatements.S_arxiv_2509_15018

open OMA.S_arxiv_2509_15018 Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2509_15018.main) := by
  intro hex
  obtain ⟨_, _, _, _, _, hcomm⟩ := hex
  have hsig : sigma h = -h := by
    simp [sigma, h, coe_eval₂RingHom, eval₂_C, eval₂_X, RingHom.comp_apply]
  have hhom : homogeneous true h := by
    rw [homogeneous, hsig, signed]
    simp
  have hneg : h * h = -(h * h) := by
    simpa [signed] using hcomm true true h h hhom hhom
  have hzero : (2 : A) * h ^ 2 = 0 := by
    have hsum : -(h * h) + h * h = 0 := neg_add_cancel (h * h)
    have : h * h + h * h = 0 := by simpa [← hneg] using hsum
    simpa [two_mul, pow_two] using this
  have hsq : h ^ 2 = C ((X : Polynomial ℤ) ^ 2) := by
    simp [h, pow_two]
  have hcast : (2 : A) = C (2 : Polynomial ℤ) := (C_eq_natCast 2).symm
  have hmul : (2 : A) * h ^ 2 = C ((2 : Polynomial ℤ) * (X : Polynomial ℤ) ^ 2) := by
    rw [hsq, hcast, C_mul]
  have hinner : coeff ((2 : Polynomial ℤ) * (X : Polynomial ℤ) ^ 2) 2 = 2 := by
    simp [coeff_X_pow]
  have houter : coeff ((2 : A) * h ^ 2) 0 = (2 : Polynomial ℤ) * (X : Polynomial ℤ) ^ 2 := by
    rw [hmul, coeff_C]
    simp
  have hconst : (2 : Polynomial ℤ) * (X : Polynomial ℤ) ^ 2 = 0 := by
    rw [← houter]
    simp [hzero]
  have : (2 : ℤ) = 0 := by
    have hco := congrArg (fun p : Polynomial ℤ => coeff p 2) hconst
    simp [hinner] at hco
  exact two_ne_zero this
