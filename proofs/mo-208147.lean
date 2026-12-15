import OMAStatements.S_mo_208147

theorem OMA.solution : type_of% @OMA.S_mo_208147.main := by
  intro a b n
  constructor
  · rintro ⟨x, y, h⟩
    exact (Int.gcd_dvd_iff).2 ⟨x, y, h.symm⟩
  · intro h
    obtain ⟨x, y, hxy⟩ := (Int.gcd_dvd_iff).1 h
    exact ⟨x, y, hxy.symm⟩
