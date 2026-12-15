import OMAStatements.S_mo_230490

theorem OMA.solution : type_of% @OMA.S_mo_230490.main := by
  intro K _ a x y ha
  constructor
  · intro hxy
    have hx : x ≠ 0 := by
      intro hx0
      rw [hx0, zero_mul] at hxy
      exact ha hxy.symm
    refine ⟨hx, ?_⟩
    rw [← mul_div_cancel_left₀ y hx, hxy]
  · rintro ⟨hx, rfl⟩
    exact mul_div_cancel₀ a hx
