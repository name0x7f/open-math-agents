import OMAStatements.S_mo_280908

theorem OMA.solution : type_of% @OMA.S_mo_280908.main := by
  intro a b c d hac hbd had hbc
  unfold OMA.S_mo_280908.cr
  have hac0 : (a - c : ℚ) ≠ 0 := sub_ne_zero.mpr hac
  have hbd0 : (b - d : ℚ) ≠ 0 := sub_ne_zero.mpr hbd
  have had0 : (a - d : ℚ) ≠ 0 := sub_ne_zero.mpr had
  have hbc0 : (b - c : ℚ) ≠ 0 := sub_ne_zero.mpr hbc
  field_simp [hac0, hbd0, had0, hbc0]
