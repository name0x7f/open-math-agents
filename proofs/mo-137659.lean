import OMAStatements.S_mo_137659

theorem OMA.solution : type_of% @OMA.S_mo_137659.main := by
  ext q
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    have hx : (q.1 ^ 2 - 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (q.2 ^ 2 - 1), h]
    have hy : (q.2 ^ 2 - 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (q.1 ^ 2 - 1), h]
    have hx1 : q.1 ^ 2 = 1 := by nlinarith
    have hy1 : q.2 ^ 2 = 1 := by nlinarith
    rcases sq_eq_one_iff.mp hx1 with hx | hx <;>
      rcases sq_eq_one_iff.mp hy1 with hy | hy <;>
      simp [Prod.ext_iff, hx, hy]
  · rintro (rfl | rfl | rfl | rfl) <;> norm_num
