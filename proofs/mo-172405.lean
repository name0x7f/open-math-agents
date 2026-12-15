import OMAStatements.S_mo_172405

open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_172405.main := by
  intro G _ A x hx
  refine Set.mem_mul.mpr ⟨x * x⁻¹, Set.mem_mul.mpr ⟨x, hx, x⁻¹, Set.inv_mem_inv.mpr hx, rfl⟩,
    x, hx, by group⟩
