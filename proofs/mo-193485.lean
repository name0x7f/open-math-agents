import OMAStatements.S_mo_193485

theorem OMA.solution : type_of% @OMA.S_mo_193485.main := by
  constructor
  · intro c r hr h
    have h0 := abs_lt.mp h.1
    have h1 := abs_lt.mp h.2
    linarith
  · intro r hr
    exact ⟨0, 1, by simpa using hr, by simpa using hr⟩
