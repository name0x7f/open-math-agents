import OMAStatements.S_mo_476159
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Order.Monotone.Basic
import Mathlib.Data.Fin.SuccPred

open OMA.S_mo_476159

theorem OMA.solution : type_of% @OMA.S_mo_476159.main := by
  intro σ σ' hσ hσ'
  constructor
  · constructor
    · exact lt_min hσ hσ'
    · intro x hx
      unfold switchDiff
      split_ifs
      · exact ⟨min_le_left σ σ', le_max_left σ σ'⟩
      · exact ⟨min_le_right σ σ', le_max_right σ σ'⟩
  · constructor
    · intro x hx
      unfold switchDiff
      split_ifs with h1 h0
      · exact (not_lt.mpr (le_trans hx zero_le_one) h1).elim
      · exact (not_lt.mpr hx h0).elim
      · rfl
    · intro n x hx0 hxm
      have hpos : ∀ i : Fin (n + 1), 0 < x i := by
        intro i
        exact lt_of_lt_of_le hx0 (hxm.monotone (Fin.zero_le i))
      have ha : ∀ i : Fin (n + 1), switchDiff σ σ' (x i) = if 1 < x i then σ else σ' := by
        intro i
        unfold switchDiff
        split_ifs with h1 h0
        · rfl
        · rfl
        · exact absurd (hpos i) h0
      have hterm : ∀ k : Fin n,
          |switchDiff σ σ' (x k.succ) - switchDiff σ σ' (x k.castSucc)| =
            if ¬ 1 < x k.castSucc ∧ 1 < x k.succ then |σ - σ'| else 0 := by
        intro k
        rw [ha k.succ, ha k.castSucc]
        by_cases hL : 1 < x k.castSucc
        · have hR : 1 < x k.succ := lt_trans hL (hxm k.castSucc_lt_succ)
          simp [hL, hR, sub_self, abs_zero]
        · by_cases hR : 1 < x k.succ
          · simp [hL, hR]
          · simp [hL, hR, sub_self, abs_zero]
      let P : Fin n → Prop := fun k => ¬ 1 < x k.castSucc ∧ 1 < x k.succ
      let s : Finset (Fin n) := Finset.univ.filter P
      have hsum :
          (∑ k : Fin n, |switchDiff σ σ' (x k.succ) - switchDiff σ σ' (x k.castSucc)|) =
            Finset.card s • |σ - σ'| := by
        trans (∑ k : Fin n, if P k then |σ - σ'| else 0)
        · refine Finset.sum_congr rfl ?_
          intro k _
          exact hterm k
        · rw [← Finset.sum_filter, Finset.sum_const]
      have hsle : Finset.card s ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        have hPa := (Finset.mem_filter.mp ha).2
        have hPb := (Finset.mem_filter.mp hb).2
        rcases lt_trichotomy a b with hab | hab | hab
        · have hle : a.succ ≤ b.castSucc := Fin.succ_le_castSucc_iff.mpr hab
          exact (hPb.1 (lt_of_lt_of_le hPa.2 (hxm.monotone hle))).elim
        · exact hab
        · have hle : b.succ ≤ a.castSucc := Fin.succ_le_castSucc_iff.mpr hab
          exact (hPa.1 (lt_of_lt_of_le hPb.2 (hxm.monotone hle))).elim
      constructor
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsle with h0 | h1
        · rw [hsum, h0, zero_nsmul]
          exact abs_nonneg _
        · rw [hsum, h1, one_nsmul]
      · intro hx0le hlast
        have hsne : s.Nonempty := by
          let t : Finset (Fin (n + 1)) := Finset.univ.filter (fun i => 1 < x i)
          have ht : t.Nonempty := by
            refine ⟨Fin.last n, ?_⟩
            simp [t, Finset.mem_filter, hlast]
          obtain ⟨i, hi, hmin⟩ :=
            Finset.exists_min_image t (fun i : Fin (n + 1) => (i : ℕ)) ht
          have hiP : 1 < x i := (Finset.mem_filter.mp hi).2
          have hi_ne : i ≠ 0 := by
            intro hiz
            exact not_lt.mpr hx0le (by simpa [hiz] using hiP)
          obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hi_ne
          refine ⟨j, ?_⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_, hiP⟩
          intro hlt
          have hmem : j.castSucc ∈ t := by
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, hlt⟩
          have hleN : (j.succ : ℕ) ≤ j.castSucc := hmin j.castSucc hmem
          simp only [Fin.val_succ, Fin.val_castSucc] at hleN
          omega
        have hcard : Finset.card s = 1 := by
          have hposcard : 0 < Finset.card s := Finset.card_pos.mpr hsne
          omega
        rw [hsum, hcard, one_nsmul]
