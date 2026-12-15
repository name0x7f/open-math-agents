import OMAStatements.S_arxiv_2303_05723

open SimpleGraph Walk

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_05723.main := by
  classical
  intro V _ G hconn hsplit
  haveI : DecidableEq V := Classical.decEq V
  haveI : Nonempty V := hconn.nonempty
  obtain ⟨K, hK, hind⟩ := hsplit
  rcases K.eq_empty_or_nonempty with hKe | ⟨r, hr⟩
  · have hsing : ∀ x y : V, x = y := by
      intro x y
      by_contra hne
      obtain ⟨p⟩ := hconn x y
      obtain ⟨w, hw, _, _⟩ := exists_eq_cons_of_ne hne p
      exact hind x (by simp [hKe]) w (by simp [hKe]) hw
    haveI : Subsingleton V := ⟨hsing⟩
    refine ⟨G, le_rfl, IsTree.of_subsingleton, ?_⟩
    intro x y hxy
    exact (hxy.ne (Subsingleton.elim x y)).elim
  · have hnbr : ∀ u : V, u ∉ K → ∃ w, w ∈ K ∧ G.Adj u w := by
      intro u hu
      have hne : u ≠ r := by
        intro heq
        exact hu (heq ▸ hr)
      obtain ⟨p⟩ := hconn u r
      obtain ⟨w, hw, _, _⟩ := exists_eq_cons_of_ne hne p
      have hwK : w ∈ K := by
        by_contra hwout
        exact hind u (by simpa using hu) w (by simpa using hwout) hw
      exact ⟨w, hwK, hw⟩
    let parent : V → V := fun u =>
      if hu : u ∈ K then r else Classical.choose (hnbr u hu)
    have parent_of_mem : ∀ u, u ∈ K → parent u = r := by
      intro u hu
      simp [parent, hu]
    have parent_mem : ∀ u, parent u ∈ K := by
      intro u
      by_cases hu : u ∈ K
      · simp [parent, hu, hr]
      · simpa [parent, hu] using (Classical.choose_spec (hnbr u hu)).1
    have parent_adj : ∀ u, u ∉ K → G.Adj u (parent u) := by
      intro u hu
      simpa [parent, hu] using (Classical.choose_spec (hnbr u hu)).2
    let T : SimpleGraph V := SimpleGraph.fromRel (fun a b => parent a = b)
    have hle : T ≤ G := by
      intro a b hab
      rw [fromRel_adj] at hab
      rcases hab with ⟨hne, hpar | hpar⟩
      · by_cases ha : a ∈ K
        · have hb : b = r := Eq.symm (by simpa [parent_of_mem a ha] using hpar)
          rw [hb] at hne ⊢
          exact hK ha hr hne
        · exact Eq.mp (by rw [hpar]) (parent_adj a ha)
      · by_cases hb : b ∈ K
        · have ha : a = r := Eq.symm (by simpa [parent_of_mem b hb] using hpar)
          rw [ha] at hne ⊢
          exact adj_symm G (hK hb hr (Ne.symm hne))
        · have hGa : G.Adj b a := by
            have h := parent_adj b hb
            rwa [hpar] at h
          exact adj_symm G hGa
    let rank : V → ℕ := fun u =>
      if u = r then 0 else if parent u = r then 1 else 2
    have rank_zero : ∀ {u}, u = r → rank u = 0 := by
      intro u hu
      unfold rank
      rw [if_pos hu]
    have rank_one : ∀ {u}, u ≠ r → parent u = r → rank u = 1 := by
      intro u hu hp
      unfold rank
      rw [if_neg hu, if_pos hp]
    have rank_two : ∀ {u}, u ≠ r → parent u ≠ r → rank u = 2 := by
      intro u hu hp
      unfold rank
      rw [if_neg hu, if_neg hp]
    have rank_parent_lt : ∀ {a b}, parent a = b → a ≠ b → rank b < rank a := by
      intro a b hb hne
      have ha_ne : a ≠ r := by
        intro har
        apply hne
        rw [har]
        rw [har] at hb
        rwa [parent_of_mem r hr] at hb
      have hb_mem : b ∈ K := by
        rw [← hb]
        exact parent_mem a
      by_cases hbr : b = r
      · rw [rank_zero hbr, rank_one ha_ne (hb.trans hbr)]
        omega
      · have hparentb : parent b = r := parent_of_mem b hb_mem
        have hpa : parent a ≠ r := by
          rw [hb]
          exact hbr
        rw [rank_one hbr hparentb, rank_two ha_ne hpa]
        omega
    have low_eq_parent : ∀ {a b}, T.Adj a b → rank b ≤ rank a → parent a = b := by
      intro a b hab hrank
      rw [fromRel_adj] at hab
      rcases hab with ⟨hne, hpar | hpar⟩
      · exact hpar
      · have hlt : rank a < rank b := rank_parent_lt hpar (Ne.symm hne)
        omega
    have reach_r : ∀ u, T.Reachable u r := by
      intro u
      by_cases hur : u = r
      · rw [hur]
      · by_cases hu : u ∈ K
        · have hadj : T.Adj u r := by
            rw [fromRel_adj]
            exact ⟨hur, Or.inl (parent_of_mem u hu)⟩
          exact hadj.reachable
        · have hne_u : u ≠ parent u := by
            intro h
            exact hu (h ▸ parent_mem u)
          have hadj1 : T.Adj u (parent u) := by
            rw [fromRel_adj]
            exact ⟨hne_u, Or.inl rfl⟩
          by_cases hp : parent u = r
          · rw [← hp]
            exact hadj1.reachable
          · have hadj2 : T.Adj (parent u) r := by
              rw [fromRel_adj]
              exact ⟨hp, Or.inl (parent_of_mem (parent u) (parent_mem u))⟩
            exact hadj1.reachable.trans hadj2.reachable
    have hTconn : T.Connected :=
      ⟨fun a b => (reach_r a).trans (reach_r b).symm⟩
    have hacy : T.IsAcyclic := by
      intro v c hc
      have hsup : c.support.toFinset.Nonempty :=
        ⟨v, by simpa using c.start_mem_support⟩
      obtain ⟨m, hm, hmax⟩ := c.support.toFinset.exists_max_image rank hsup
      have hm_sup : m ∈ c.support := by simpa using hm
      have htwo := hc.ncard_neighborSet_toSubgraph_eq_two hm_sup
      have hsub : c.toSubgraph.neighborSet m ⊆ ({parent m} : Set V) := by
        intro x hx
        have hadjS : c.toSubgraph.Adj m x := by
          simpa [Subgraph.mem_neighborSet] using hx
        have hadjT : T.Adj m x := c.toSubgraph.adj_sub hadjS
        have hx_sup : x ∈ c.support := by
          have hswap : c.toSubgraph.Adj x m := c.toSubgraph.symm.symm (a := m) (b := x) hadjS
          exact (c.mem_verts_toSubgraph).mp (c.toSubgraph.edge_vert hswap)
        have hrankx : rank x ≤ rank m := hmax x (by simpa using hx_sup)
        have hpar : parent m = x := low_eq_parent hadjT hrankx
        simp [hpar]
      have hle_n : (c.toSubgraph.neighborSet m).ncard ≤ 1 := by
        have hle' := Set.ncard_le_ncard hsub
        simpa [Set.ncard_singleton] using hle'
      omega
    have dist_one : ∀ {a b}, T.Adj a b → T.dist a b ≤ 1 := by
      intro a b hab
      have hdist := T.dist_le hab.toWalk
      simpa [Adj.toWalk, length_cons, length_nil] using hdist
    have dist_two : ∀ {a b c}, T.Adj a b → T.Adj b c → T.dist a c ≤ 3 := by
      intro a b c hab hbc
      have hdist := T.dist_le (Walk.cons hab hbc.toWalk)
      have hlen : (Walk.cons hab hbc.toWalk).length = 2 := by
        simp [Adj.toWalk, length_cons, length_nil]
      rw [hlen] at hdist
      omega
    have dist_three : ∀ {a b c d}, T.Adj a b → T.Adj b c → T.Adj c d → T.dist a d ≤ 3 := by
      intro a b c d hab hbc hcd
      have hdist := T.dist_le (Walk.cons hab (Walk.cons hbc hcd.toWalk))
      have hlen : (Walk.cons hab (Walk.cons hbc hcd.toWalk)).length = 3 := by
        simp [Adj.toWalk, length_cons, length_nil]
      rw [hlen] at hdist
      exact hdist
    refine ⟨T, hle, ⟨hTconn, hacy⟩, ?_⟩
    intro x y hxy
    by_cases hx : x ∈ K
    · by_cases hy : y ∈ K
      · by_cases hxr : x = r
        · have hyr : y ≠ r := by
            intro h
            exact hxy.ne (hxr.trans h.symm)
          have hadj : T.Adj r y := by
            rw [fromRel_adj]
            exact ⟨Ne.symm hyr, Or.inr (parent_of_mem y hy)⟩
          rw [hxr]
          exact (dist_one hadj).trans (Nat.le_add_right 1 2)
        · by_cases hyr : y = r
          · have hadj : T.Adj x r := by
              rw [fromRel_adj]
              exact ⟨hxr, Or.inl (parent_of_mem x hx)⟩
            rw [hyr]
            exact (dist_one hadj).trans (Nat.le_add_right 1 2)
          · have hxr_adj : T.Adj x r := by
              rw [fromRel_adj]
              exact ⟨hxr, Or.inl (parent_of_mem x hx)⟩
            have hry_adj : T.Adj r y := by
              rw [fromRel_adj]
              exact ⟨Ne.symm hyr, Or.inr (parent_of_mem y hy)⟩
            exact dist_two hxr_adj hry_adj
      · have hne_y : y ≠ parent y := by
          intro h
          exact hy (h ▸ parent_mem y)
        have hadj_y : T.Adj y (parent y) := by
          rw [fromRel_adj]
          exact ⟨hne_y, Or.inl rfl⟩
        by_cases hpx : parent y = x
        · rw [SimpleGraph.dist_comm]
          rw [← hpx]
          exact (dist_one hadj_y).trans (Nat.le_add_right 1 2)
        · by_cases hpr : parent y = r
          · have hxr : x ≠ r := by
              intro h
              exact hpx (hpr.trans h.symm)
            have hyr_adj : T.Adj y r := by
              rw [hpr] at hadj_y
              exact hadj_y
            have hrx_adj : T.Adj r x := by
              rw [fromRel_adj]
              exact ⟨Ne.symm hxr, Or.inr (parent_of_mem x hx)⟩
            rw [SimpleGraph.dist_comm]
            exact dist_two hyr_adj hrx_adj
          · by_cases hxr : x = r
            · have hp_ne : parent y ≠ r := hpr
              have hp_r : T.Adj (parent y) r := by
                rw [fromRel_adj]
                exact ⟨hp_ne, Or.inl (parent_of_mem _ (parent_mem y))⟩
              rw [hxr, SimpleGraph.dist_comm]
              exact dist_two hadj_y hp_r
            · have hp_ne : parent y ≠ r := hpr
              have hp_r : T.Adj (parent y) r := by
                rw [fromRel_adj]
                exact ⟨hp_ne, Or.inl (parent_of_mem _ (parent_mem y))⟩
              have hr_x : T.Adj r x := by
                rw [fromRel_adj]
                exact ⟨Ne.symm hxr, Or.inr (parent_of_mem x hx)⟩
              rw [SimpleGraph.dist_comm]
              exact dist_three hadj_y hp_r hr_x
    · by_cases hy : y ∈ K
      · have hne_x : x ≠ parent x := by
          intro h
          exact hx (h ▸ parent_mem x)
        have hadj_x : T.Adj x (parent x) := by
          rw [fromRel_adj]
          exact ⟨hne_x, Or.inl rfl⟩
        by_cases hpy : parent x = y
        · rw [← hpy]
          exact (dist_one hadj_x).trans (Nat.le_add_right 1 2)
        · by_cases hpr : parent x = r
          · have hyr : y ≠ r := by
              intro h
              exact hpy (hpr.trans h.symm)
            have hxr_adj : T.Adj x r := by
              rw [hpr] at hadj_x
              exact hadj_x
            have hry_adj : T.Adj r y := by
              rw [fromRel_adj]
              exact ⟨Ne.symm hyr, Or.inr (parent_of_mem y hy)⟩
            exact dist_two hxr_adj hry_adj
          · by_cases hyr : y = r
            · have hp_r : T.Adj (parent x) r := by
                rw [fromRel_adj]
                exact ⟨hpr, Or.inl (parent_of_mem _ (parent_mem x))⟩
              rw [hyr]
              exact dist_two hadj_x hp_r
            · have hp_r : T.Adj (parent x) r := by
                rw [fromRel_adj]
                exact ⟨hpr, Or.inl (parent_of_mem _ (parent_mem x))⟩
              have hr_y : T.Adj r y := by
                rw [fromRel_adj]
                exact ⟨Ne.symm hyr, Or.inr (parent_of_mem y hy)⟩
              exact dist_three hadj_x hp_r hr_y
      · exact (hind x (by simpa using hx) y (by simpa using hy) hxy).elim
