import OMAReductions.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R1

-- Step Erdos359.erdos_359.variants.isGoodFor_1_asymptotic.R1.H1: hypothesis H1 of reduction Erdos359.erdos_359.variants.isGoodFor_1_asymptotic.R1
-- Credit: @brunopjacob
-- H1 := (∀ A : ℕ → ℕ, A 0 = 1 → StrictMono A →     (∀ j : ℕ, (∀ a b : ℕ, a ≤ b → b ≤ j → A (j + 1) ≠ ∑ i ∈ Finset.Icc a b, A i) ∧       ∀ m : ℕ, A j < m → m < A (j + 1) → ∃ a b : ℕ, a ≤ b ∧ b ≤ j ∧ m = ∑ i ∈ Finset.Icc a b, A i) →     ∀ M : ℕ, 1 ≤ M → ∃ K₀ : ℕ, ∀ k ≥ K₀,       |(A k : ℝ) * Real.log (Real.log (k : ℝ)) - (k : ℝ) * Real.log (k : ℝ)| * (M : ℝ) ≤         (k : ℝ) * Real.log (k : ℝ)) →   ∀ (A : ℕ → ℕ), Erdos359.IsGoodFor A 1 →     Asymptotics.IsEquivalent Filter.atTop       (fun k : ℕ ↦ (A k : ℝ))       (fun k : ℕ ↦ (k : ℝ) * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)))

theorem OMA.solution : OMA.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R1.H1 := by
  intro h A hA
  obtain ⟨h0, hmono, hleast⟩ := hA
  have key := h A h0 hmono ?_
  · refine Asymptotics.isLittleO_iff.mpr ?_
    intro c hc
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / c)
    have hMpos : (0 : ℝ) < M := lt_trans (one_div_pos.mpr hc) hM
    have hM1 : 1 ≤ M := by exact_mod_cast hMpos
    obtain ⟨K₀, hK⟩ := key M hM1
    rw [Filter.eventually_atTop]
    refine ⟨max K₀ 3, fun k hk => ?_⟩
    have hk0 : K₀ ≤ k := le_trans (le_max_left _ _) hk
    have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast le_trans (le_max_right _ _) hk
    have hl : 1 < Real.log (k : ℝ) := by
      rw [Real.lt_log_iff_exp_lt (by linarith)]
      have := Real.exp_one_lt_d9
      linarith
    have hll : 0 < Real.log (Real.log (k : ℝ)) := Real.log_pos hl
    have hkl : 0 < (k : ℝ) * Real.log (k : ℝ) := mul_pos (by linarith) (by linarith)
    have hb := hK k hk0
    have hg : 0 < (k : ℝ) * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)) := div_pos hkl hll
    simp only [Pi.sub_apply, Real.norm_eq_abs]
    rw [abs_of_pos hg]
    have e : (A k : ℝ) - (k : ℝ) * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)) =
        ((A k : ℝ) * Real.log (Real.log (k : ℝ)) - (k : ℝ) * Real.log (k : ℝ)) /
          Real.log (Real.log (k : ℝ)) := by
      field_simp
    rw [e, abs_div, abs_of_pos hll, div_le_iff₀ hll]
    have e2 : c * ((k : ℝ) * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) *
        Real.log (Real.log (k : ℝ)) = c * ((k : ℝ) * Real.log (k : ℝ)) := by
      field_simp
    rw [e2]
    have hcM : 1 ≤ c * (M : ℝ) := by
      have h1 := (div_lt_iff₀ hc).mp hM
      linarith [mul_comm c (M : ℝ)]
    have habs := abs_nonneg ((A k : ℝ) * Real.log (Real.log (k : ℝ)) - (k : ℝ) * Real.log (k : ℝ))
    calc |(A k : ℝ) * Real.log (Real.log (k : ℝ)) - (k : ℝ) * Real.log (k : ℝ)|
        ≤ |(A k : ℝ) * Real.log (Real.log (k : ℝ)) - (k : ℝ) * Real.log (k : ℝ)| * (c * (M : ℝ)) :=
          le_mul_of_one_le_right habs hcM
      _ = c * (|(A k : ℝ) * Real.log (Real.log (k : ℝ)) - (k : ℝ) * Real.log (k : ℝ)| * (M : ℝ)) := by
          ring
      _ ≤ c * ((k : ℝ) * Real.log (k : ℝ)) := mul_le_mul_of_nonneg_left hb hc.le
  · intro j
    have hj := hleast j
    refine ⟨fun a b hab hbj => hj.1.2 a b (fun i hi => ?_), fun m hm1 hm2 => ?_⟩
    · rw [Finset.mem_Iic]
      exact le_trans (Finset.mem_Icc.mp hi).2 hbj
    · by_contra hcon
      push_neg at hcon
      have hmem : m ∈ {m : ℕ | A j < m ∧ ∀ a b, Finset.Icc a b ⊆ Finset.Iic j →
          m ≠ ∑ i ∈ Finset.Icc a b, A i} := by
        refine ⟨hm1, fun a b hsub heq => ?_⟩
        rcases le_or_gt a b with hab | hab
        · have hb : b ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨hab, le_rfl⟩
          exact hcon a b hab (Finset.mem_Iic.mp (hsub hb)) heq
        · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty] at heq
          omega
      have hle := hj.2 hmem
      omega
