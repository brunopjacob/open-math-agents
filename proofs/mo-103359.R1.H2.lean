import OMAReductions.R_mo_103359_R1

-- Step mo-103359.R1.H2: hypothesis H2 of reduction mo-103359.R1
-- Credit: @brunopjacob
-- H2 := ∀ (p q : ℕ → ℝ) (α : ℝ),     Tendsto q atTop atTop → Tendsto p atTop atTop →     (∀ i, 1 < q i ∧ q i ≤ p i) →     Tendsto (fun i => (p i-q i)/log (q i)) atTop (𝓝 α) →     Tendsto (fun i => p i/log (p i)-q i/log (q i)) atTop (𝓝 α)

open Filter Topology Real

theorem OMA.solution : OMA.R_mo_103359_R1.H2 := by
  intro p q α hq hp hpq hu
  have hq1 : ∀ i, 1 < q i := fun i => (hpq i).1
  have hq0 : ∀ i, 0 < q i := fun i => lt_trans zero_lt_one (hq1 i)
  have hp0 : ∀ i, 0 < p i := fun i => lt_of_lt_of_le (hq0 i) (hpq i).2
  have hlq : ∀ i, 0 < log (q i) := fun i => Real.log_pos (hq1 i)
  have hlp : ∀ i, 0 < log (p i) := fun i => Real.log_pos (lt_of_lt_of_le (hq1 i) (hpq i).2)
  have hLp : Tendsto (fun i => log (p i)) atTop atTop := Real.tendsto_log_atTop.comp hp
  have hv : Tendsto (fun i => log (q i) / q i) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp hq
  -- w = log p - log q tends to 0
  have hw : Tendsto (fun i => log (p i) - log (q i)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun i => (p i - q i) / log (q i) * (log (q i) / q i)) atTop (𝓝 0) := by
      simpa using hu.mul hv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun i => ?_) (fun i => ?_)
    · exact sub_nonneg.mpr (Real.log_le_log (hq0 i) (hpq i).2)
    · have h1 : log (p i) - log (q i) = log (p i / q i) := (Real.log_div (hp0 i).ne' (hq0 i).ne').symm
      have h2 : log (p i / q i) ≤ p i / q i - 1 := Real.log_le_sub_one_of_pos (div_pos (hp0 i) (hq0 i))
      have h3 : (p i - q i) / log (q i) * (log (q i) / q i) = p i / q i - 1 := by
        have := (hlq i).ne'
        have := (hq0 i).ne'
        field_simp
      show log (p i) - log (q i) ≤ (p i - q i) / log (q i) * (log (q i) / q i)
      rw [h1, h3]
      exact h2
  have hwbound : ∀ i, q i * (log (p i) - log (q i)) ≤ p i - q i := by
    intro i
    have h1 : log (p i) - log (q i) = log (p i / q i) := (Real.log_div (hp0 i).ne' (hq0 i).ne').symm
    have h2 : log (p i / q i) ≤ p i / q i - 1 := Real.log_le_sub_one_of_pos (div_pos (hp0 i) (hq0 i))
    rw [h1]
    calc q i * log (p i / q i) ≤ q i * (p i / q i - 1) := mul_le_mul_of_nonneg_left h2 (hq0 i).le
      _ = p i - q i := by
        have := (hq0 i).ne'
        field_simp
  -- log q / log p tends to 1
  have hr : Tendsto (fun i => log (q i) / log (p i)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun i => 1 - (log (p i) - log (q i)) / log (p i)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (hw.div_atTop hLp)
    rw [sub_zero] at h1
    refine h1.congr (fun i => ?_)
    have := (hlp i).ne'
    field_simp
    ring
  have hA : Tendsto (fun i => (p i - q i) / log (q i) * (log (q i) / log (p i))) atTop (𝓝 α) := by
    simpa using hu.mul hr
  have hB : Tendsto (fun i => q i * (log (p i) - log (q i)) / (log (p i) * log (q i))) atTop (𝓝 0) := by
    have hlim : Tendsto (fun i => (p i - q i) / log (q i) / log (p i)) atTop (𝓝 0) := hu.div_atTop hLp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun i => ?_) (fun i => ?_)
    · exact div_nonneg (mul_nonneg (hq0 i).le (sub_nonneg.mpr (Real.log_le_log (hq0 i) (hpq i).2)))
        (mul_pos (hlp i) (hlq i)).le
    · show q i * (log (p i) - log (q i)) / (log (p i) * log (q i)) ≤ (p i - q i) / log (q i) / log (p i)
      rw [div_div, mul_comm (log (q i)) (log (p i))]
      exact div_le_div_of_nonneg_right (hwbound i) (mul_pos (hlp i) (hlq i)).le
  have hAB := hA.sub hB
  rw [sub_zero] at hAB
  refine hAB.congr (fun i => ?_)
  have := (hlp i).ne'
  have := (hlq i).ne'
  field_simp
  ring
