import OMAReductions.R_Erdos208_erdos_208_variants_log_bound_R1_H2_R1

-- Step Erdos208.erdos_208.variants.log_bound.R1.H2.R1.H1: hypothesis H1 of reduction Erdos208.erdos_208.variants.log_bound.R1.H2.R1
-- Credit: @brunopjacob
-- H1 := (∃ m X : ℕ, 1 ≤ m ∧ ∀ x : ℕ, X ≤ x →     let L := Nat.ceil (Real.log (x : ℝ) / (m : ℝ))     ((Finset.Ioc x (x + 8 * L)).filter (fun y =>       ∃ p ∈ Finset.Ioc L (Nat.sqrt (x + 8 * L)), p.Prime ∧ p * p ∣ y)).card < L) →   (     ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in atTop,       (let L := Nat.ceil (c * Real.log x)        ((Finset.Ioc x (x + 8 * L)).filter (fun y =>          ∃ p ∈ Finset.Ioc L (Nat.sqrt (x + 8 * L)), p.Prime ∧ p * p ∣ y)).card < L)   )

theorem OMA.solution : OMA.R_Erdos208_erdos_208_variants_log_bound_R1_H2_R1.H1 := by
  rintro ⟨m, X, hm, h⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  refine ⟨1 / (m : ℝ), one_div_pos.mpr hm0, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨X, fun x hx => ?_⟩
  have e : 1 / (m : ℝ) * Real.log (x : ℝ) = Real.log (x : ℝ) / (m : ℝ) := by ring
  have hx' := h x hx
  simp only [e]
  exact hx'
