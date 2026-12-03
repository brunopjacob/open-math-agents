import OMAReductions.R_Erdos1072_erdos_1072_variants_littleo_R1_H2_R1

-- Step Erdos1072.erdos_1072.variants.littleo.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1072.erdos_1072.variants.littleo.R1.H2.R1
-- Credit: @brunopjacob
-- H1 := (∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, 2 ≤ N ∧ ∀ x : ℕ, N ≤ x →     (m : ℝ) * (((Finset.range (x + 1)).filter (fun p : ℕ => p.Prime ∧ p % 4 = 3 ∧       ∀ k : ℕ, 0 < k → 2 * k ≤ p - 1 → (k ! : ZMod p) ≠ -1 ∧         (k ! : ZMod p) ≠ (-1) ^ k)).card : ℝ) * Real.log (x : ℝ) ≤ (x : ℝ)) →   (     (fun x : ℕ ↦ (({p : ℕ | p.Prime ∧ p % 4 = 3 ∧       (∀ k : ℕ, 0 < k → 2 * k ≤ p - 1 → (k ! : ZMod p) ≠ -1 ∧         (k ! : ZMod p) ≠ (-1) ^ k)} ∩ Set.Icc 0 x).ncard : ℝ)) =o[atTop]       (fun x ↦ x / Real.log x)   )

/-- Counting a predicate up to `x` as a set cardinality or as a filtered range is the same. -/
theorem OMA.ncard_eq (P : ℕ → Prop) [DecidablePred P] (x : ℕ) :
    ({p : ℕ | P p} ∩ Set.Icc 0 x).ncard = ((Finset.range (x + 1)).filter P).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext p
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Icc, Finset.coe_filter, Finset.mem_range]
  constructor
  · rintro ⟨h1, -, h2⟩
    exact ⟨by omega, h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2, Nat.zero_le _, by omega⟩

theorem OMA.small (A c x l m : ℝ) (hA : 0 ≤ A) (hl : 0 < l) (hc : 0 < c) (hcm : 1 ≤ c * m)
    (h : m * A * l ≤ x) : A ≤ c * (x / l) := by
  rw [← mul_div_assoc, le_div_iff₀ hl]
  have h0 : 0 ≤ A * l := mul_nonneg hA hl.le
  calc A * l ≤ (c * m) * (A * l) := le_mul_of_one_le_left h0 hcm
    _ = c * (m * A * l) := by ring
    _ ≤ c * x := mul_le_mul_of_nonneg_left h hc.le

theorem OMA.solution : OMA.R_Erdos1072_erdos_1072_variants_littleo_R1_H2_R1.H1 := by
  intro h
  refine Asymptotics.isLittleO_iff.mpr ?_
  intro c hc
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / c)
  have hm0 : (0 : ℝ) < m := lt_trans (one_div_pos.mpr hc) hm
  have hm1 : 1 ≤ m := by exact_mod_cast hm0
  have hcm : 1 ≤ c * m := by
    have h1 := (div_lt_iff₀ hc).mp hm
    linarith [mul_comm c (m : ℝ)]
  obtain ⟨N, hN2, hN⟩ := h m hm1
  rw [Filter.eventually_atTop]
  refine ⟨N, fun x hx => ?_⟩
  have hb := hN x hx
  rw [← OMA.ncard_eq] at hb
  have hx1 : (1 : ℝ) < x := by exact_mod_cast (by omega : 1 < x)
  have hlog : 0 < Real.log (x : ℝ) := Real.log_pos hx1
  have hq : 0 < (x : ℝ) / Real.log (x : ℝ) := div_pos (by linarith) hlog
  simp only [Real.norm_eq_abs]
  rw [abs_of_pos hq, abs_of_nonneg (Nat.cast_nonneg _)]
  exact OMA.small _ c x _ m (Nat.cast_nonneg _) hlog hc hcm hb
