import OMAReductions.R_Erdos714_erdos_714_R1_H2_R1
import Mathlib

/-- From `n ^ a ≤ C * x ^ k` with `e * k = a` and `C ≥ 1` one gets `(1 / C) * n ^ e ≤ x`. -/
theorem OMA.root_lower (x e : ℝ) (n C k a : ℕ) (hx : 0 ≤ x) (hC : 1 ≤ C) (hk : k ≠ 0)
    (he : e * (k : ℝ) = (a : ℝ)) (h : (n : ℝ) ^ a ≤ (C : ℝ) * x ^ k) :
    1 / (C : ℝ) * (n : ℝ) ^ e ≤ x := by
  by_contra hcon
  push_neg at hcon
  have hC' : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hC0 : (0 : ℝ) < C := by linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have h1 : x ^ k < (1 / (C : ℝ) * (n : ℝ) ^ e) ^ k := pow_lt_pow_left₀ hcon hx hk
  have h2 : ((n : ℝ) ^ e) ^ k = (n : ℝ) ^ a := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ e) k, ← Real.rpow_mul hn, he, Real.rpow_natCast]
  have h3 : (1 / (C : ℝ)) ^ k ≤ 1 / (C : ℝ) := by
    have hle : 1 / (C : ℝ) ≤ 1 := by
      rw [div_le_one hC0]
      exact hC'
    calc (1 / (C : ℝ)) ^ k ≤ (1 / (C : ℝ)) ^ 1 :=
          pow_le_pow_of_le_one (by positivity) hle (Nat.one_le_iff_ne_zero.mpr hk)
      _ = 1 / (C : ℝ) := pow_one _
  rw [mul_pow, h2] at h1
  have hna : 0 ≤ (n : ℝ) ^ a := by positivity
  have h4 : (C : ℝ) * ((1 / (C : ℝ)) ^ k * (n : ℝ) ^ a) ≤ (n : ℝ) ^ a := by
    have h6 : (C : ℝ) * (1 / (C : ℝ)) ^ k ≤ 1 := by
      calc (C : ℝ) * (1 / (C : ℝ)) ^ k ≤ (C : ℝ) * (1 / (C : ℝ)) :=
            mul_le_mul_of_nonneg_left h3 hC0.le
        _ = 1 := by field_simp
    nlinarith
  have h5 : (C : ℝ) * x ^ k < (C : ℝ) * ((1 / (C : ℝ)) ^ k * (n : ℝ) ^ a) :=
    mul_lt_mul_of_pos_left h1 hC0
  linarith

theorem OMA.solution : OMA.R_Erdos714_erdos_714_R1_H2_R1.H1 := by
  intro h r hr
  obtain ⟨C, N, hC, hb⟩ := h r hr
  have hC0 : (0 : ℝ) < C := by exact_mod_cast hC
  refine ⟨1 / (C : ℝ), by positivity, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  have hb' := hb n hn
  refine OMA.root_lower _ _ n C r (2 * r - 1) (Nat.cast_nonneg _) hC (by omega) ?_
    (by exact_mod_cast hb')
  have hr0 : (r : ℝ) ≠ 0 := by
    have hpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    exact hpos.ne'
  rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  field_simp
