import OMAReductions.R_Erdos933_erdos_933_R1_H2_R1
import Mathlib

-- Step Erdos933.erdos_933.R1.H2.R1.H1: hypothesis H1 of reduction Erdos933.erdos_933.R1.H2.R1
-- Credit: @brunopjacob
-- H1 := (∀ M : ℕ,     (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ M * n * Nat.log 3 n < 2 ^ Erdos933.k n * 3 ^ Erdos933.l n) →     (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧       (M + 2) * n * (Nat.log 2 n + 1) < 2 ^ Erdos933.k n * 3 ^ Erdos933.l n)) →   (     ∀ C : ℝ, 0 < C →       Set.Infinite {n : ℕ | C * (n : ℝ) * Real.log (n : ℝ) <         ((2 ^ Erdos933.k n * 3 ^ Erdos933.l n : ℕ) : ℝ)} →       Set.Infinite {n : ℕ | (C + 1) * (n : ℝ) * Real.log (n : ℝ) <         ((2 ^ Erdos933.k n * 3 ^ Erdos933.l n : ℕ) : ℝ)}   )
/-- The natural logarithm is at most the floor of the binary logarithm plus one. -/
theorem OMA.log_le (n : ℕ) (hn : 1 ≤ n) : Real.log n ≤ (Nat.log 2 n : ℝ) + 1 := by
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n + 1) := by exact_mod_cast hlt.le
  have h2 : Real.log n ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 n + 1)) := Real.log_le_log hn0 h1
  rw [Real.log_pow] at h2
  have h3 : Real.log 2 ≤ 1 := by
    have h5 := Real.log_two_lt_d9
    linarith
  have h4 : (0 : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  push_cast at h2 h4
  nlinarith

/-- The floor of the base-three logarithm is at most the natural logarithm. -/
theorem OMA.natlog3_le (n : ℕ) : (Nat.log 3 n : ℝ) ≤ Real.log n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hpow : 3 ^ Nat.log 3 n ≤ n := Nat.pow_log_le_self 3 (by omega)
    have h1 : ((3 : ℝ)) ^ Nat.log 3 n ≤ n := by exact_mod_cast hpow
    have h2 : Real.log ((3 : ℝ) ^ Nat.log 3 n) ≤ Real.log n := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    have h3 : (1 : ℝ) ≤ Real.log 3 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have h5 := Real.exp_one_lt_d9
      linarith
    have h4 : (0 : ℝ) ≤ (Nat.log 3 n : ℝ) := Nat.cast_nonneg _
    nlinarith

theorem OMA.solution : OMA.R_Erdos933_erdos_933_R1_H2_R1.H1 := by
  intro h C hC hinf
  have hM : ((⌊C⌋₊ : ℕ) : ℝ) ≤ C := Nat.floor_le hC.le
  have hM2 : C + 1 ≤ ((⌊C⌋₊ + 2 : ℕ) : ℝ) := by
    have h5 := Nat.lt_floor_add_one C
    push_cast
    linarith
  have h1 : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      ⌊C⌋₊ * n * Nat.log 3 n < 2 ^ Erdos933.k n * 3 ^ Erdos933.l n := by
    intro N
    obtain ⟨n, hn, hNn⟩ := hinf.exists_gt N
    refine ⟨n, hNn.le, ?_⟩
    have hn' : C * (n : ℝ) * Real.log n <
        ((2 ^ Erdos933.k n * 3 ^ Erdos933.l n : ℕ) : ℝ) := hn
    have hL := OMA.natlog3_le n
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hL0 : (0 : ℝ) ≤ (Nat.log 3 n : ℝ) := Nat.cast_nonneg _
    have hle : ((⌊C⌋₊ : ℕ) : ℝ) * n * (Nat.log 3 n : ℝ) ≤ C * n * Real.log n := by
      have a1 : ((⌊C⌋₊ : ℕ) : ℝ) * n ≤ C * n := mul_le_mul_of_nonneg_right hM hn0
      exact mul_le_mul a1 hL hL0 (mul_nonneg hC.le hn0)
    have hlt : (((⌊C⌋₊ * n * Nat.log 3 n : ℕ)) : ℝ) <
        ((2 ^ Erdos933.k n * 3 ^ Erdos933.l n : ℕ) : ℝ) := by
      push_cast
      push_cast at hn'
      linarith
    exact_mod_cast hlt
  have h2 := h ⌊C⌋₊ h1
  refine Set.infinite_of_forall_exists_gt fun a => ?_
  obtain ⟨n, hn, hlt⟩ := h2 (a + 1)
  refine ⟨n, ?_, by omega⟩
  show (C + 1) * (n : ℝ) * Real.log n < ((2 ^ Erdos933.k n * 3 ^ Erdos933.l n : ℕ) : ℝ)
  have hlt' : (((⌊C⌋₊ + 2) * n * (Nat.log 2 n + 1) : ℕ) : ℝ) <
      ((2 ^ Erdos933.k n * 3 ^ Erdos933.l n : ℕ) : ℝ) := by exact_mod_cast hlt
  have hlog := OMA.log_le n (by omega)
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hle : (C + 1) * (n : ℝ) * Real.log n ≤
      ((⌊C⌋₊ + 2 : ℕ) : ℝ) * n * ((Nat.log 2 n : ℝ) + 1) := by
    have a1 : (C + 1) * (n : ℝ) ≤ ((⌊C⌋₊ + 2 : ℕ) : ℝ) * n := mul_le_mul_of_nonneg_right hM2 hn0
    exact mul_le_mul a1 hlog hlog0 (by positivity)
  push_cast at hlt' hle ⊢
  linarith
