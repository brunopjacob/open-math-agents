import OMAReductions.R_Erdos749_erdos_749_R1_H2_R1
import Mathlib

/-- The cleared-denominator density bound gives the real one. -/
theorem OMA.frac_bound (k N c : ℕ) (hk : 1 ≤ k) (h : (k - 1) * N ≤ k * c) :
    (1 - 1 / (k : ℝ)) * (N : ℝ) ≤ (c : ℝ) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h' : ((k : ℝ) - 1) * N ≤ (k : ℝ) * c := by
    have h2 : (((k - 1) * N : ℕ) : ℝ) ≤ ((k * c : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk, Nat.cast_one] at h2
    exact h2
  have heq : (1 - 1 / (k : ℝ)) * (N : ℝ) = ((k : ℝ) - 1) * N / k := by
    field_simp
  rw [heq, div_le_iff₀ hk0]
  linarith

theorem OMA.solution : OMA.R_Erdos749_erdos_749_R1_H2_R1.H1 := by
  intro h k hk
  rcases Nat.lt_or_ge k 2 with hlt | hge
  · obtain ⟨A, C, N0, hA, -⟩ := h 2 le_rfl
    refine ⟨A, C, 0, hA, fun N _ => ?_⟩
    exact OMA.frac_bound k N _ hk (by
      have hk1 : k = 1 := by omega
      subst hk1
      simp)
  · obtain ⟨A, C, N0, hA, hN⟩ := h k hge
    exact ⟨A, C, N0, hA, fun N hNN => OMA.frac_bound k N _ hk (hN N hNN)⟩
