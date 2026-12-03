import OMAReductions.R_Erdos912_erdos_912_R2_H2_R1_H2_R1
import Mathlib

-- Step Erdos912.erdos_912.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos912.erdos_912.R2.H2.R1.H2.R1
-- Credit: @brunopjacob
-- H1 := (∀ M : ℕ, 1 ≤ M → ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, 2 ≤ N ∧ ∀ a b : ℕ, N ≤ a → a ≤ b →     let Ya := Real.sqrt ((a : ℝ) / Real.log a)     let Yb := Real.sqrt ((b : ℝ) / Real.log b)     let Ja := (((range (a + 1)).filter (fun p => p.Prime ∧ a < p * p)).image (fun p => a / p))     let Jb := (((range (b + 1)).filter (fun p => p.Prime ∧ b < p * p)).image (fun p => b / p))     (m : ℝ) *       |((Ja.filter (fun j : ℕ => Ya < (j : ℝ) ∧ (j : ℝ) ≤ M * Ya)).card : ℝ) * Yb -         ((Jb.filter (fun j : ℕ => Yb < (j : ℝ) ∧ (j : ℝ) ≤ M * Yb)).card : ℝ) * Ya| ≤       Ya * Yb) →   (∀ M : ℕ, 1 ≤ M → ∃ c : ℝ, Tendsto (fun n : ℕ =>     let Y := Real.sqrt ((n : ℝ) / Real.log n)     let J := (((range (n + 1)).filter (fun p => p.Prime ∧ n < p * p)).image (fun p => n / p))     (((J.filter (fun j : ℕ => Y < (j : ℝ) ∧ (j : ℝ) ≤ M * Y)).card : ℝ) / Y)) atTop (𝓝 c))
open Filter Topology

/-- A cross-multiplied Cauchy condition on `h n / Y n` (with `Y n > 0` from `2` on) gives a limit. -/
theorem OMA.tendsto_of_cross (h Y : ℕ → ℝ) (hpos : ∀ n : ℕ, 2 ≤ n → 0 < Y n)
    (hc : ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, 2 ≤ N ∧ ∀ j k : ℕ, N ≤ j → j ≤ k →
      (m : ℝ) * |h j * Y k - h k * Y j| ≤ Y j * Y k) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => h n / Y n) atTop (𝓝 L) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hm0 : (0 : ℝ) < m := lt_trans (one_div_pos.mpr hε) hm
  have hεm : 1 < ε * m := by
    have h1 := (div_lt_iff₀ hε).mp hm
    linarith
  obtain ⟨N, hN2, hN⟩ := hc m (Nat.succ_le_of_lt (by exact_mod_cast hm0))
  have key : ∀ j k : ℕ, N ≤ j → j ≤ k → dist (h j / Y j) (h k / Y k) < ε := by
    intro j k hj hjk
    have hYj := hpos j (le_trans hN2 hj)
    have hYk := hpos k (le_trans hN2 (le_trans hj hjk))
    have hb := hN j k hj hjk
    have hprod : 0 < Y j * Y k := mul_pos hYj hYk
    have e : h j / Y j - h k / Y k = (h j * Y k - h k * Y j) / (Y j * Y k) := by
      field_simp
    rw [Real.dist_eq, e, abs_div, abs_of_pos hprod, div_lt_iff₀ hprod]
    have h1 : |h j * Y k - h k * Y j| ≤ Y j * Y k / m := by
      rw [le_div_iff₀ hm0]
      linarith
    have h2 : Y j * Y k / m < ε * (Y j * Y k) := by
      rw [div_lt_iff₀ hm0]
      nlinarith [mul_pos hprod (sub_pos.mpr hεm)]
    linarith
  refine ⟨N, fun a ha b hb => ?_⟩
  rcases le_total a b with hab | hab
  · exact key a b ha hab
  · rw [dist_comm]
    exact key b a hb hab

theorem OMA.solution : OMA.R_Erdos912_erdos_912_R2_H2_R1_H2_R1.H1 := by
  intro h M hM
  refine OMA.tendsto_of_cross
    (fun n : ℕ => (((((Finset.range (n + 1)).filter (fun p => p.Prime ∧ n < p * p)).image
      (fun p => n / p)).filter (fun j : ℕ => Real.sqrt ((n : ℝ) / Real.log n) < (j : ℝ) ∧
        (j : ℝ) ≤ M * Real.sqrt ((n : ℝ) / Real.log n))).card : ℝ))
    (fun n : ℕ => Real.sqrt ((n : ℝ) / Real.log n)) ?_ (fun m hm => h M hM m hm)
  intro n hn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  exact Real.sqrt_pos.mpr (div_pos (by linarith) (Real.log_pos hn1))
