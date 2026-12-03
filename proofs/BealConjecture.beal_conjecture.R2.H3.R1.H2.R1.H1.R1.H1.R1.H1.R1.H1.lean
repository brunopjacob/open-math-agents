import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1

-- Step BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H1.R1.H1.R1.H1.R1
-- Credit: @brunopjacob
-- H1 := 

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro x y z _ _ _ h hxy
  have hq : 0 < x ^ 2 - x * y + y ^ 2 := by
    by_contra hneg
    rw [not_lt] at hneg
    have h1 : x = 0 := by nlinarith [sq_nonneg (x - y), sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]
    have h2 : y = 0 := by nlinarith [sq_nonneg (x - y), sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]
    rw [h1, h2] at hxy
    exact lt_irrefl 0 (by simpa using hxy)
  have hz5 : 0 < z ^ 5 := by
    have e : z ^ 5 = (x + y) * (x ^ 2 - x * y + y ^ 2) := by rw [← h]; ring
    rw [e]
    exact mul_pos hxy hq
  by_contra hz
  rw [not_lt] at hz
  have h3 : z ^ 5 ≤ 0 := Odd.pow_nonpos (by decide) hz
  exact absurd hz5 (not_lt.mpr h3)
