import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1

-- Step BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3: hypothesis H3 of reduction BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H1.R1.H1.R1.H1.R1
-- Credit: @brunopjacob
-- H3 := 

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro x y z hxy h hpos hz h3
  have h3c : IsCoprime (x + y) 3 :=
    ((Int.prime_three.irreducible.coprime_iff_not_dvd).mpr h3).symm
  have hx : IsCoprime (x + y) x := by
    have h1 := hxy.symm.add_mul_left_left 1
    rw [mul_one, add_comm] at h1
    exact h1
  have hy : IsCoprime (x + y) y := by
    have h1 := hxy.add_mul_left_left 1
    rw [mul_one] at h1
    exact h1
  have hq : IsCoprime (x + y) (x ^ 2 - x * y + y ^ 2) := by
    have h1 : IsCoprime (x + y) (-(3 * (x * y))) := (h3c.mul_right (hx.mul_right hy)).neg_right
    have h2 := h1.add_mul_left_right (x + y)
    have e : -(3 * (x * y)) + (x + y) * (x + y) = x ^ 2 - x * y + y ^ 2 := by ring
    rwa [e] at h2
  have hprod : (x + y) * (x ^ 2 - x * y + y ^ 2) = z ^ 5 := by rw [← h]; ring
  obtain ⟨d, hd⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hq (by decide : Odd 5) hprod
  obtain ⟨e, he⟩ := Int.eq_pow_of_mul_eq_pow_odd_right hq (by decide : Odd 5) hprod
  have hqpos : 0 < x ^ 2 - x * y + y ^ 2 := by
    by_contra hneg
    rw [not_lt] at hneg
    have h1 : x = 0 := by nlinarith [sq_nonneg (x - y), sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]
    have h2 : y = 0 := by nlinarith [sq_nonneg (x - y), sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]
    rw [h1, h2] at hpos
    simp at hpos
  have hd0 : 0 < d := by
    by_contra hneg
    rw [not_lt] at hneg
    have h1 : d ^ 5 ≤ 0 := Odd.pow_nonpos (by decide) hneg
    linarith
  have he0 : 0 < e := by
    by_contra hneg
    rw [not_lt] at hneg
    have h1 : e ^ 5 ≤ 0 := Odd.pow_nonpos (by decide) hneg
    linarith
  have hz' : z = d * e := by
    have h1 : z ^ 5 = (d * e) ^ 5 := by rw [mul_pow, ← hd, ← he, hprod]
    exact (Odd.strictMono_pow (by decide : Odd 5)).injective h1
  refine ⟨d.natAbs, e.natAbs, x - y, Int.natAbs_pos.mpr hd0.ne', Int.natAbs_pos.mpr he0.ne',
    ?_, ?_, ?_⟩
  · rw [Int.natAbs_of_nonneg hd0.le]
    exact hd
  · rw [Int.natAbs_of_nonneg hd0.le, Int.natAbs_of_nonneg he0.le, ← he]
    have h1 : d ^ 10 = (x + y) ^ 2 := by rw [hd]; ring
    rw [h1]
    ring
  · rw [Int.natAbs_of_nonneg hd0.le, Int.natAbs_of_nonneg he0.le]
    exact hz'
