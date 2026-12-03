import OMAReductions.R_oeis_a086469_R1_H1_R1

-- Step oeis-a086469.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a086469.R1.H1.R1
-- Credit: @brunopjacob
-- H2 := ∀ {n : ℕ}, 1 < n → n.factorization n.minFac = 1 →     (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p*p ∣ n ∧ q*q ∣ n) →     3 ≤ n.primeFactors.card

theorem OMA.solution : OMA.R_oeis_a086469_R1_H1_R1.H2 := by
  intro n hn hmin hpq
  obtain ⟨p, q, hp, hq, hne, hpn, hqn⟩ := hpq
  have hn0 : n ≠ 0 := by omega
  have hr : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hrn : n.minFac ∣ n := Nat.minFac_dvd n
  have hp2 : 2 ≤ n.factorization p := by
    rw [← pow_two] at hpn
    exact (hp.pow_dvd_iff_le_factorization hn0).mp hpn
  have hq2 : 2 ≤ n.factorization q := by
    rw [← pow_two] at hqn
    exact (hq.pow_dvd_iff_le_factorization hn0).mp hqn
  have hpr : p ≠ n.minFac := by
    intro h
    rw [h] at hp2
    omega
  have hqr : q ≠ n.minFac := by
    intro h
    rw [h] at hq2
    omega
  have hpd : p ∣ n := dvd_trans (dvd_mul_right p p) hpn
  have hqd : q ∣ n := dvd_trans (dvd_mul_right q q) hqn
  have hsub : ({n.minFac, p, q} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0⟩
    · exact Nat.mem_primeFactors.mpr ⟨hp, hpd, hn0⟩
    · exact Nat.mem_primeFactors.mpr ⟨hq, hqd, hn0⟩
  have hcard : ({n.minFac, p, q} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using hne
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hpr h.symm, fun h => hqr h.symm⟩
  calc 3 = ({n.minFac, p, q} : Finset ℕ).card := hcard.symm
    _ ≤ n.primeFactors.card := Finset.card_le_card hsub
