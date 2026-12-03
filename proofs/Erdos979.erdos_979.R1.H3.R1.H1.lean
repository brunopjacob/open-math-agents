import OMAReductions.R_Erdos979_erdos_979_R1_H3_R1

-- Step Erdos979.erdos_979.R1.H3.R1.H1: hypothesis H1 of reduction Erdos979.erdos_979.R1.H3.R1
-- Credit: @brunopjacob
-- H1 := (∀ k : ℕ, 4 ≤ k → ∀ M N : ℕ, ∃ n : ℕ, N ≤ n ∧     ∃ T : Finset (Multiset ℕ), M ≤ T.card ∧       ∀ P ∈ T, P.card = k ∧ (∀ p ∈ P, p.Prime) ∧ n = (P.map (· ^ k)).sum) →   (     ∀ k ≥ 4, Filter.limsup (fun n => (solutionSet n k).encard) Filter.atTop = ⊤   )

/-- Arbitrarily large finite families of solutions at arbitrarily large `n` force the limsup of the
solution counts to be infinite. -/
theorem OMA.limsup_top (k : ℕ) (h : ∀ M N : ℕ, ∃ n : ℕ, N ≤ n ∧
    ∃ T : Finset (Multiset ℕ), M ≤ T.card ∧
      ∀ P ∈ T, P.card = k ∧ (∀ p ∈ P, p.Prime) ∧ n = (P.map (· ^ k)).sum) :
    Filter.limsup (fun n => (Erdos979.solutionSet n k).encard) Filter.atTop = ⊤ := by
  rw [Filter.limsup_eq_iInf_iSup_of_nat, eq_top_iff]
  refine le_iInf fun N => ?_
  rw [top_le_iff, ENat.eq_top_iff_forall_ge]
  intro M
  obtain ⟨n, hn, T, hT, hP⟩ := h M N
  refine le_trans ?_ (le_iSup₂_of_le n hn le_rfl)
  have hsub : (↑T : Set (Multiset ℕ)) ⊆ Erdos979.solutionSet n k := fun P hP' => hP P hP'
  calc (M : ℕ∞) ≤ (T.card : ℕ∞) := by exact_mod_cast hT
    _ = (↑T : Set (Multiset ℕ)).encard := (Set.encard_coe_eq_coe_finsetCard T).symm
    _ ≤ (Erdos979.solutionSet n k).encard := Set.encard_le_encard hsub

theorem OMA.solution : OMA.R_Erdos979_erdos_979_R1_H3_R1.H1 := by
  intro h k hk
  exact OMA.limsup_top k (h k hk)
