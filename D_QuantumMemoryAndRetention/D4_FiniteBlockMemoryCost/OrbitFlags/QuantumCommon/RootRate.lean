import QuantumCommon.RootOrder
import QuantumCommon.PressureStrict
import QuantumCommon.BestLimit

noncomputable section
namespace QuantumCommon
open Matrix QCert Filter
open scoped ComplexOrder
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {A B : Sq I} {C D : Sq J}

theorem commonRoot_le_one (ha : State A) (hb : State B) : commonRoot A B ≤ 1 := by
  obtain ⟨V,d,hv,hd,ea,eb⟩ := exists_congruence_pair ha.1 hb.1
  obtain ⟨_,_,_,hmin⟩ := root_evaluation ha hb hv hd ea eb
  have hw := (colMass_sums ha.2 hb.2 ea eb).1
  simpa only [pressure, zero_mul, Real.exp_zero, mul_one, hw] using hmin 0

theorem commonRoot_lt (ha : State A) (hb : State B) (hne : A ≠ B) :
    commonRoot A B < 1 := by
  obtain ⟨V,d,hv,hd,ea,eb⟩ := exists_congruence_pair ha.1 hb.1
  obtain ⟨_,_,_,hmin⟩ := root_evaluation ha hb hv hd ea eb
  exact (hmin _).trans_lt (pressure_strict ha.2 hb.2 hv hd ea eb hne)

theorem commonRoot_eq_one_iff (ha : State A) (hb : State B) :
    commonRoot A B = 1 ↔ A = B := by
  constructor
  · intro h
    by_contra hne
    exact (commonRoot_lt ha hb hne).ne h
  · intro h
    obtain ⟨V,d,hv,hd,ea,eb⟩ := exists_congruence_pair ha.1 hb.1
    obtain ⟨s,_,hs,_⟩ := root_evaluation ha hb hv hd ea eb
    have hw := (colMass_sums ha.2 hb.2 ea eb).1
    have he := (congruence_equal_iff hv ea eb).mp h
    rw [hs]
    simp only [pressure, he, Real.log_one, mul_zero, Real.exp_zero, mul_one, hw]

def rootRatio (A B : Sq I) (C D : Sq J) :=
  Real.log (commonRoot A B) / Real.log (commonRoot C D)

theorem binary_output_bound (ha : State A) (hb : State B) (hc : State C) (hd : State D)
    (hne : C ≠ D) {n m : ℕ} (hn : 0 < n)
    (h : plainBlocks (binaryRows A B) (binaryRows C D) n m) :
    (m:ℝ) ≤ rootRatio A B C D * n := by
  have h₁ := (commonRoot_limit ha hb).1
  have h₂ := (commonRoot_limit hc hd).1
  have h₃ := commonRoot_lt hc hd hne
  apply slope_from_mass h₁ h₂ h₃
  by_cases hm : 0 < m
  · exact root_block_order ha hb hc hd hn hm h
  · rw [show m = 0 by omega, pow_zero]
    exact pow_le_one₀ h₁.le (commonRoot_le_one ha hb)

theorem binary_rate_bound (ha : State A) (hb : State B) (hc : State C) (hd : State D)
    (hne : C ≠ D) :
    let F := plainBlocks (binaryRows A B) (binaryRows C D)
    Tendsto (QRate.best F) atTop (nhds (sSup (blockSlopes F))) ∧
    sSup (eventualRates F) = sSup (blockSlopes F) ∧
    sSup (blockSlopes F) ≤ rootRatio A B C D := by
  have hs := binary_stable ha hb hc hd
  have hu : rootRatio A B C D ∈ upperBounds
      (blockSlopes (plainBlocks (binaryRows A B) (binaryRows C D))) := by
    rintro _ ⟨n,m,hn,h,rfl⟩
    exact (div_le_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)).mpr
      (binary_output_bound ha hb hc hd hne hn h)
  have bd : BddAbove (blockSlopes (plainBlocks (binaryRows A B) (binaryRows C D))) := ⟨_,hu⟩
  exact ⟨best_tendsto hs bd, eventual_sup_eq hs bd, (block_sup_lub hs bd).2 hu⟩

end QuantumCommon
