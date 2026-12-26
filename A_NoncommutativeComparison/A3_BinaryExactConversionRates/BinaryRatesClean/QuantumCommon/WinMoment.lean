import QuantumCommon.WinMomentMap

/-! A common dyadic grid for a single family of signed moment comparisons. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert Finset
open scoped ComplexOrder
set_option maxHeartbeats 1000000

variable {U V I : Type} [Fintype U] [Fintype V] [Fintype I] [DecidableEq I]
    {P : U → Sq I} {Q : V → Sq I} {x : U → ℝ} {y : V → ℝ} {c : ℝ}

/-- The same scale and both label maps work at every point of the interval. -/
theorem winMoment_interval (hp : ∀ i, (P i).PosSemidef) (hq : ∀ j, (Q j).PosSemidef)
    (ht : ∑ i, P i = ∑ j, Q j) (hx : ∀ i, 0 < x i ∧ x i ≤ 1)
    (hy : ∀ j, 0 < y j ∧ y j ≤ 1) (hc : 1 ≤ c) (hm : WinMoment P Q x y c) :
    ∃ (p K : ℕ) (a : U → ℕ) (b : V → ℕ), 8*c ≤ 2^p ∧ (2:ℝ)^p < 16*c ∧
      (∀ i, a i ≤ K) ∧ (∀ j, b j ≤ K) ∧
      (∀ i, 2^a i * ((2:ℝ)^p)⁻¹ ≤ (x i)⁻¹) ∧
      (∀ j, ((2:ℝ)^p*y j)⁻¹ ≤ 2^b j * ((2:ℝ)^p)⁻¹) ∧ BinInterval P Q a b := by
  obtain ⟨p,hp₁,hp₂⟩ := winMoment_shift hc
  choose a ha ha' using fun i => winMoment_floor p (hx i)
  choose b hb hb' using fun j => winMoment_ceil hc hp₁ (hy j)
  refine ⟨p, max (univ.sup a) (univ.sup b), a, b, hp₁, hp₂, ?_, ?_, ha, hb, ?_⟩
  · exact fun i => (Finset.le_sup (f := a) (mem_univ i)).trans (le_max_left _ _)
  · exact fun j => (Finset.le_sup (f := b) (mem_univ j)).trans (le_max_right _ _)
  · exact winInterval_close fun _ hl hu hz =>
      winMoment_nonzero hp hq ht (fun i => (hx i).1) (fun j => (hy j).1)
        (lt_of_lt_of_le zero_lt_one hc) hm (by positivity) ha' hb' hl hu hz

end QuantumCommon
