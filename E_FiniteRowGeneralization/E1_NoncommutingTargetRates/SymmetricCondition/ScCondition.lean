import ScBound

namespace SymmetricCondition
open Matrix
open scoped Matrix.Norms.L2Operator NNReal
variable {I T : Type} [Fintype I] [DecidableEq I] [Finite T]

theorem uniform_projection (P : T → Matrix I I ℂ) (hp : ∀ i, (P i)ᴴ = P i)
    (hi : ∀ i, P i * P i = P i) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ s : Finset T,
    ∀ E : Matrix (Fin n → I) (Fin n → I) ℂ, Eᴴ = E → E * E = E →
    LinearMap.range E.mulVecLin = (⨆ i ∈ s, LinearMap.range (Tens n (P i)).mulVecLin) →
    ∀ (H : Type) [Fintype H] (K : Matrix H (Fin n → I) ℂ),
    ‖K * E‖ ≤ C^n * (s.sup (fun i => ‖K * Tens n (P i)‖₊) : ℝ≥0) := by
  classical
  choose c hc h using fixed_group P hp hi
  obtain ⟨C,hC⟩ := (Set.finite_range c).bddAbove
  have hmax (s) : c s ≤ C := hC (Set.mem_range_self _)
  refine ⟨C,(hc ∅).trans (hmax _),?_⟩
  intro n hn s E hE hE' hr H _ K
  let b := s.sup fun i => ‖K * Tens n (P i)‖₊
  have hle : ∀ i ∈ s, ‖K * Tens n (P i)‖ ≤ (b : ℝ) :=
    fun _ hi' => NNReal.coe_le_coe.mpr (Finset.le_sup hi')
  exact (h s n hn E hE hE' hr H K b b.coe_nonneg hle).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_trans zero_le_one (hc s))
      (hmax s) _) b.coe_nonneg)

scoped notation "Ortho" => (fun {ι : Type} [Fintype ι] (S : Submodule ℂ (ι → ℂ)) =>
  Classical.choose (projection_exists S))

omit [DecidableEq I] in
theorem ortho_spec (S : Submodule ℂ (I → ℂ)) :
    (Ortho S)ᴴ = Ortho S ∧ Ortho S * Ortho S = Ortho S ∧
      LinearMap.range (Ortho S).mulVecLin = S :=
  Classical.choose_spec (projection_exists S)

omit [DecidableEq I] in
theorem ortho_power (S : Submodule ℂ (I → ℂ)) (n : ℕ) :
    Ortho (PowSpace n S) = Tens n (Ortho S) := by
  obtain ⟨hs,hi,hr⟩ := ortho_spec (PowSpace n S)
  obtain ⟨hs',hi',hr'⟩ := ortho_spec S
  exact projection_unique hs hi (by rw [← tens_star,hs']) (by rw [← tens_mul,hi'])
    (by rw [hr,tensor_range,hr'])

theorem symmetric_condition (S : T → Submodule ℂ (I → ℂ)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ s : Finset T,
    ∀ (H : Type) [Fintype H] (K : Matrix H (Fin n → I) ℂ),
    ‖K * Ortho (⨆ i ∈ s, PowSpace n (S i))‖ ≤
      C^n * (s.sup (fun i => ‖K * Tens n (Ortho (S i))‖₊) : ℝ≥0) := by
  obtain ⟨C,hC,h⟩ := uniform_projection (fun i => Ortho (S i))
    (fun i => (ortho_spec _).1) (fun i => (ortho_spec _).2.1)
  refine ⟨C,hC,?_⟩
  intro n hn s H _ K
  obtain ⟨hs,hi,hr⟩ := ortho_spec (⨆ i ∈ s, PowSpace n (S i))
  refine h n hn s _ hs hi ?_ H K
  rw [hr]
  exact iSup_congr fun i => iSup_congr fun _ => by rw [tensor_range,(ortho_spec _).2.2]

end SymmetricCondition
