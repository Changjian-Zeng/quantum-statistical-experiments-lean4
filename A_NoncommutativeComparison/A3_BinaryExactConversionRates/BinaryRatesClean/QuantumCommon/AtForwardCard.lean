import QuantumCommon.AtForwardOrbit

/-! A bound for the number of distinct positive spectral tags,
    independent of the multiplicities of the eigenspaces. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
set_option maxHeartbeats 2000000

variable {I α : Type} [Fintype I] [DecidableEq I] [Fintype α]
  {M : Sq I} {v : α → ℝ} {E : α → Sq I} {S : StarSubalgebra ℂ (Sq I)}

omit [DecidableEq I] in
theorem AtSpectrum.extract (h : AtSpectrum M v E) (a : α → ℂ) (j : α) :
    (∑ i, a i • E i) * E j = a j • E j := by
  classical
  rw [Matrix.sum_mul, Finset.sum_eq_single j, Matrix.smul_mul, h.idem]
  · intro i _ hij
    rw [Matrix.smul_mul, h.orth i j hij, smul_zero]
  · simp

theorem AtSpectrum.card_le (h : AtSpectrum M v E) (hm : M ∈ S) :
    Fintype.card α ≤ Module.finrank ℂ S := by
  let L : (α → ℂ) →ₗ[ℂ] S :=
    { toFun := fun a => ⟨∑ i, a i • E i, S.sum_mem fun i _ => S.smul_mem (h.mem hm i) (a i)⟩
      map_add' := by
        intro a b
        apply Subtype.ext
        change (∑ i, (a i + b i) • E i) = (∑ i, a i • E i) + ∑ i, b i • E i
        simp only [add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro c a
        apply Subtype.ext
        change (∑ i, (c * a i) • E i) = c • (∑ i, a i • E i)
        simp only [Finset.smul_sum, mul_smul] }
  have hi : Function.Injective L := by
    intro a b hab
    funext j
    have eq : (∑ i, a i • E i) = ∑ i, b i • E i := congrArg Subtype.val hab
    have hx := congrArg (fun A : Sq I => A * E j) eq
    change (∑ i, a i • E i) * E j = (∑ i, b i • E i) * E j at hx
    rw [h.extract, h.extract] at hx
    exact (smul_left_injective ℂ (h.ne j)) hx
  let _ : Module.Finite ℂ S :=
    Module.Finite.of_injective S.toSubalgebra.val.toLinearMap (fun _ _ e => Subtype.ext e)
  simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hi

theorem atForward_card {n : ℕ} {B : Sq (Fin n → I)} {F : α → Sq (Fin n → I)}
    (hm : B ∈ arcOrbit I n) (h : AtSpectrum B v F) :
    Fintype.card α ≤ (n+1)^(Fintype.card I ^ 2) :=
  (h.card_le hm).trans (arcOrbit_finrank I n)

end QuantumCommon
