import QuantumSpectral.ShearLower
import QuantumSpectral.ShearUpper
import QuantumSpectral.CompactDominance
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}
open Set ZeroInterDuality

def MinimalSize (A : Circle → Space 2) (C : Space 2) (n : ℕ) (k : ℕ) : Prop :=
  ∃ p : Fin k → Circle, ∃ w : Fin k → ℝ, Prior w ∧ MixedDom (A ∘ p) C n w

theorem shear_minimum (n : ℕ) :
    IsLeast {k | MinimalSize shearFamily 1 n k} (n+1) := by
  obtain ⟨p,w,hw,h⟩ := shear_blocks n
  refine ⟨⟨p,w,hw,h n le_rfl⟩,?_⟩
  rintro k ⟨q,v,hv,hit⟩
  exact Nat.succ_le_of_lt (lt_of_not_ge fun le => shear_failure_of_le q v hv le hit)

theorem shear_max : TrialMax shearFamily 1 := by
  intro n f hf
  obtain ⟨p,w,hw,h⟩ := shear_blocks n
  have l := (mixed_iff_trials (A := shearFamily ∘ p)
    (fun i => (shear_positive (p i)).posSemidef) PosSemidef.one hw.1).mp (h n le_rfl) f hf
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => f (shearFamily (p i)))
    Finset.univ_nonempty
  refine ⟨p i,l.trans ?_⟩
  calc
    _ ≤ ∑ j, w j * f (shearFamily (p i)) :=
      Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hi j hj) (hw.1 j)
    _ = _ := by rw [← Finset.sum_mul,hw.2,one_mul]

theorem shear_separation :
    Measured shearFamily 1 ∧
    (∀ k : ℕ, ∀ p : Fin k → Circle, ¬ FixedDom (shearFamily ∘ p) 1) ∧
    ∀ n : ℕ, IsLeast {k | MinimalSize shearFamily 1 n k} (n+1) := by
  refine ⟨trial_measure shear_continuous (fun z => (shear_positive z).posSemidef)
    PosSemidef.one shear_max,?_,shear_minimum⟩
  rintro k p ⟨w,hw,h⟩
  exact shear_failure p w hw (h k)

theorem scalar_word (Z : Space m) (c : ℝ) (n : ℕ) :
    matTensorPow (c • Z) n = (c^n) • matTensorPow Z n := by
  induction n with
  | zero =>
    change (1 : Space 1) = (c^0) • (1 : Space 1)
    simp
  | succ n ih =>
    change matTensor (matTensorPow (c • Z) n) (c • Z) =
      (c^(n+1)) • matTensor (matTensorPow Z n) Z
    rw [ih,pow_succ]
    ext i j
    simp only [matTensor_apply,Matrix.smul_apply,Complex.real_smul,Complex.ofReal_mul]
    ring

theorem mixed_scale {I : Type} [Fintype I] (A : I → Space m) (C : Space m)
    {c : ℝ} (hc : 0 < c) (n : ℕ) (w : I → ℝ) :
    MixedDom (fun i => c • A i) (c • C) n w ↔ MixedDom A C n w := by
  simp only [MixedDom,scalar_word]
  simp_rw [smul_comm (w _) (c^n),← Finset.smul_sum]
  exact smul_le_smul_iff_of_pos_left (pow_pos hc n)

end QuantumSpectral
