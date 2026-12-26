import MeshExact

noncomputable section
namespace AnchorLift
open Matrix QuantumCommon QCert BlockDiagMemory WordFixed RegularBridge Real
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 2500000

variable {I : Type} [Fintype I] {A B : Sq I} {c : ℝ}

omit [Fintype I] in
theorem edge_scale (B : Sq I) (c : ℝ) (n : ℕ) :
    tensorPowerMat (exp c • B) n = exp (c*n) • tensorPowerMat B n := by
  rw [mul_comm c,exp_nat_mul]
  ext u v : 1
  simp only [tensorPowerMat_apply,Matrix.smul_apply,Complex.real_smul,
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Complex.ofReal_pow]

theorem edge_power (p : A.PosSemidef) (_q : B.PosSemidef)
    (h : A ≤ exp c • B) (n : ℕ) :
    tensorPowerMat A n ≤ exp (c*n) • tensorPowerMat B n := by
  classical
  rw [← edge_scale]
  exact Matrix.le_iff.mpr (indexOrder_tensor_mono p (Matrix.le_iff.mp h) n)

theorem edge_eval (p : A.PosSemidef) (x : I → ℂ) (n : ℕ) :
    let z := fun u : Fin n → I => ∏ i, x (u i)
    (star z ⬝ᵥ tensorPowerMat A n *ᵥ z).re = (star x ⬝ᵥ A *ᵥ x).re ^ n := by
  intro z
  have a : tensorPowerMat A n *ᵥ z = fun u => ∏ i, (A *ᵥ x) (u i) := by
    funext u
    simp only [z,mulVec,dotProduct,tensorPowerMat_apply,← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum (fun i t => A (u i) t * x t)).symm
  have k : star z ⬝ᵥ tensorPowerMat A n *ᵥ z = (star x ⬝ᵥ A *ᵥ x)^n := by
    rw [a]
    calc
      _ = ∑ u : Fin n → I, ∏ i, star (x (u i)) * (A *ᵥ x) (u i) := by
        simp only [z,dotProduct,Pi.star_apply,star_prod,Finset.prod_mul_distrib]
      _ = ∏ _ : Fin n, ∑ t, star (x t) * (A *ᵥ x) t :=
        (Fintype.prod_sum (fun (_ : Fin n) t => star (x t) * (A *ᵥ x) t)).symm
      _ = _ := by simp [dotProduct]
  have r : star x ⬝ᵥ A *ᵥ x = ((star x ⬝ᵥ A *ᵥ x).re : ℂ) := by
    exact Complex.ext rfl (p.isHermitian.im_star_dotProduct_mulVec_self x)
  rw [k]
  exact congrArg Complex.re ((congrArg (fun t : ℂ => t^n) r).trans (Complex.ofReal_pow _ _).symm)

theorem edge_root (p : A.PosSemidef) (q : B.PosSemidef) {n : ℕ}
    (hn : 0 < n) (h : tensorPowerMat A n ≤ exp (c*n) • tensorPowerMat B n) :
    A ≤ exp c • B := by
  rw [← edge_scale] at h
  have v := q.smul (exp_pos c).le
  apply read_le p.isHermitian v.isHermitian
  intro x
  apply (pow_le_pow_iff_left₀ (Complex.nonneg_iff.mp (p.dotProduct_mulVec_nonneg x)).1
    (Complex.nonneg_iff.mp (v.dotProduct_mulVec_nonneg x)).1 hn.ne').mp
  let z := fun u : Fin n → I => ∏ i, x (u i)
  have d := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp h).dotProduct_mulVec_nonneg z)).1
  rw [sub_mulVec,dotProduct_sub,Complex.sub_re] at d
  rw [← edge_eval p x n,← edge_eval v x n]
  exact sub_nonneg.mp d

end AnchorLift
#print axioms AnchorLift.edge_scale
#print axioms AnchorLift.edge_power
#print axioms AnchorLift.edge_eval
#print axioms AnchorLift.edge_root
