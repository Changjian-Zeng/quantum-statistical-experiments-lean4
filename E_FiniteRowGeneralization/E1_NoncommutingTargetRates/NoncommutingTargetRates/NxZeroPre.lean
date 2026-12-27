import NxZeroBase

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition
open NonorthogonalBalancing SupportCompletion CentralTargetRates Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {m l b g s t K : ℕ} {D T I J : Type}
    [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]
    {P Y : T → Sq D} {μ ρ α r δ τ : ℝ}
local notation "W" => Fin m → D
local notation "Side" => Fin b → D

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem zero_side_degree {A : Matrix W (Space m D I) ℂ}
    (ha : slotDegree g A) (K : Matrix I J ℂ) :
    slotDegree g (A * ((1:Sq W) ⊗ₖ K)) := by
  intro j
  have he : (A * ((1:Sq W) ⊗ₖ K)).submatrix id (fun x => (x,j)) =
      ∑ i, K i j • A.submatrix id (fun x => (x,i)) := by
    ext x y
    simp only [submatrix_apply,id_eq,Matrix.mul_apply,Fintype.sum_prod_type,
      kroneckerMap_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    rw [sum_comm]
    simp [Matrix.one_apply,ite_mul,mul_ite,mul_comm]
  rw [he]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (ha i)

omit [DecidableEq I] [DecidableEq J] in
theorem zero_side_fix (R X : Sq W) (A : Matrix W (Space m D I) ℂ)
    (B : Sq I) (K V : Matrix I J ℂ) (Z : Sq J)
    (ha : R * A * (X ⊗ₖ B) = A * (X ⊗ₖ B)) (hk : K * Z = B * V) :
    R * (A * ((1:Sq W) ⊗ₖ K)) * (X ⊗ₖ Z) =
      A * ((1:Sq W) ⊗ₖ K) * (X ⊗ₖ Z) := by
  have he : ((1:Sq W) ⊗ₖ K) * (X ⊗ₖ Z) = (X ⊗ₖ B) * ((1:Sq W) ⊗ₖ V) := by
    rw [← mul_kronecker_mul,← mul_kronecker_mul,hk,Matrix.one_mul,Matrix.mul_one]
  rw [← Matrix.mul_assoc R,Matrix.mul_assoc _ (_ ⊗ₖ _),Matrix.mul_assoc _ (_ ⊗ₖ _),
    he,← Matrix.mul_assoc _ (X ⊗ₖ B),ha,Matrix.mul_assoc]

theorem zero_side_pre (Φ : CPTPMap (Space m D I) W) (hg : krausDegree g Φ.toCPMap)
    (R X : T → Sq W) (B : T → Sq I) (Z : T → Sq J) (hz : ∀ i, (Z i).PosSemidef)
    (ha : ∀ k i, R i * Φ.kraus k * (X i ⊗ₖ B i) = Φ.kraus k * (X i ⊗ₖ B i))
    (h : Exact Z B) :
    ∃ F : CPTPMap (Space m D J) W, krausDegree g F.toCPMap ∧
      ∀ k i, R i * F.kraus k * (X i ⊗ₖ Z i) = F.kraus k * (X i ⊗ₖ Z i) := by
  obtain ⟨Ψ,hΨ⟩ := h
  let H := kronChannel (CPTPMap.id W) Ψ
  have hv (t : Fin H.krausLen) :
      H.kraus t = (1:Sq W) ⊗ₖ Ψ.kraus (finProdFinEquiv.symm t).2 := rfl
  refine ⟨Φ.comp H,fun k => ?_,fun k i => ?_⟩
  · let a : Fin Φ.krausLen × Fin H.krausLen := finProdFinEquiv.symm k
    change slotDegree g (Φ.kraus a.1 * H.kraus a.2)
    rw [hv]
    exact zero_side_degree (hg a.1) _
  · let a : Fin Φ.krausLen × Fin H.krausLen := finProdFinEquiv.symm k
    change R i * (Φ.kraus a.1 * H.kraus a.2) * _ = Φ.kraus a.1 * H.kraus a.2 * _
    rw [hv]
    obtain ⟨V,hV⟩ := zero_factor Ψ (hz i) (finProdFinEquiv.symm a.2).2
    rw [hΨ] at hV
    exact zero_side_fix _ _ _ _ _ _ _ (ha a.1 i) hV

end NoncommutingTargetRates
