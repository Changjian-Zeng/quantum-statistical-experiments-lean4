import QuantumCommon.SingularPairBase

/-! Simultaneous diagonalisation by invertible congruence, without
faithfulness or a full-rank sum. The zero eigenspace is kept in the
ambient index type. -/
namespace QuantumCommon
open QCert Matrix
open scoped ComplexOrder
set_option maxHeartbeats 1200000
variable {I : Type} [Fintype I] [DecidableEq I] {A B : Sq I}

private theorem pullback_projection {P E : Sq I}
    (ha : A.PosSemidef) (hb : B.PosSemidef) (hp : IsUnit P)
    (he : E * E = E) (hs : A+B = P*E*Pᴴ) :
    ∃ (V : Sq I) (a b : I → ℝ), IsUnit V ∧ (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧
      A = V * realDiag a * Vᴴ ∧ B = V * realDiag b * Vᴴ := by
  let T := P⁻¹
  have h₁ : T*P = 1 := Matrix.nonsing_inv_mul _ (P.isUnit_iff_isUnit_det.mp hp)
  have h₂ : P*T = 1 := Matrix.mul_nonsing_inv _ (P.isUnit_iff_isUnit_det.mp hp)
  have h₃ : Pᴴ*Tᴴ = 1 := by rw [← conjTranspose_mul, h₁, conjTranspose_one]
  have h₄ : Tᴴ*Pᴴ = 1 := by rw [← conjTranspose_mul, h₂, conjTranspose_one]
  have eq : T*A*Tᴴ + T*B*Tᴴ = E := by
    rw [← Matrix.add_mul, ← Matrix.mul_add, hs, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      h₁, Matrix.one_mul, Matrix.mul_assoc, h₃, Matrix.mul_one]
  obtain ⟨U,a,b,hu,ha',hb',ea,eb⟩ := projection_pair (ha.mul_mul_conjTranspose_same T)
    (hb.mul_mul_conjTranspose_same T) (by rw [eq, he])
  have recover (X : Sq I) (z : I → ℝ) (hx : T*X*Tᴴ = U * realDiag z * Uᴴ) :
      X = P * U * realDiag z * (P * U)ᴴ := by
    have heq := congrArg (fun M => P * M * Pᴴ) hx
    change P * (T * X * Tᴴ) * Pᴴ = P * (U * realDiag z * Uᴴ) * Pᴴ at heq
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h₂, Matrix.one_mul, Matrix.mul_assoc X, h₄,
      Matrix.mul_one] at heq
    rw [heq, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  exact ⟨P*U,a,b,hp.mul hu,ha',hb',recover A a ea,recover B b eb⟩

theorem exists_psd_pair_of_sum_posDef (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hs : (A+B).PosDef) :
    ∃ (V : Sq I) (a b : I → ℝ), IsUnit V ∧ (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧
      A = V * diagonal (fun i => (a i : ℂ)) * Vᴴ ∧
      B = V * diagonal (fun i => (b i : ℂ)) * Vᴴ := by
  let P := mpow (A+B) (1/2)
  have hp : P.PosDef := mpow_posDef hs _
  apply pullback_projection ha hb hp.isUnit (Matrix.one_mul (1 : Sq I))
  rw [Matrix.mul_one, hp.1.eq]
  unfold P
  rw [← mpow_add hs, show (1:ℝ)/2+1/2 = 1 by norm_num, mpow_one hs]

private theorem normalized_support {S : Sq I} (hs : S.PosSemidef) :
    ∃ P E : Sq I, IsUnit P ∧ E*E = E ∧ S = P*E*Pᴴ := by
  let U : Sq I := hs.1.eigenvectorUnitary
  let d := hs.1.eigenvalues
  let c : I → ℝ := fun i => if d i = 0 then 1 else Real.sqrt (d i)
  let e : I → ℝ := fun i => if d i = 0 then 0 else 1
  have hu : IsUnit U := Unitary.isUnit_coe (U := hs.1.eigenvectorUnitary)
  have hc : (realDiag c).PosDef := by
    apply realDiag_pos
    intro i
    have hi : 0 ≤ d i := hs.eigenvalues_nonneg i
    unfold c
    split
    · exact zero_lt_one
    · exact Real.sqrt_pos.mpr (lt_of_le_of_ne hi (Ne.symm ‹d i ≠ 0›))
  have he : (fun i => e i * e i) = e := by
    funext i
    unfold e
    split <;> simp
  have hce : (fun i => c i * e i * c i) = d := by
    funext i
    by_cases hi : d i = 0
    · simp [c,e,hi]
    · simp only [c,e,ite_eq_right hi,mul_one]
      exact Real.mul_self_sqrt (hs.eigenvalues_nonneg i)
  refine ⟨U * realDiag c,realDiag e,hu.mul hc.isUnit,by rw [realDiag_mul,he],?_⟩
  rw [conjTranspose_mul,hc.1.eq,Matrix.mul_assoc U,
    ← Matrix.mul_assoc _ (realDiag c) Uᴴ, Matrix.mul_assoc U,
    realDiag_mul,realDiag_mul,hce]
  exact spec_eq hs.1

theorem exists_psd_pair (ha : A.PosSemidef) (hb : B.PosSemidef) :
    ∃ (V : Sq I) (a b : I → ℝ), IsUnit V ∧ (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧
      A = V * diagonal (fun i => (a i : ℂ)) * Vᴴ ∧
      B = V * diagonal (fun i => (b i : ℂ)) * Vᴴ := by
  obtain ⟨P,E,hp,he,hs⟩ := normalized_support (ha.add hb)
  exact pullback_projection ha hb hp he hs

end QuantumCommon
