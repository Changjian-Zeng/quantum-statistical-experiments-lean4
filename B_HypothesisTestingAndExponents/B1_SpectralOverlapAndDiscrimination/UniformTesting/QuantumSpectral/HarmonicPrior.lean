import QuantumSpectral.BodyAverages
import QuantumSpectral.BodyTangent
import QuantumSpectral.FactorFamily
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}

open ZeroInterDuality
variable {I : Type} [Fintype I] {w : I → ℝ} {A : I → Space m}

theorem harmonic_unit (ha : ∀ i, (A i).PosDef) (hw : Prior w)
    (h : ∑ i, w i • (A i)⁻¹ ≤ 1) (n : ℕ) : MixedDom A 1 n w := by
  have avg := sum_psd (fun i => w i • (matTensorPow (A i) n + body (A i)⁻¹ n -
      ((n:ℝ)+1) • (1 : Space (m^n)))) fun i =>
    (Matrix.le_iff.mp (body_tangent (ha i) n)).smul (hw.1 i)
  simp only [smul_sub,smul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,body_sum,
    ← Finset.sum_smul,hw.2,one_smul] at avg
  have le := body_mono h n
  rw [body_unit] at le
  have all := avg.add (Matrix.le_iff.mp le)
  rw [MixedDom,power_unit,Matrix.le_iff]
  convert all using 1
  rw [add_smul,one_smul]
  abel

private theorem rotate_inverse {X P Q : Space m} (hx : X.PosDef) (hp : P*Q = 1) :
    (Q * X * Qᴴ)⁻¹ = Pᴴ * X⁻¹ * P := by
  have hq := mul_eq_one_comm.mp hp
  have star : Qᴴ * Pᴴ = 1 := by rw [← conjTranspose_mul,hp,conjTranspose_one]
  have unit : X * X⁻¹ = 1 := mul_nonsing_inv X ((isUnit_iff_isUnit_det X).mp hx.isUnit)
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_assoc,← Matrix.mul_assoc Qᴴ,← Matrix.mul_assoc Qᴴ,
    star,Matrix.one_mul,← Matrix.mul_assoc,Matrix.mul_assoc Q,unit,Matrix.mul_one,hq]

theorem harmonic_prior {C : Space m} (ha : ∀ i, (A i).PosDef) (hc : C.PosDef)
    (hw : Prior w) (h : ∑ i, w i • (A i)⁻¹ ≤ C⁻¹) (n : ℕ) :
    MixedDom A C n w := by
  let P := rootAt 0 C
  obtain ⟨u,_,pd⟩ := root_both 0 hc
  have e : P * Pᴴ = C := by simpa [P] using u
  let Q := P⁻¹
  have pq : P * Q = 1 := mul_nonsing_inv P ((isUnit_iff_isUnit_det P).mp pd)
  have qp := mul_eq_one_comm.mp pq
  have one : Q*C*Qᴴ = 1 := by
    rw [← e, ← Matrix.mul_assoc,qp, Matrix.one_mul, ← conjTranspose_mul,qp,conjTranspose_one]
  let B := fun i => Q * A i * Qᴴ
  have hp (i) : (B i).PosDef :=
    (ha i).mul_mul_conjTranspose_same (B := Q)
      (Matrix.vecMul_injective_iff_isUnit.mpr (show IsUnit Q from ⟨⟨Q,P,qp,pq⟩,rfl⟩))
  have le := rotate_le h Pᴴ
  rw [conjTranspose_conjTranspose,← rotate_inverse hc pq,one,Matrix.inv_eq_right_inv (Matrix.one_mul (1 : Space m))] at le
  have hi : ∑ i, w i • (B i)⁻¹ ≤ 1 := by
    simp only [B,fun i => rotate_inverse (ha i) pq,Matrix.mul_sum,Finset.sum_mul,
      Matrix.mul_smul,Matrix.smul_mul] at le ⊢
    exact le
  have d := rotate_le (show matTensorPow (1:Space m) n ≤ _ from harmonic_unit hp hw hi n) (matTensorPow P n)
  have back (i) : P * B i * Pᴴ = A i := by
    unfold B
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,pq,Matrix.one_mul,Matrix.mul_assoc,
      ← conjTranspose_mul,pq,conjTranspose_one, Matrix.mul_one]
  rw [power_unit, Matrix.mul_one,word_adj,← word_mul,e,Matrix.mul_sum,Finset.sum_mul] at d
  simp only [Matrix.mul_smul,Matrix.smul_mul,← word_mul,back] at d
  exact d

end QuantumSpectral