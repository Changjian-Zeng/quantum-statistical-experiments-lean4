import UseColumn

noncomputable section
namespace AnchorLift
open Matrix QuantumCommon QCert BlockDiagMemory Real ConsumerShift ConsumerResolvent ConsumerColumn
open scoped MatrixOrder ComplexOrder Kronecker

variable {H O F : Type} [Fintype H] [DecidableEq H] [Fintype O] [DecidableEq O]
    [Fintype F] [DecidableEq F] {A : Sq H} {B : Sq O} {J : Matrix H F ℂ} {V : Matrix O F ℂ}
    {t δ R : ℝ}

theorem row_estimate (h : Row A B J V t δ R)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hj : Jᴴ * J = 1) (hv : Vᴴ * V = 1)
    (k : ℕ) :
    ∃ U : Matrix (Fin k → O) (Fin k → H) ℂ, U * rect J k = rect V k ∧
      (1 - U*Uᴴ).PosSemidef ∧ U * tensorPowerMat A k * Uᴴ ≤
        Real.exp ((k:ℝ)*δ+2*R+k*t) • tensorPowerMat B k := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hx,hy,he,hf,hm,hs,lo,hi⟩ := h
  obtain ⟨U,hu,ht,hp⟩ := from_moments ha.1 hb.1 hx hy he hf hj hv hm hs lo hi k
  exact ⟨U,hu,ht,Matrix.le_iff.mpr hp⟩

theorem supported_estimate (h : Supported A B J V t δ R)
    (ha : IsQuantumState A) (hj : Jᴴ * J = 1) (hv : Vᴴ * V = 1) (k : ℕ) :
    ∃ U : Matrix (Fin k → O) (Fin k → H) ℂ, U * rect J k = rect V k ∧
      (1 - U*Uᴴ).PosSemidef ∧ U * tensorPowerMat A k * Uᴴ ≤
        Real.exp ((k:ℝ)*δ+2*R+k*t) • tensorPowerMat B k := by
  obtain ⟨W,fw,dw,P,Y,T,hp,rfl,rfl,hy,h'⟩ := h
  rw [conjTranspose_mul, Matrix.mul_assoc,← Matrix.mul_assoc Pᴴ,hp,Matrix.one_mul] at hv
  obtain ⟨U,hu,ht,hb⟩ := row_estimate h' ha hy hj hv k
  refine ⟨rect P k * U, by rw [Matrix.mul_assoc,hu,rect_mul],?_,?_⟩
  · have h1 : LoewnerLE (Uᴴ*U) 1 := contraction_conjTranspose_mul_self ht
    have h2 : LoewnerLE ((rect P k * U)ᴴ * (rect P k * U)) 1 := by
      rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (rect P k)ᴴ,rect_iso hp,
        Matrix.one_mul]
      exact h1
    have h3 := contraction_conjTranspose_mul_self (M := (rect P k * U)ᴴ)
      (by rw [conjTranspose_conjTranspose]; exact h2)
    rw [conjTranspose_conjTranspose] at h3
    exact h3
  · change _ ≤ Real.exp ((k:ℝ)*δ+2*R+k*t) • rect (P*Y*Pᴴ) k
    rw [← rect_mul,← rect_mul,← rect_star,conjTranspose_mul]
    have e := (Matrix.le_iff.mp hb).mul_mul_conjTranspose_same (rect P k)
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul] at e
    apply Matrix.le_iff.mpr
    rw [show rect Y k = tensorPowerMat Y k from rfl]
    simpa only [Matrix.mul_assoc] using e

end AnchorLift
#print axioms AnchorLift.row_estimate
#print axioms AnchorLift.supported_estimate
