import QuantumSpectral.MeetData

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {d n : ℕ} {R S X Y : Space d}


/-- Every left endomorphism with image in the same line acts by a common
scalar on every column of X. No choice of a nonzero column is needed. -/
theorem meet_scalar (hr : R.rank ≤ 1) (hx : R*X = X) (D : Space d) :
    ∃ c : ℂ, R * D * X = c • X := by
  let V := LinearMap.range R.mulVecLin
  have dim : Module.finrank ℂ V ≤ 1 := hr
  obtain ⟨u,gen⟩ := finrank_le_one_iff.mp dim
  let z : V := ⟨R *ᵥ (D *ᵥ u.val),⟨D *ᵥ u.val,rfl⟩⟩
  obtain ⟨c,hc⟩ := gen z
  have eq : R *ᵥ (D *ᵥ u.val) = c • u.val := congrArg Subtype.val hc.symm
  refine ⟨c,Matrix.mulVec_injective ?_⟩
  funext y
  let x : V := ⟨X *ᵥ y,⟨X *ᵥ y,by rw [mulVecLin_apply,mulVec_mulVec,hx]⟩⟩
  obtain ⟨t,ht⟩ := gen x
  have xt : X *ᵥ y = t • u.val := congrArg Subtype.val ht.symm
  rw [← mulVec_mulVec,← mulVec_mulVec,smul_mulVec,xt,mulVec_smul,mulVec_smul,eq,
    smul_comm t c]

/-- Orthogonal projection onto the row space of X. -/
def meetRight (X : Space d) := supportProj (Xᴴ*X)

theorem meet_right_h (X : Space d) : (meetRight X)ᴴ = meetRight X :=
  (supportProj_isHermitian (posSemidef_conjTranspose_mul_self X).isHermitian).eq

theorem meet_right_idem (X : Space d) : meetRight X * meetRight X = meetRight X :=
  supportProj_idem (posSemidef_conjTranspose_mul_self X).isHermitian

theorem meet_right_factor (X : Space d) :
    meetRight X = (matPosRpow (Xᴴ * X) (-1) * Xᴴ) * X := by
  let a := isPSD_conjTranspose_mul X
  have p := matPosRpow_mul_matPosRpow a.1 (-1) 1
  rw [matPosRpow_one_eq_self a,neg_add_cancel] at p
  rw [Matrix.mul_assoc,p]
  rfl

theorem meet_right_fix (X : Space d) : X * meetRight X = X := by
  have p : meetRight X * (Xᴴ * X) = Xᴴ * X :=
    supportProj_mul_self_psd (isPSD_conjTranspose_mul X)
  have z : X * (1 - meetRight X) = 0 := by
    apply conjTranspose_mul_self_eq_zero.mp
    rw [conjTranspose_mul,conjTranspose_sub,conjTranspose_one,meet_right_h,
      ← Matrix.mul_assoc,Matrix.mul_assoc _ Xᴴ X,Matrix.sub_mul,Matrix.one_mul,p,
      sub_self,Matrix.zero_mul]
  rw [Matrix.mul_sub,Matrix.mul_one,sub_eq_zero] at z
  exact z.symm

theorem meet_right_bound (X : Space d) : meetRight X * (meetRight X)ᴴ ≤ 1 := by
  rw [meet_right_h,meet_right_idem,Matrix.le_iff]
  have p := posSemidef_self_mul_conjTranspose (1 - meetRight X)
  rwa [conjTranspose_sub,conjTranspose_one,meet_right_h,Matrix.mul_sub,Matrix.mul_one,
    Matrix.sub_mul,Matrix.one_mul,meet_right_idem,sub_self,sub_zero] at p

theorem meet_right_scalar (hr : R.rank ≤ 1) (hx : R*X = X) (Y : Space d) :
    ∃ c : ℂ, R * Y * meetRight X = c • X := by
  rw [meet_right_factor,← Matrix.mul_assoc,Matrix.mul_assoc R Y]
  exact meet_scalar hr hx _

theorem meet_right_gram (X : Space d) {A : Set (Space d)} (hy : Y ∈ gramSet A) :
    Y * meetRight X ∈ gramSet A := by
  obtain ⟨D,hd,le⟩ := hy
  have h := (Matrix.le_iff.mp (meet_right_bound X)).mul_mul_conjTranspose_same Y
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul] at h
  refine ⟨D,hd,le_trans ?_ le⟩
  rw [Matrix.le_iff,Matrix.conjTranspose_mul]
  simpa only [Matrix.mul_assoc] using h

variable {B C : Space d}

/-- Compression on the right preserves all original gram tests.
Rank zero, repeated eigenvalues and singular labels need no separate cases. -/
theorem meet_sync (rk : R.rank ≤ 1) (_xx : X ≠ 0) (rx : R * X = X)
    {n : ℕ} {p q : Space d → ℂ} {ε : ℝ}
    (hp : Homogeneous n p) (hq : Homogeneous n q) (px : p X = 1) (qx : q X = 1)
    (bp : ∀ Y ∈ singleSet B, ‖p Y‖ ≤ ε) (bq : ∀ Y ∈ singleSet C, ‖q Y‖ ≤ ε) :
    ∃ f g : Space d → ℂ, Poly f ∧ Poly g ∧ f X=1 ∧ g X=1 ∧
      (∀ Y ∈ singleSet B, ‖f Y‖ ≤ ε) ∧ (∀ Y ∈ singleSet C, ‖g Y‖ ≤ ε) ∧
      (∀ Y, f (R*Y)=g (R*Y)) := by
  have m : MatrixPoly (fun Y => Y * meetRight X) :=
    MatrixPoly.id.mul (MatrixPoly.const _)
  refine ⟨fun Y => p (Y * meetRight X), fun Y => q (Y * meetRight X),
    m.pull hp.poly, m.pull hq.poly,?_,?_,?_,?_,?_⟩
  · dsimp only; rw [meet_right_fix,px]
  · dsimp only; rw [meet_right_fix,qx]
  · exact fun _ hy => bp _ (meet_right_gram X hy)
  · exact fun _ hy => bq _ (meet_right_gram X hy)
  intro Y
  obtain ⟨c,e⟩ := meet_right_scalar rk rx Y
  dsimp only
  rw [e,hp.scale,hq.scale,px,qx]

end QuantumSpectral
