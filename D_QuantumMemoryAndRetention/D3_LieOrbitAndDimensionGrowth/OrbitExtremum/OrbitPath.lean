import PulseRows
import GibbsCommutant

noncomputable section
namespace LieMemory
open Matrix NormedSpace
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {d : ℕ} {X Y : Space d}
set_option maxHeartbeats 800000

def pathDirection (X Y : Space d) (t : ℝ) :=
  let P := pulseRow X Y t
  let U := CFC.rpow P (-(1:ℝ)/2)
  U * deriv (pulseRow X Y) t * U

theorem path_positive (hx : X.PosDef) (hy : Y.PosDef) :
    pulseRow X Y 0 = X ∧ pulseRow X Y 1 = Y ∧ ∀ t, (pulseRow X Y t).PosDef := by
  refine ⟨?_,pulseRow_one hx hy,fun t => ?_⟩
  · rw [pulseRow,zero_smul,exp_zero,Matrix.mul_one,phaseGram hx]
  · have hd : (direction X Y).IsHermitian := cfc_predicate Real.log _
    have hu : IsUnit (phaseField X 1) := Matrix.isUnit_exp _
    exact (exp_positive (hd.smul (star_trivial t))).mul_mul_conjTranspose_same
      (Matrix.vecMul_injective_of_isUnit hu)

private theorem path_normalize {P : Space d} (hp : P.PosDef) :
    let U := CFC.rpow P (-(1:ℝ)/2)
    Uᴴ = U ∧ U * P * U = 1 := by
  let U := CFC.rpow P (-(1:ℝ)/2)
  have hU : IsStrictlyPositive U := IsStrictlyPositive.rpow _ _ hp.isStrictlyPositive
  have hs : Uᴴ = U := hU.isSelfAdjoint
  have ht : phaseField P 1 * U = 1 := by
    unfold U
    rw [show CFC.rpow P (-(1:ℝ)/2) = cfc (fun x : ℝ => x ^ (-(1:ℝ)/2)) P from
      CFC.rpow_eq_cfc_real hp.isStrictlyPositive.nonneg,← scaled_log_exp hp.isStrictlyPositive,
      phaseField,one_smul]
    change exp ((1/2:ℝ) • CFC.log P) * exp ((-(1:ℝ)/2) • CFC.log P) = 1
    rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_left _).smul_right _),
      ← add_smul,show (1/2:ℝ) + -1/2 = 0 by norm_num,zero_smul,exp_zero]
  have hg := congrArg Matrix.conjTranspose (mul_eq_one_comm.mp ht)
  rw [conjTranspose_mul,hs,conjTranspose_one] at hg
  refine ⟨hs,?_⟩
  change U * P * U = 1
  calc
    U * P * U = U * (phaseField P 1 * (phaseField P 1)ᴴ) * U := by rw [phaseGram hp]
    _ = 1 := by rw [← Matrix.mul_assoc,mul_eq_one_comm.mp ht,Matrix.one_mul,hg]

theorem path_anchor_conj {P W : Space d} (hp : P.PosDef) (hw : Wᴴ * W = 1) :
    W * anchor P * Wᴴ = anchor (W * P * Wᴴ) := by
  let E : (Space d)ˣ := ⟨W,Wᴴ,mul_eq_one_comm.mp hw,hw⟩
  have hs : (anchor P).IsHermitian := cfc_predicate Real.log P
  have ht : (W * anchor P * Wᴴ).IsHermitian := by
    rw [IsHermitian,conjTranspose_mul,conjTranspose_conjTranspose,
      conjTranspose_mul,hs.eq,Matrix.mul_assoc]
  have he : exp (W * anchor P * Wᴴ) = W * exp (anchor P) * Wᴴ :=
    Matrix.exp_units_conj E _
  have he' : exp (anchor P) = P := CFC.exp_log _ hp.isStrictlyPositive
  rw [← CFC.log_exp _ (show IsSelfAdjoint _ from ht),he,he']
  rfl

theorem path_derivative (X Y : Space d) (t : ℝ) :
    let D := direction X Y
    let G := exp ((t/2) • D) * phaseField X 1
    Gᴴ * G = pulseRow X Y t ∧ Gᴴ * D * G = deriv (pulseRow X Y) t := by
  let D := direction X Y
  let S := phaseField X 1
  let H := exp ((t/2) • D)
  have hs : Sᴴ = S := by
    have h : (cfc Real.log X).IsHermitian := cfc_predicate Real.log _
    unfold S
    rw [phaseField,one_smul]
    exact (h.smul (star_trivial (1/2:ℝ))).exp.eq
  have hd : D.IsHermitian := cfc_predicate Real.log _
  have hh : Hᴴ = H := (hd.smul (star_trivial (t/2))).exp.eq
  have he : H * H = exp (t • D) := by
    unfold H
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _),← add_smul,add_halves]
  have hc : Commute D H := ((Commute.refl D).smul_right (t/2)).exp_right
  have ht : HasDerivAt (pulseRow X Y) (S * (exp (t • D) * D) * Sᴴ) t :=
    ((hasDerivAt_exp_smul_const D t).const_mul S).mul_const Sᴴ
  constructor
  · change (H * S)ᴴ * (H * S) = S * exp (t • D) * Sᴴ
    rw [conjTranspose_mul,hh,hs,← he]
    simp only [Matrix.mul_assoc]
  · change (H * S)ᴴ * D * (H * S) = _
    rw [ht.deriv,conjTranspose_mul,hh,hs,← he]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D H,hc.eq,Matrix.mul_assoc]

theorem path_frame (hx : X.PosDef) (hy : Y.PosDef) (t : ℝ) :
    ∃ W : Space d, Wᴴ * W = 1 ∧
      W * anchor (pulseRow X Y t) * Wᴴ =
        anchor (exp ((t/2) • direction X Y) * X * exp ((t/2) • direction X Y)) ∧
      W * pathDirection X Y t * Wᴴ = direction X Y := by
  let D := direction X Y
  let H := exp ((t/2) • D)
  let G := H * phaseField X 1
  let P := pulseRow X Y t
  let U := CFC.rpow P (-(1:ℝ)/2)
  let W := G * U
  have hp : P.PosDef := (path_positive hx hy).2.2 t
  have hs : Uᴴ = U := (path_normalize hp).1
  have hn : U * P * U = 1 := (path_normalize hp).2
  have hg : Gᴴ * G = P := (path_derivative X Y t).1
  have hw : Wᴴ * W = 1 := by
    unfold W
    rw [conjTranspose_mul,hs,Matrix.mul_assoc,← Matrix.mul_assoc Gᴴ G,hg,← Matrix.mul_assoc,hn]
  have hw' := mul_eq_one_comm.mp hw
  refine ⟨W,hw,?_,?_⟩
  · have hd : D.IsHermitian := cfc_predicate Real.log _
    have hh : Hᴴ = H := (hd.smul (star_trivial (t/2))).exp.eq
    have eq : W * P * Wᴴ = H * X * H := by
      calc
        W * P * Wᴴ = G * (U * P * U) * Gᴴ := by
          unfold W
          rw [conjTranspose_mul,hs]
          simp only [Matrix.mul_assoc]
        _ = G * Gᴴ := by rw [hn,Matrix.mul_one]
        _ = H * X * H := by
          unfold G
          rw [conjTranspose_mul,hh,← Matrix.mul_assoc,Matrix.mul_assoc H,phaseGram hx]
    exact (path_anchor_conj hp hw).trans (congrArg anchor eq)
  · have hl : pathDirection X Y t = Wᴴ * D * W := by
      have hder : Gᴴ * D * G = deriv (pulseRow X Y) t := (path_derivative X Y t).2
      change U * deriv (pulseRow X Y) t * U = (G * U)ᴴ * D * (G * U)
      rw [← hder,conjTranspose_mul G U,hs]
      simp only [Matrix.mul_assoc]
    rw [hl,Matrix.mul_assoc W (Wᴴ * D * W) Wᴴ,Matrix.mul_assoc (Wᴴ * D) W Wᴴ,hw',
      Matrix.mul_one,← Matrix.mul_assoc W Wᴴ D,hw',Matrix.one_mul]

end LieMemory
