import PinRevSpanCompress

noncomputable section
namespace PinRev
open Matrix QCert QuantumCommon BlockDiagMemory WordFixed RegularBridge AnchorLift
open PinOrd CongruentForms Real Filter Topology
open scoped MatrixOrder ComplexOrder ComplexConjugate Kronecker
set_option maxHeartbeats 1900000
variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ} {B : Sq D}
  {t δ ε H β s c : ℝ}

variable {L A : Sq D} {r : ℝ}

theorem mass_square (ha : A.PosDef) (s : ℝ) :
    massPower A s * (massPower A s)ᴴ = atAnglePower A (2 * (2*s)) := by
  have e := (mass_angle ha (-(2*s))).1
  rw [neg_neg,neg_mul_neg] at e
  rw [← e]
  obtain ⟨P,x,h,hx,eq⟩ := mass_spectrum ha
  have p := (mass_angle ha (-s)).2
  rw [neg_neg] at p
  rw [p.isHermitian.eq,← eq,mass_power h hx,mass_power h hx,WindowBridge.spectral_mul h]
  congr 1
  funext j
  rw [← Real.rpow_add (hx j),two_mul]

theorem angle_identity (D : Type) [Fintype D] [DecidableEq D] (s : ℝ) :
    atAnglePower (1:Sq D) (2*s) = 1 := by
  have h := (mass_angle (Matrix.PosDef.one (n:=D) (R:=ℂ)) (-s)).1
  rw [neg_neg,neg_mul_neg] at h
  have d := mass_exp (D:=D) 0 (-s)
  rw [exp_zero,one_smul,neg_neg,mul_zero,exp_zero,one_smul] at d
  exact h.symm.trans d

theorem compress_fraction (ha : A.PosDef) (hl : L*Lᴴ ≤ 1) (h : L*A*Lᴴ ≤ exp r • (1:Sq D))
    (hs : 0 < s) (hu : s < 1/4) :
    (L * massPower A s)ᴴ * (L * massPower A s) ≤ exp (2*s*r) • (1:Sq D) := by
  have p := (scaled_fraction ha Matrix.PosDef.one hl h
    (show 0 < 2*s by positivity) (by linarith)).1
  rw [angle_identity] at p
  apply RayForms.gram_swap (exp_pos _).le
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc L (massPower A s)
    (massPower A s)ᴴ,mass_square ha]
  exact p

theorem vector_bound {x : D → ℂ} (hx : (star x ⬝ᵥ x).re = 1)
    (h : Lᴴ * L ≤ exp r • (1:Sq D)) (a : ℝ) :
    (star ((exp a • L) *ᵥ x) ⬝ᵥ (exp a • L) *ᵥ x).re ≤ exp (a+a+r) := by
  have p := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp h).dotProduct_mulVec_nonneg x)).1
  rw [Matrix.sub_mulVec,dotProduct_sub,Complex.sub_re,Matrix.smul_mulVec,Matrix.one_mulVec,
    dotProduct_smul,Complex.real_smul,Complex.re_ofReal_mul,hx,mul_one,sub_nonneg] at p
  rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,conjTranspose_smul,
    star_trivial (exp a),Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.smul_mulVec,dotProduct_smul,
    Complex.real_smul,Complex.re_ofReal_mul,← Real.exp_add,Real.exp_add (a+a)]
  exact mul_le_mul_of_nonneg_left p (exp_pos _).le

variable {Q : Sq (Fin n → D)}

theorem gain_action (pB : B.PosDef) (h : Compression n H β Q)
    (M : Sq (Fin n → D)) :
    M * (gain n B H s * Q) = exp (H*n*s) • ((M * Q) * massPower (tensorPowerMat B n) s) := by
  have p := (tensorPowerMat_posDef pB n).posSemidef
  have c := JointGrid.mass_intertwine p p (h.inv B).eq s
  rw [gain,Matrix.smul_mul,Matrix.mul_smul,← c,Matrix.mul_assoc]

theorem gain_norm (hb : IsQuantumState B) (pB : B.PosDef) (h : Compression n H β Q)
    (hs : 0 < s) (hu : s < 1/4) {x : (Fin n → D) → ℂ} (hx : (star x ⬝ᵥ x).re = 1) :
    let y := (gain n B H s * Q) *ᵥ x
    (star y ⬝ᵥ y).re ≤ exp (2*s*β*n) := by
  have f : Q * Qᴴ ≤ 1 := by
    rw [h.herm.eq,h.idem]
    exact Projector.bound ⟨h.herm,h.idem⟩
  have v := h.bound B hb
  have b := compress_fraction (tensorPowerMat_posDef pB n) f
    (by rw [h.herm.eq]; exact v : Q * tensorPowerMat B n * Qᴴ ≤ exp ((-H+β)*n) • 1) hs hu
  have g := vector_bound hx b (H*n*s)
  have e := gain_action (s:=s) pB h 1
  rw [Matrix.one_mul,Matrix.one_mul] at e
  rw [← e,show H*n*s + H*n*s + 2*s*((-H+β)*n) = 2*s*β*n by ring] at g
  exact g

theorem gain_tail (hb : IsQuantumState B) (pB : B.PosDef) (h : Compression n H β Q)
    (hs : 0 < s) (hu : s < 1/4) (ht : 0 < t) (tl : t ≤ 1) (hd : 2*t ≤ δ)
    {x : (Fin n → D) → ℂ} (hx : (star x ⬝ᵥ x).re = 1) :
    LocalTail n B (δ*n) (exp (2*s*(log 2+(β-t^2)*n))) ((gain n B H s * Q) *ᵥ x) := by
  intro U i
  let p := ((U.val * B * U.valᴴ) i i).re
  let E := outside i p δ n
  have pr : Projector E := outside_proj _ _ _ _
  have le := outside_bound hb h ht tl hd U i
  have b := compress_fraction (tensorPowerMat_posDef pB n) (outer_contract h U pr) le hs hu
  have g := vector_bound hx b (H*n*s)
  rw [← gain_action pB h (E * wordRep n U),
    show H*n*s + H*n*s + 2*s*(log 2+(-H+β-t^2)*n) = 2*s*(log 2+(β-t^2)*n) by ring,
    ← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.star_mulVec,← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec _ Eᴴ E,pr.hermitian.eq,pr.square] at g
  unfold E outside at g
  rw [masked] at g
  exact g

end PinRev
#print axioms PinRev.mass_square
#print axioms PinRev.angle_identity
#print axioms PinRev.compress_fraction
#print axioms PinRev.vector_bound
#print axioms PinRev.gain_action
#print axioms PinRev.gain_norm
#print axioms PinRev.gain_tail