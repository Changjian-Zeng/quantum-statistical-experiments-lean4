import SimplePacket

noncomputable section
namespace TraceStates
open JointGrid SingleSign CongruentForms QCert Matrix
open scoped ComplexOrder MatrixOrder

variable {L : Type} {X Y : Packet L} {T : Matrix X.D Y.D ℂ}

theorem link_adjoint (t : Links X Y T) : Links Y X Tᴴ := by
  intro i
  have e := congrArg Matrix.conjTranspose (t i)
  rw [conjTranspose_mul,conjTranspose_mul,(X.hp i).isHermitian.eq,(Y.hp i).isHermitian.eq] at e
  exact e.symm

theorem link_right (hy : Simple Y) (t : Links X Y T) :
    ∃ a : ℂ, Tᴴ*T = a • (1:Sq Y.D) := by
  apply hy _ (Matrix.posSemidef_conjTranspose_mul_self T).isHermitian
  intro i
  rw [Matrix.mul_assoc,t i,← Matrix.mul_assoc,link_adjoint t i,Matrix.mul_assoc]

theorem link_gram (hx : Simple X) (hy : Simple Y) (t : Links X Y T) (ne : T ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ Tᴴ*T = (c:ℂ) • (1:Sq Y.D) ∧ T*Tᴴ = (c:ℂ) • (1:Sq X.D) := by
  obtain ⟨a,ha⟩ := link_right hy t
  obtain ⟨b,hb⟩ := link_right hx (link_adjoint t)
  rw [conjTranspose_conjTranspose] at hb
  have h := Matrix.mul_assoc T Tᴴ T
  rw [hb,ha,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one] at h
  have he : b = a := smul_left_injective ℂ ne h
  subst b
  have nz : a ≠ 0 := by
    intro e
    rw [e,zero_smul] at ha
    exact ne (Matrix.conjTranspose_mul_self_eq_zero.mp ha)
  obtain ⟨j⟩ : Nonempty Y.D := by
    by_contra hn
    apply ne
    ext _ j : 1
    exact (hn ⟨j⟩).elim
  have pa : 0 ≤ (Tᴴ*T) j j := (Matrix.posSemidef_conjTranspose_mul_self T).diag_nonneg
  rw [ha,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one] at pa
  obtain ⟨hr,hi⟩ := Complex.pos_iff.mp (lt_of_le_of_ne pa nz.symm)
  have ea : (a.re:ℂ) = a := Complex.ext rfl hi
  exact ⟨a.re,hr,by rw [ea,ha],by rw [ea,hb]⟩

theorem simple_link (hx : Simple X) (hy : Simple Y) (t : Links X Y T) (ne : T ≠ 0) :
    ∃ a : ℂ, a ≠ 0 ∧ (a • T)ᴴ * (a • T) = 1 ∧ (a • T) * (a • T)ᴴ = 1 := by
  obtain ⟨c,hc,hy',hx'⟩ := link_gram hx hy t ne
  let a : ℂ := ↑(Real.sqrt c)⁻¹
  have ha : star a = a := Complex.conj_ofReal _
  have eq : a * a * c = 1 := by
    rw [show a = ((Real.sqrt c)⁻¹:ℝ) from rfl,← Complex.ofReal_mul,← Complex.ofReal_mul,
      ← mul_inv,Real.mul_self_sqrt hc.le,inv_mul_cancel₀ hc.ne',Complex.ofReal_one]
  refine ⟨a,Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr hc).ne'),?_,?_⟩
  · rw [conjTranspose_smul,ha,Matrix.smul_mul,Matrix.mul_smul,hy',smul_smul,smul_smul,
      eq,one_smul]
  · rw [conjTranspose_smul,ha,Matrix.smul_mul,Matrix.mul_smul,hx',smul_smul,smul_smul,
      eq,one_smul]

end TraceStates

#print axioms TraceStates.link_adjoint
#print axioms TraceStates.link_right
#print axioms TraceStates.link_gram
#print axioms TraceStates.simple_link
