import GramExact
import RayProduct

noncomputable section
namespace RayForms
open JointGrid CongruentForms Matrix QCert
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1400000

variable {L : Type} [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X : Packet L} [Nonempty X.D]

theorem envelope_image (h : Ordinary c g) {T : Sq X.D} (ht : T.PosDef) :
    ∃ (Z : Packet L) (_ : Nonempty Z.D) (V : Matrix Z.D X.D ℂ) (W : Matrix X.D Z.D ℂ),
      V * W = 1 ∧ W * V = 1 ∧ Vᴴ * V = T ∧ (∀ i, V * X.val i * Vᴴ = Z.val i) ∧
      envelope c g X T = symRadius c g Z := by
  let V := CFC.sqrt T
  let F (i : L) := V * X.val i * Vᴴ
  have p (i : L) : (F i).PosDef := by
    have k := (form_sqrt_pos ht).isUnit
    have s : IsUnit Vᴴ := by rw [form_root_self]; exact k
    exact ((X.hp i).posSemidef.mul_mul_conjTranspose_same V).posDef_iff_isUnit.mpr
      ((k.mul (X.hp i).isUnit).mul s)
  let Z := packetOf F p
  have nz : Nonempty Z.D := ‹Nonempty X.D›
  let W : Sq X.D := V⁻¹
  have r : V * W = 1 := form_root_mul_inv ht
  have l := mul_eq_one_comm.mp r
  have eq : Vᴴ * V = T := form_root_gram ht
  refine ⟨Z,nz,V,W,r,l,eq,fun _ => rfl,?_⟩
  exact (congrArg (envelope c g X) eq.symm).trans
    (envelope_exact (Z := Z) h V W r l (fun _ => rfl))

theorem envelope_pos (h : Ordinary c g) {T : Sq X.D} (ht : T.PosDef) :
    0 < envelope c g X T := by
  obtain ⟨Z,_,_,_,_,_,_,_,eq⟩ := envelope_image (X := X) h ht
  rw [eq]
  exact radius_pos h Z

theorem envelope_tensor_one (Y : Packet L) [Nonempty Y.D] (h : Ordinary c g)
    {T : Sq X.D} (ht : T.PosDef) :
    envelope c g (X.prod Y) (T ⊗ₖ (1 : Sq Y.D)) = envelope c g X T * symRadius c g Y := by
  obtain ⟨Z,nz,V,W,r,l,gram,e,eq⟩ := envelope_image (X := X) h ht
  let J := (1 : Sq Y.D)
  have np : Nonempty (Z.prod Y).D := inferInstanceAs (Nonempty (Z.D × Y.D))
  have right : (V ⊗ₖ J) * (W ⊗ₖ J) = 1 := by
    rw [← mul_kronecker_mul,r,Matrix.one_mul,one_kronecker_one]
  have left : (W ⊗ₖ J) * (V ⊗ₖ J) = 1 := by
    rw [← mul_kronecker_mul,l,Matrix.one_mul,one_kronecker_one]
  have cmp (i : L) : (V ⊗ₖ J) * (X.val i ⊗ₖ Y.val i) * (V ⊗ₖ J)ᴴ = Z.val i ⊗ₖ Y.val i := by
    rw [conjTranspose_kronecker,← mul_kronecker_mul,← mul_kronecker_mul,e]
    simp only [J,conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
  have a := envelope_exact (X := X.prod Y) (Z := Z.prod Y) h (V ⊗ₖ J) (W ⊗ₖ J) right left cmp
  rw [eq,← prod_radius h]
  have k : (V ⊗ₖ J)ᴴ * (V ⊗ₖ J) = T ⊗ₖ J := by
    rw [conjTranspose_kronecker,← mul_kronecker_mul,gram]
    simp only [J,conjTranspose_one,Matrix.one_mul]
  exact (congrArg (envelope c g (X.prod Y)) k.symm).trans a

end RayForms
#print axioms RayForms.envelope_image
#print axioms RayForms.envelope_pos
#print axioms RayForms.envelope_tensor_one
