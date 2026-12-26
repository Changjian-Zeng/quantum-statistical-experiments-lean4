import QuantumCommon.ArcSlackShift

/-! Newton interpolation on the union of two spectra.
The same polynomial implements both functional calculi inside the relation. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder
set_option maxHeartbeats 1100000

variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J} {u : τ} {A : Sq I} {B : Sq J}

private def calcField (h : A.IsHermitian) (f : ℝ → ℂ) : Sq I :=
  let U := (h.eigenvectorUnitary : Sq I)
  U * diagonal (fun i => f (h.eigenvalues i)) * Uᴴ

private theorem calcField_step (h : A.IsHermitian) (g : ℝ → ℂ) (a : ℝ) (c : ℂ) :
    calcField h (fun x => c + ((x:ℂ)-a) * g x) =
      c • (1 : Sq I) + (A - (a:ℂ) • 1) * calcField h g := by
  let U := (h.eigenvectorUnitary : Sq I)
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  have hd : Uᴴ * A = realDiag h.eigenvalues * Uᴴ := by
    have he : A = U * realDiag h.eigenvalues * Uᴴ := spec_eq h
    conv_lhs => rw [he]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul]
  have hmul (f : ℝ → ℂ) : Uᴴ * calcField h f = diagonal (fun i => f (h.eigenvalues i)) * Uᴴ := by
    unfold calcField
    dsimp only
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul]
  apply (show IsUnit Uᴴ from Unitary.isUnit_coe.star).mul_right_inj.mp
  rw [hmul,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,← Matrix.mul_assoc,Matrix.mul_sub,hd,
    Matrix.mul_smul,Matrix.mul_one,Matrix.sub_mul,Matrix.mul_assoc,Matrix.smul_mul,hmul]
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,realDiag,diagonal_mul,smul_eq_mul]
  ring

private theorem calcField_interp (ha : A.IsHermitian) (hb : B.IsHermitian)
    (h : ArcRootLink X Y u A B) (s : Finset ℝ) (f : ℝ → ℂ) :
    ∃ g : ℝ → ℂ, (∀ x ∈ s, g x = f x) ∧ ArcRootLink X Y u (calcField ha g) (calcField hb g) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
    refine ⟨fun _ => 0,by simp,?_⟩
    simpa [calcField] using (ArcRootLink.zero (X := X) (Y := Y) (u := u))
  | @insert a s hnot ih =>
    obtain ⟨g,hg,hg'⟩ := ih (fun x => (f x - f a) / ((x:ℂ)-a))
    refine ⟨fun x => f a + ((x:ℂ)-a) * g x,?_,?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · simp
      have hn : (x:ℂ)-a ≠ 0 := sub_ne_zero.mpr (fun e => hnot (Complex.ofReal_injective e ▸ hx))
      dsimp only
      rw [hg x hx,mul_div_cancel₀ _ hn]
      ring
    · rw [calcField_step,calcField_step]
      exact (ArcRootLink.one.smul (f a)).add ((h.sub (.smul (a:ℂ) .one)).mul hg')

theorem ArcRootLink.mpow (ha : A.IsHermitian) (hb : B.IsHermitian)
    (h : ArcRootLink X Y u A B) (t : ℝ) : ArcRootLink X Y u (mpow A t) (mpow B t) := by
  classical
  let s := Finset.univ.image ha.eigenvalues ∪ Finset.univ.image hb.eigenvalues
  obtain ⟨g,hg,e⟩ := calcField_interp ha hb h s (fun x => ((x ^ t : ℝ) : ℂ))
  have ea (i : I) := hg (ha.eigenvalues i) (Finset.mem_union_left _ (Finset.mem_image_of_mem _
    (Finset.mem_univ i)))
  have eb (i : J) := hg (hb.eigenvalues i) (Finset.mem_union_right _ (Finset.mem_image_of_mem _
    (Finset.mem_univ i)))
  simpa only [calcField,ea,eb,mpow_eq ha,mpow_eq hb,realDiag] using e

end QuantumCommon
