import QuantumCommon.AltQuad
import QuantumCommon.AltDomain

/-! Rational complex vectors for strict inequalities over a compact set. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert Set
set_option maxHeartbeats 1500000

theorem altDense_strict {A B D : Type} [TopologicalSpace A] [TopologicalSpace B]
    {r : D → A} (hr : DenseRange r) {K : Set B} (hK : IsCompact K)
    (F : A × B → ℝ) (hF : Continuous F) (x : A) (h : ∀ y ∈ K, F (x,y) < 0) :
    ∃ z : D, ∀ y ∈ K, F (r z,y) < 0 := by
  have hs : ({x} : Set A) ×ˢ K ⊆ {p | F p < 0} := by
    rintro ⟨w,y⟩ ⟨hw,hy⟩
    change w = x at hw
    subst w
    exact h y hy
  obtain ⟨U,V,hU,_,hx,hV,hUV⟩ := generalized_tube_lemma isCompact_singleton hK
    (isOpen_lt hF continuous_const) hs
  obtain ⟨z,hz⟩ := hr.exists_mem_open hU ⟨x,hx (mem_singleton x)⟩
  exact ⟨z, fun y hy => hUV (show (r z,y) ∈ U ×ˢ V from ⟨hz,hV hy⟩)⟩

def altRatVec {I : Type} (z : I → ℚ × ℚ) (i : I) : ℂ :=
  ⟨(z i).1,(z i).2⟩

theorem altRatVec_dense (I : Type) : DenseRange (@altRatVec I) := by
  have hr : DenseRange (fun r : ℚ => (r : ℝ)) := Rat.denseRange_cast
  have hc : DenseRange (fun p : ℚ × ℚ => (⟨p.1,p.2⟩ : ℂ)) :=
    Complex.equivRealProdCLM.symm.surjective.denseRange.comp (hr.prodMap hr)
      Complex.equivRealProdCLM.symm.continuous
  exact DenseRange.piMap (fun _ : I => hc)

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}
  (u : WinFace X) (v : WinFace Y) (c : ℝ)

theorem altQuad_smul (q : ℚ) (x : u.W → ℂ) (C : Sq (u.W × v.W)) (t : ℝ) :
    altQuad u v c q (t • x) C = t^2 * altQuad u v c q x C := by
  unfold altQuad
  rw [star_smul, star_trivial, mulVec_smul, smul_dotProduct, dotProduct_smul,
    Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul, pow_two, mul_assoc]

theorem altQuad_sqrt (q : ℚ) (x : u.W → ℂ) (C : Sq (u.W × v.W)) (w : ℝ) (hw : 0 ≤ w) :
    altQuad u v c q (Real.sqrt w • x) C = w * altQuad u v c q x C := by
  rw [altQuad_smul, Real.sq_sqrt hw]

theorem altQuad_joint (q : ℚ) :
    Continuous (fun p : (u.W → ℂ) × Sq (u.W × v.W) => altQuad u v c q p.1 p.2) :=
  Complex.continuous_re.comp (continuous_fst.star.dotProduct
    (((altMatrix_continuous u v c q).comp continuous_snd).matrix_mulVec continuous_fst))

variable {J : Type} [Fintype J] (q : J → ℚ) (x : J → u.W → ℂ)

/-- Keep the same index type and the same grid values for every matrix. -/
theorem altQuad_rat_compact {K : Set (Sq (u.W × v.W))} (hK : IsCompact K)
    (h : ∀ C ∈ K, (∑ j, altQuad u v c (q j) (x j) C) < 0) :
    ∃ z : J → u.W → ℚ × ℚ, ∀ C ∈ K,
      (∑ j, altQuad u v c (q j) (altRatVec (z j)) C) < 0 := by
  let P (j : J) (p : (J → u.W → ℂ) × Sq (u.W × v.W)) := (p.1 j,p.2)
  let L (j : J) (p : (u.W → ℂ) × Sq (u.W × v.W)) := altQuad u v c (q j) p.1 p.2
  have hp (j : J) : Continuous (P j) := by unfold P; fun_prop
  have hl (j : J) : Continuous (L j) := altQuad_joint u v c (q j)
  let F (p : (J → u.W → ℂ) × Sq (u.W × v.W)) := ∑ j, (L j ∘ P j) p
  have hF : Continuous F := continuous_finsetSum _ fun j _ => (hl j).comp (hp j)
  have hr : DenseRange (fun z : J → u.W → ℚ × ℚ => fun j => altRatVec (z j)) :=
    DenseRange.piMap (fun _ : J => altRatVec_dense u.W)
  exact altDense_strict hr hK F hF x h

theorem altQuad_rat
    (h : ∀ C ∈ altDomain u v, (∑ j, altQuad u v c (q j) (x j) C) < 0) :
    ∃ z : J → u.W → ℚ × ℚ, ∀ C ∈ altDomain u v,
      (∑ j, altQuad u v c (q j) (altRatVec (z j)) C) < 0 :=
  altQuad_rat_compact u v c q x (altDomain_compact u v) h

end QuantumCommon
