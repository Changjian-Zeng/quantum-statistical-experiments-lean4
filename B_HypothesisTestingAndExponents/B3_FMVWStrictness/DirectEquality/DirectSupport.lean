import DirectSupportDefs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Matrix.Basis

noncomputable section
namespace QuantumSpectral
open Matrix Set Filter
open scoped Matrix.Norms.Frobenius Topology

variable {m : ℕ} {a : ℝ}

private theorem form_is_poly (L : Space m →ₗ[ℂ] ℂ) :
    Poly (fun Z => L Z) := by
  have e : (fun Z => L Z) = fun Z => ∑ i, ∑ j, Z i j * L (Matrix.single i j 1) := by
    funext Z
    conv_lhs => rw [matrix_eq_sum_single Z]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [e]
  apply poly_sum
  intro i
  apply poly_sum
  intro j
  exact (Poly.entry i j).mul (.const _)

private def ShiftOn (A : Set (Space m)) (a : ℝ) : Prop :=
  ∀ X : Space m, ∀ᶠ Y in 𝓝 X, ∃ u : Space m → ℂ, Poly u ∧ u Y ≠ 0 ∧
    ∀ Z, u Z ≠ 0 → ∀ t ∈ Icc (0:ℝ) 1,
      Z ∈ A → (a:ℂ) • Z + (t:ℂ) • ((a:ℂ) • (X-Y)) ∈ A

set_option maxHeartbeats 800000 in
private theorem lift_ball (L : Space m →ₗ[ℂ] Space m) (ha : 0 < a) (ha' : a < 1) :
    ShiftOn {Z | ∃ U, sq U ≤ 1 ∧ Z = L U} a := by
  intro X
  let V := LinearMap.range L
  by_cases hx : X ∈ V
  · obtain ⟨u,hu⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
    obtain ⟨T,hT⟩ := u.exists_extend
    have lift (D : Space m) (hd : D ∈ V) : L (T D) = D := by
      have v : T D = u ⟨D,hd⟩ := DFunLike.congr_fun hT (⟨D,hd⟩ : V)
      rw [v]
      exact congrArg Subtype.val (DFunLike.congr_fun hu (⟨D,hd⟩ : V))
    have cont : Continuous (fun Y => ‖T ((a:ℂ) • (X-Y))‖) :=
      (T.continuous_of_finiteDimensional.comp ((continuous_const (y := (a:ℂ))).smul
        ((continuous_const (y := X)).sub continuous_id))).norm
    have small : ‖T ((a:ℂ) • (X-X))‖ < 1-a := by simpa using sub_pos.mpr ha'
    filter_upwards [cont.continuousAt.tendsto.eventually_lt_const small] with Y hy
    by_cases hyV : Y ∈ V
    · refine ⟨fun _ => 1,.const 1,one_ne_zero,?_⟩
      rintro _ _ t ht ⟨U,hU,rfl⟩
      let D := (a:ℂ) • (X-Y)
      have mem : D ∈ V := V.smul_mem _ (V.sub_mem hx hyV)
      refine ⟨(a:ℂ) • U + (t:ℂ) • T D,?_,?_⟩
      · rw [frobenius_square, sq_le_one_iff₀ (norm_nonneg _)] at hU ⊢
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg ha.le,
          Real.norm_of_nonneg ht.1]
        have hD : ‖T D‖ < 1-a := hy
        linarith only [hD,mul_le_of_le_one_left (norm_nonneg (T D)) ht.2,
          mul_le_of_le_one_right ha.le hU]
      · rw [map_add,map_smul,map_smul,lift D mem]
    · obtain ⟨v,hv,hk⟩ := Submodule.exists_le_ker_of_notMem hyV
      refine ⟨v,form_is_poly v,hv,?_⟩
      rintro _ hv' _ _ ⟨U,_,rfl⟩
      exact False.elim (hv' (hk (show L U ∈ V from ⟨U,rfl⟩)))
  · obtain ⟨v,hv,hk⟩ := Submodule.exists_le_ker_of_notMem hx
    filter_upwards [(form_is_poly v).cont.continuousAt.eventually_ne hv] with Y hy
    refine ⟨v,form_is_poly v,hy,?_⟩
    rintro _ hv' _ _ ⟨U,_,rfl⟩
    exact False.elim (hv' (hk (show L U ∈ V from ⟨U,rfl⟩)))

private theorem shift_union {A B : Set (Space m)} (l : ShiftOn A a) (r : ShiftOn B a) :
    ShiftOn (A ∪ B) a := by
  intro X
  filter_upwards [l X,r X] with Y h k
  obtain ⟨u,hu,nu,lu⟩ := h
  obtain ⟨v,hv,nv,lv⟩ := k
  refine ⟨_,hu.mul hv,mul_ne_zero nu nv,fun Z hz t ht => ?_⟩
  obtain ⟨zu,zv⟩ := mul_ne_zero_iff.mp hz
  exact Or.imp (lu Z zu t ht) (lv Z zv t ht)

private theorem shift_finite {S : Set (Space m)} (fs : S.Finite)
    (F : Space m → Set (Space m)) (h : ∀ P, ShiftOn (F P) a) :
    ShiftOn (⋃ P ∈ S, F P) a := by
  induction S, fs using Set.Finite.induction_on with
  | empty =>
    simp only [biUnion_empty]
    exact fun _ => Eventually.of_forall fun _ =>
      ⟨_,Poly.const 1,one_ne_zero,fun _ _ _ _ he => he.elim⟩
  | @insert P S _ _ ih =>
    rw [biUnion_insert]
    exact shift_union (h P) ih

/-- A finite union of possibly degenerate matrix ellipsoids admits
a polynomial multiplier for each sufficiently short displacement. -/
theorem finite_local_shift {S R : Set (Space m)} (fs : S.Finite) (fr : R.Finite)
    (ha : 0 < a) (ha' : a < 1) : LocalShift (leftDomain S) (rightDomain R) a := by
  have l := shift_finite fs ballLeft fun P =>
    lift_ball (LinearMap.mulLeft ℂ P) ha ha'
  have r := shift_finite fr ballRight fun P =>
    lift_ball (LinearMap.mulRight ℂ P) ha ha'
  intro X
  filter_upwards [l X,r X] with Y h k
  obtain ⟨u,hu,nu,lu⟩ := h
  obtain ⟨v,hv,nv,lv⟩ := k
  refine ⟨_,hu.mul hv,mul_ne_zero nu nv,fun Z hz t ht => ?_⟩
  obtain ⟨zu,zv⟩ := mul_ne_zero_iff.mp hz
  exact ⟨lu Z zu t ht,lv Z zv t ht⟩

end QuantumSpectral

#print axioms QuantumSpectral.finite_local_shift

