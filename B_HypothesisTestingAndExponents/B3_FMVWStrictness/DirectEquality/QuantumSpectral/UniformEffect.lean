import QuantumSpectral.WordDegree
import QuantumSpectral.ReadoutMix
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! A single effect compares simultaneously with every admissible readout. -/
namespace QuantumSpectral

open Matrix Set ZeroInterDuality
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius

variable {m : ℕ}

/-- Apply the maximum determinant argument on the image span. -/
private theorem image_frame {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    {K : Set (Space m)} (hc : IsCompact K) (L : Space m →ₗ[ℂ] E) :
    ∃ k ≤ Module.finrank ℂ E, ∃ p : Fin k → ↥K, ∀ A ∈ K,
      ∃ c : Fin k → ℂ, (∀ i, ‖c i‖ ≤ 1) ∧ L A = ∑ i, c i • L (p i).val := by
  let _ : CompactSpace ↥K := isCompact_iff_compactSpace.mp hc
  let e := (Module.finBasis ℂ E).equivFun
  let v := e.toLinearMap.comp L
  let W := Submodule.span ℂ (range (fun A : ↥K => v A.val))
  let z (A : ↥K) : W := ⟨v A.val, Submodule.subset_span ⟨A,rfl⟩⟩
  have hz : Continuous z :=
    (v.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _
  have full : Submodule.span ℂ (range z) = ⊤ := by
    have image : (Submodule.span ℂ (range z)).map W.subtype = W := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [eq_top_iff]
    intro X _
    have hx : X.val ∈ (Submodule.span ℂ (range z)).map W.subtype := by
      rw [image]
      exact X.property
    obtain ⟨Y,hY,h⟩ := hx
    exact (show Y = X from Subtype.ext h) ▸ hY
  obtain ⟨p,hp⟩ := compact_frame z hz full
  refine ⟨_,(Submodule.finrank_le W).trans_eq e.finrank_eq.symm,p,fun A hA => ?_⟩
  obtain ⟨c,hc',eq⟩ := hp ⟨A,hA⟩
  refine ⟨c,hc',?_⟩
  have he := congrArg W.subtype eq
  simp only [map_sum, map_smul] at he
  apply e.injective
  simp only [map_sum, map_smul]
  exact he

private theorem effect_frame {V : Submodule ℂ (Space m)} {K : Set (Space m)}
    (hc : IsCompact K) (he : ∀ A ∈ K, Eff A) :
    ∃ k ≤ Module.finrank ℂ V, ∃ p : Fin k → ↥K, ∀ X ∈ V, X.PosSemidef →
      ∀ A ∈ K, expectation X A ≤ ∑ i, expectation X (p i).val := by
  let L : Space m →ₗ[ℂ] (V →ₗ[ℂ] ℂ) :=
    { toFun := fun A =>
        { toFun := fun X => (X.val * A).trace
          map_add' := by intros; simp only [Submodule.coe_add, Matrix.add_mul, trace_add]
          map_smul' := by intros; simp only [Submodule.coe_smul_of_tower, Matrix.smul_mul,
            trace_smul, RingHom.id_apply] }
      map_add' := by
        intro A B
        apply LinearMap.ext
        intro X
        exact congrArg trace (Matrix.mul_add X.val A B) |>.trans (trace_add _ _)
      map_smul' := by
        intro a A
        apply LinearMap.ext
        intro X
        exact congrArg trace (Matrix.mul_smul X.val a A) |>.trans (trace_smul _ _) }
  obtain ⟨k,hk,p,hp⟩ := image_frame hc L
  rw [Module.finrank_linearMap_self] at hk
  refine ⟨k,hk,p,fun X hV hx A hA => ?_⟩
  obtain ⟨c,hc',eq⟩ := hp A hA
  have ev := LinearMap.congr_fun eq ⟨X,hV⟩
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at ev
  change (X*A).trace = ∑ i, c i * (X * (p i).val).trace at ev
  change (X*A).trace.re ≤ _
  rw [ev, Complex.re_sum]
  apply Finset.sum_le_sum
  intro i _
  have hi := (he _ (p i).property).1
  rw [trace_expectation hx hi, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  exact mul_le_of_le_one_left (trace_pair hx hi) ((Complex.re_le_norm _).trans (hc' i))

private theorem uniform_effect_of_degree {T : Set (Space m)} (hT : ∀ Y ∈ T, Y.PosSemidef)
    (n : ℕ) (r : ℝ) {D : ℕ}
    (hD : Module.finrank ℂ (wordSpan (univ : Set (Space m)) n) ≤ D) :
    ∃ f, Readout m n f ∧ (∀ Y ∈ T, f Y ≤ Real.exp (-(n : ℝ)*r)) ∧
      ∀ X : Space m, X.PosSemidef → ∀ g, Readout m n g →
        (∀ Y ∈ T, g Y ≤ Real.exp (-(n : ℝ)*r)) → g X ≤ (D : ℝ) * f X := by
  let b := Real.exp (-(n : ℝ)*r)
  let K : Set (Space (m^n)) :=
    {A | Eff A} ∩ ⋂ Y ∈ T, {A | expectation (matTensorPow Y n) A ≤ b}
  have hc : IsCompact K := by
    apply (effect_compact _).inter_right
    apply isClosed_iInter
    intro Y
    apply isClosed_iInter
    intro _
    apply isClosed_le _ continuous_const
    unfold expectation
    fun_prop
  obtain ⟨k,hk,p,hp⟩ := effect_frame (V := wordSpan (univ : Set (Space m)) n)
    hc (fun _ h => h.1)
  let F (i : Fin k) (X : Space m) := expectation (matTensorPow X n) (p i).val
  have comp (X : Space m) (hx : X.PosSemidef) (g) (hg : Readout m n g)
      (ht : ∀ Y ∈ T, g Y ≤ b) : g X ≤ ∑ i, F i X := by
    obtain ⟨A,ha,eq⟩ := hg
    rw [eq X hx]
    have hV : matTensorPow X n ∈ wordSpan (univ : Set (Space m)) n :=
      Submodule.subset_span ⟨⟨X,mem_univ X⟩,rfl⟩
    refine hp _ hV (tensor_positive hx n) A ⟨ha,?_⟩
    simp only [mem_iInter, mem_ofPred_eq]
    exact fun Y hy => (eq Y (hT Y hy)).symm.trans_le (ht Y hy)
  rcases Nat.eq_zero_or_pos k with h | h
  · subst k
    refine ⟨fun _ => 0, ⟨0,⟨PosSemidef.zero,by rw [sub_zero]; exact PosSemidef.one⟩,
      fun _ _ => by simp [expectation]⟩,fun _ _ => (Real.exp_pos _).le,?_⟩
    intro X hx g hg ht
    simpa using comp X hx g hg ht
  have _ : Nonempty (Fin k) := ⟨⟨0,h⟩⟩
  have kp : 0 < (k : ℝ) := Nat.cast_pos.mpr h
  have read (i : Fin k) : Readout m n (F i) := ⟨_,(p i).property.1,fun _ _ => rfl⟩
  have mix := readout_avg read
  rw [Fintype.card_fin] at mix
  refine ⟨_,mix,?_,?_⟩
  · intro Y hy
    apply (div_le_iff₀ kp).mpr
    have hi (i : Fin k) : F i Y ≤ b :=
      mem_iInter₂.mp (p i).property.2 Y hy
    calc
      _ ≤ ∑ _ : Fin k, b := Finset.sum_le_sum fun i _ => hi i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  · intro X hx g hg ht
    refine (comp X hx g hg ht).trans ?_
    have hd : (k : ℝ) ≤ D := Nat.cast_le.mpr (hk.trans hD)
    have hi := mul_le_mul_of_nonneg_right hd (mix.nonneg hx)
    rwa [mul_div_cancel₀ _ kp.ne'] at hi

/-- A single readout simultaneously approximates every feasible readout on
all positive inputs, even for empty or unbounded alternative families. -/
theorem uniform_effect {T : Set (Space m)} (hT : ∀ Y ∈ T, Y.PosSemidef)
    (n : ℕ) (r : ℝ) :
    ∃ f, Readout m n f ∧ (∀ Y ∈ T, f Y ≤ Real.exp (-(n : ℝ)*r)) ∧
      ∀ X : Space m, X.PosSemidef → ∀ g, Readout m n g →
        (∀ Y ∈ T, g Y ≤ Real.exp (-(n : ℝ)*r)) →
          g X ≤ (Nat.multichoose (m^2) n : ℝ) * f X :=
  uniform_effect_of_degree hT n r (word_degree univ n)

end QuantumSpectral
