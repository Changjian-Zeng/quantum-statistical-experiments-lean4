import QuantumCommon.WeightProfile

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open scoped Kronecker
variable {ι τ : Type} [Fintype ι] [Fintype τ]

theorem weight_profile_transport (e : ι ≃ τ) {n : ℕ} {r : ℝ}
    (p : τ → ℝ) (Q T : Matrix τ τ ℂ)
    (h : weightProfile n r (p ∘ e) (Q.submatrix e e) (T.submatrix e e)) :
    weightProfile n r p Q T := by
  intro v hv hn s hs k hk
  have hv' : v ∘ e ∈ LinearMap.range (T.submatrix e e).mulVecLin := by
    obtain ⟨u,rfl⟩ := hv
    refine ⟨u ∘ e,?_⟩
    funext i
    exact e.sum_comp (fun j => T (e i) j * u j)
  have hne : v ∘ e ≠ 0 := fun he => hn (funext fun i => by
    obtain ⟨j,rfl⟩ := e.surjective i
    exact congrFun he j)
  obtain ⟨i,hi,ho⟩ := h _ hv' hne s (fun j => hs (e j)) k hk
  refine ⟨e i,hi,fun hz => ho ?_⟩
  exact (e.sum_comp (fun j => Q (e i) j * v j)).trans hz

omit [Fintype ι] [Fintype τ] in
theorem weight_max_transport (e : ι ≃ τ) {r : ℝ}
    (p : τ → ℝ) (Q : Matrix τ τ ℂ)
    (h : maximalRatio (p ∘ e) (Q.submatrix e e) r) : maximalRatio p Q r := by
  obtain ⟨⟨i,j,hn,he⟩,hu⟩ := h
  refine ⟨⟨e i,e j,hn,he⟩,?_⟩
  intro x y
  obtain ⟨a,rfl⟩ := e.surjective x
  obtain ⟨b,rfl⟩ := e.surjective y
  exact hu a b

omit [Fintype ι] [Fintype τ] in
theorem weight_max_product {p : ι → ℝ} {d : τ → ℝ}
    {Q : Matrix ι ι ℂ} {B : Matrix τ τ ℂ} {r R : ℝ}
    (hp : ∀ i, 0 < p i) (hd : ∀ i, 0 < d i)
    (hm : maximalRatio p Q r) (hb : maximalRatio d B R) :
    maximalRatio (fun x : ι × τ => p x.1 * d x.2) (Q ⊗ₖ B) (r * R) ∧
    weightMask (fun x : ι × τ => p x.1 * d x.2) (Q ⊗ₖ B) (r * R) =
      weightMask p Q r ⊗ₖ weightMask d B R := by
  obtain ⟨⟨a,b,hab,he⟩,hu⟩ := hm
  obtain ⟨⟨c,f,hcf,hf⟩,hv⟩ := hb
  constructor
  · refine ⟨⟨(a,c),(b,f),mul_ne_zero hab hcf,?_⟩,?_⟩
    · exact (mul_div_mul_comm (p a) (d c) (p b) (d f)).trans (congrArg₂ (· * ·) he hf)
    · rintro ⟨i,x⟩ ⟨j,y⟩ h
      change Q i j * B x y ≠ 0 at h
      obtain ⟨hu',hv'⟩ := mul_ne_zero_iff.mp h
      rw [mul_div_mul_comm]
      exact mul_le_mul (hu i j hu') (hv x y hv') (div_pos (hd _) (hd _)).le
        ((div_pos (hp _) (hp _)).le.trans (hu i j hu'))
  · ext ⟨i,x⟩ ⟨j,y⟩
    simp only [weightMask, of_apply,kroneckerMap_apply,mul_div_mul_comm]
    by_cases hq : Q i j = 0
    · simp [hq]
    by_cases hc : B x y = 0
    · simp [hc]
    have hiff : p i / p j * (d x / d y) = r * R ↔ p i / p j = r ∧ d x / d y = R := by
      constructor
      · intro h
        have hp' := div_pos (hp i) (hp j)
        have hd' := div_pos (hd x) (hd y)
        have hpi := hu i j hq
        have hdi := hv x y hc
        exact ⟨hpi.eq_or_lt.resolve_right fun hl =>
          ((mul_lt_mul_of_pos_right hl hd').trans_le
            (mul_le_mul_of_nonneg_left hdi (hp'.le.trans hpi))).ne h,
          hdi.eq_or_lt.resolve_right fun hl =>
            ((mul_le_mul_of_nonneg_right hpi hd'.le).trans_lt
              (mul_lt_mul_of_pos_left hl (hp'.trans_le hpi))).ne h⟩
      · rintro ⟨u,v⟩; rw [u,v]
    rw [if_congr hiff rfl rfl]
    split_ifs <;> simp_all

end QuantumCommon
