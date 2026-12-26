import QuantumCommon.WeightProfile

/-! A minimal first weight isolates a nonzero tail vector, even when the
input is entangled across this cut and the maximal ratio has ties. -/
namespace QuantumCommon
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι τ : Type} [Fintype ι] [Fintype τ] {n : ℕ} {r : ℝ}
  {p : ι → ℝ} {d : τ → ℝ} {Q : Matrix ι ι ℂ} {B T : Matrix τ τ ℂ}

/-- Restrict a preimage to the source level a/r. Multiplication by Q
recovers the target level a and has no support above this level. -/
private theorem weight_first_hit (hp : ∀ i, 0 < p i) (hq : Q.IsHermitian)
    (hr : 0 < r) (hm : maximalRatio p Q r) {x : ι → ℂ}
    (hx : x ∈ LinearMap.range (weightMask p Q r).mulVecLin)
    (u : ι) (hu : x u ≠ 0) (hmin : ∀ i, x i ≠ 0 → p u ≤ p i) :
    ∃ j, p j = p u / r ∧ (Q *ᵥ x) j ≠ 0 := by
  obtain ⟨c,hc⟩ := hx
  let z := fun i => if p i = p u / r then c i else 0
  let w := fun i => if p i = p u then x i else 0
  have hw : w ≠ 0 := by
    intro h
    exact hu (by simpa [w] using congrFun h u)
  have he (i) (hi : p i = p u) : (Q *ᵥ z) i = x i := by
    rw [← hc, Matrix.mulVecLin_apply]
    apply Finset.sum_congr rfl
    intro j _
    have iff' : p i / p j = r ↔ p j = p u / r := by
      rw [hi, div_eq_iff (hp j).ne',eq_div_iff hr.ne',mul_comm r,eq_comm]
    simp only [z,weightMask,Matrix.of_apply,iff',ite_mul,mul_ite,zero_mul,mul_zero]
  have hz (i) (hi : p u < p i) : (Q *ᵥ z) i = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : p j = p u / r
    · have hqij : Q i j = 0 := by
        by_contra hn
        have hle := (div_le_iff₀ (hp j)).mp (hm.2 i j hn)
        rw [hj,mul_div_cancel₀ _ hr.ne'] at hle
        exact hi.not_ge hle
      exact mul_eq_zero_of_left hqij _
    · simp [z,hj]
  have hit : star (Q *ᵥ z) ⬝ᵥ x = star w ⬝ᵥ w := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : p i = p u
    · simp only [w,hi,ite_true,he i hi,Pi.star_apply]
    · by_cases hxi : x i = 0
      · simp [w,hi,hxi]
      · have hh := hz i (lt_of_le_of_ne (hmin i hxi) (Ne.symm hi))
        simp [w,hi,hh]
  by_contra! hn
  apply hw
  rw [← dotProduct_star_self_eq_zero,← hit, Matrix.star_mulVec,hq.eq,
    ← Matrix.dotProduct_mulVec]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : p i = p u / r
  · rw [hn i hi,mul_zero]
  · simp [z,hi]

private theorem weight_slices {A : Matrix ι ι ℂ} {v : ι × τ → ℂ}
    (hv : v ∈ LinearMap.range (A ⊗ₖ T).mulVecLin) :
    (∀ y, (fun i => v (i,y)) ∈ LinearMap.range A.mulVecLin) ∧
    (∀ i, (fun y => v (i,y)) ∈ LinearMap.range T.mulVecLin) := by
  obtain ⟨c,rfl⟩ := hv
  constructor
  · intro y
    refine ⟨fun i => ∑ j, T y j * c (i,j),?_⟩
    funext x
    simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
      kronecker_apply,Finset.mul_sum,mul_assoc]
  · intro x
    refine ⟨fun j => ∑ i, A x i * c (i,j),?_⟩
    funext y
    simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
      kronecker_apply,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]
    simp only [mul_left_comm]

private theorem weight_contract (Q : Matrix ι ι ℂ) (B : Matrix τ τ ℂ)
    (v : ι × τ → ℂ) (i : ι) (y : τ) :
    ((Q ⊗ₖ B) *ᵥ v) (i,y) = (B *ᵥ (fun j => (Q *ᵥ (fun x => v (x,j))) i)) y := by
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,kronecker_apply,
    Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

theorem weight_step_psd (hp : ∀ i, 0 < p i) (_hd : ∀ i, 0 < d i)
    (hq : Q.PosSemidef) (hb : B.PosSemidef) (hr : 1 < r) (hm : maximalRatio p Q r)
    (ih : weightProfile n r d B T) :
    weightProfile (n+1) r (fun x : ι × τ => p x.1 * d x.2)
      (Q ⊗ₖ B) (weightMask p Q r ⊗ₖ T) := by
  classical
  intro v hv hn s hs k hk
  have hr' : 0 < r := zero_lt_one.trans hr
  obtain ⟨⟨a,b⟩,hab⟩ := Function.ne_iff.mp hn
  have next_level (k : ℕ) (hk : k ≤ n) :
      ∃ z : ι × τ, p z.1 * d z.2 = s / r ^ (k+1) ∧ ((Q ⊗ₖ B) *ᵥ v) z ≠ 0 := by
    let f := Finset.univ.filter (fun z : ι × τ => v z ≠ 0)
    have hf : f.Nonempty := ⟨(a,b),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hab⟩⟩
    obtain ⟨⟨u,y⟩,huy,hmin⟩ := Finset.exists_min_image f (fun z => p z.1) hf
    have hle (i j) (h : v (i,j) ≠ 0) : p u ≤ p i :=
      hmin (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    obtain ⟨hcol,hrow⟩ := weight_slices hv
    obtain ⟨i,hi,hv'⟩ := weight_first_hit hp hq.isHermitian hr' hm (hcol y) u
      (Finset.mem_filter.mp huy).2 (fun i h => hle i y h)
    let w := fun j => (Q *ᵥ (fun x => v (x,j))) i
    have hw : w ≠ 0 := fun h => hv' (congrFun h y)
    have ht : w ∈ LinearMap.range T.mulVecLin := by
      have he : w = ∑ x, Q i x • (fun j => v (x,j)) := by
        funext j
        simp only [w,Matrix.mulVec,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      rw [he]
      exact Submodule.sum_mem _ fun x _ =>
        (LinearMap.range T.mulVecLin).smul_mem (Q i x) (hrow x)
    have hw' (j) (hj : w j ≠ 0) : d j = s / p u := by
      by_contra he
      apply hj
      apply Finset.sum_eq_zero
      intro x _
      by_cases hx : v (x,j) = 0
      · exact mul_eq_zero_of_right _ hx
      have hne : p x ≠ p u := by
        intro h
        apply he
        rw [eq_div_iff (hp u).ne',mul_comm,← h]
        exact hs (x,j) hx
      have hl := lt_of_le_of_ne (hle x j hx) (Ne.symm hne)
      have hz : Q i x = 0 := by
        by_contra h
        have hxi : Q x i ≠ 0 := by
          rw [← hq.isHermitian.eq,conjTranspose_apply]
          exact star_ne_zero.mpr h
        have ha := (div_le_iff₀ (hp i)).mp (hm.2 x i hxi)
        rw [hi,mul_div_cancel₀ _ hr'.ne'] at ha
        exact hl.not_ge ha
      exact mul_eq_zero_of_left hz _
    obtain ⟨j,hj,hbj⟩ := ih w ht hw (s / p u) hw' k hk
    refine ⟨(i,j),?_,?_⟩
    · change p i * d j = s / r ^ (k+1)
      rw [hi,hj,pow_succ]
      have hu := (hp u).ne'
      have h0 := hr'.ne'
      field_simp
    · rw [weight_contract]
      exact hbj

  cases k with
  | succ k => exact next_level k (Nat.le_of_succ_le_succ hk)
  | zero =>
    obtain ⟨z,_,hz⟩ := next_level 0 (Nat.zero_le _)
    by_contra! hzero
    apply hz
    have hqv : star v ⬝ᵥ ((Q ⊗ₖ B) *ᵥ v) = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      by_cases he : v t = 0
      · simp [he]
      · rw [hzero t (by simpa only [pow_zero,div_one] using hs t he),mul_zero]
    rw [(hq.kronecker hb).dotProduct_mulVec_zero_iff.mp hqv, Pi.zero_apply]

theorem weight_step (hp : ∀ i, 0 < p i) (hd : ∀ i, 0 < d i)
    (hq : Q.PosDef) (hb : B.PosDef) (hr : 1 < r) (hm : maximalRatio p Q r)
    (ih : weightProfile n r d B T) :
    weightProfile (n+1) r (fun x : ι × τ => p x.1 * d x.2)
      (Q ⊗ₖ B) (weightMask p Q r ⊗ₖ T) :=
  weight_step_psd hp hd hq.posSemidef hb.posSemidef hr hm ih

end QuantumCommon
