import PairPeak

noncomputable section
namespace SpinPair
open Module Finset GroupSampling GramPreparation SpinGrouped PairedTransfer
open scoped InnerProductSpace ComplexOrder
set_option maxHeartbeats 1400000
variable {E F I J D K : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [Fintype I] [Fintype J] [Fintype D] [Fintype K]
  {A : D → I → E} {B : D → J → E} {X : I → J → ℂ} {r t a : ℝ}

def lift (U : K → E →L[ℂ] F) (A : D → I → E) (z : D × K) (i : I) :=
  U z.2 (A z.1 i)

theorem lift_side {U : K → E →L[ℂ] F} (c : ∀ x, ∑ k, ‖U k x‖^2 ≤ a * ‖x‖^2)
    (ha : 0 ≤ a) (b : SideBound A r) (ht : a*r ≤ t) :
    SideBound (lift U A) t := by
  intro x
  rw [Fintype.sum_prod_type]
  apply le_trans _ (mul_le_mul_of_nonneg_right ht (sum_nonneg (fun _ _ => sq_nonneg _)))
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (b x) ha)
  rw [mul_sum]
  refine sum_le_sum fun d _ => ?_
  simpa only [lift,map_sum,map_smul] using c (∑ i, x i • A d i)

theorem lift_cross {U V : K → E →L[ℂ] F} (c : ∀ x y, ∑ k, ⟪U k x,V k y⟫_ℂ = ⟪x,y⟫_ℂ)
    (b : ∀ i j, ∑ d, ⟪A d i,B d j⟫_ℂ = X i j) (i : I) (j : J) :
    ∑ z, ⟪lift U A z i,lift V B z j⟫_ℂ = X i j := by
  rw [Fintype.sum_prod_type,← b]
  exact sum_congr rfl fun d _ => c (A d i) (B d j)

omit [Fintype I] [Fintype J] [Fintype D] [Fintype K] in
theorem lift_width [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    (U : K → E →L[ℂ] F) (A : D → I → E) (B : D → J → E) (z : D × K) :
    imageWidth (lift U A z) (lift U B z) ≤ imageWidth (A z.1) (B z.1) := by
  let S := Submodule.span ℂ (Set.range (A z.1) ∪ Set.range (B z.1))
  apply le_trans _ (Submodule.finrank_map_le (U z.2).toLinearMap S)
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro x (⟨i,rfl⟩|⟨j,rfl⟩)
  · exact ⟨A z.1 i,Submodule.subset_span (Or.inl ⟨i,rfl⟩),rfl⟩
  · exact ⟨B z.1 j,Submodule.subset_span (Or.inr ⟨j,rfl⟩),rfl⟩

theorem lift_output [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    (U : K → E →L[ℂ] F) (A : D → I → E) (w : I → ℝ)
    {S : E →L[ℂ] E} (h : columnOutput A w ≤ S) :
    columnOutput (lift U A) w ≤ send U S := by
  have le := send_positive U (sub_nonneg.mpr h)
  rw [map_sub] at le
  apply le_trans _ (sub_nonneg.mp le)
  simp only [columnOutput,map_sum,map_smul,send_rank,Fintype.sum_prod_type,lift]
  exact le_rfl

theorem lift_energy {U : K → E →L[ℂ] F}
    (c : ∀ x y, ∑ k, ⟪U k x,U k y⟫_ℂ = ⟪x,y⟫_ℂ) (x : E) :
    ∑ k, ‖U k x‖^2 ≤ 1 * ‖x‖^2 := by
  rw [one_mul]
  apply le_of_eq
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_pow]
  have h := c x x
  simp only [inner_self_eq_norm_sq_to_K] at h
  exact h

end SpinPair
