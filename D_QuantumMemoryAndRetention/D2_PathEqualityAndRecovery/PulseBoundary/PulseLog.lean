import LineFamilies

noncomputable section
namespace LieMemory
open Matrix MeasureTheory BlockDiagMemory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {d h p : ℕ}

def pulseLog (X : Fin h → Space d) (a : Fin h) (D : ℝ → Space d)
    (j : Fin p → Fin h) {y : Fin p → ℝ} (B : ∀ i, ContDiffBump (y i)) :
    (ℝ × Coordinates p) →ₗ[ℝ] (ℝ → Space d) where
  toFun q u := q.1 • D u + ∑ i, (q.2 i * B i u) • siteVector X a (j i) (fun _ => 1) u
  map_add' := by
    intro q r
    funext u
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,add_mul,add_smul,Finset.sum_add_distrib]
    abel
  map_smul' := by
    intro c q
    funext u
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,
      smul_add,Finset.smul_sum,smul_smul,mul_assoc]

variable (X : Fin h → Space d) (a : Fin h) (D : ℝ → Space d)
  (j : Fin p → Fin h) {y : Fin p → ℝ} (B : ∀ i, ContDiffBump (y i))

theorem pulseLog_apply (q : ℝ × Coordinates p) (u : ℝ) :
    pulseLog X a D j B q u =
      q.1 • D u + ∑ i, (q.2 i * B i u) • siteVector X a (j i) (fun _ => 1) u := rfl

theorem pulseLog_base : pulseLog X a D j B (1,0) = D := by
  funext u
  simp [pulseLog_apply]

theorem pulseLog_axis (i : Fin p) (u : ℝ) :
    pulseLog X a D j B (0,Pi.single i 1) u =
      B i u • siteVector X a (j i) (fun _ => 1) u := by
  rw [pulseLog_apply,Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]
  · simp

theorem pulseLog_disjoint (i : Fin p) (hD : ∀ u ∈ tsupport (B i), D u = 0) (u : ℝ) :
    pulseLog X a D j B (0,Pi.single i 1) u = 0 ∨ D u = 0 := by
  by_cases h : u ∈ tsupport (B i)
  · exact Or.inr (hD u h)
  exact Or.inl (by rw [pulseLog_axis,image_eq_zero_of_notMem_tsupport h,zero_smul])

theorem pulseLog_site_continuous (k : Fin h) :
    Continuous (siteVector X a k (fun _ => 1)) :=
  continuous_iff_continuousAt.mpr fun _ => site_continuous X a k continuousAt_const

theorem pulseLog_site_hermitian (k : Fin h) (u : ℝ) :
    (siteVector X a k (fun _ => 1) u).IsHermitian := by
  have hk : (direction (X a) (X k)).IsHermitian := cfc_predicate Real.log _
  unfold IsHermitian siteVector
  simp only [conjTranspose_one,Matrix.one_mul,Matrix.mul_one,conjTranspose_mul,
    conjTranspose_conjTranspose,hk.eq,Matrix.mul_assoc]

theorem pulseLog_measurable (hm : Measurable D) (q : ℝ × Coordinates p) :
    Measurable (pulseLog X a D j B q) := by
  change Measurable (fun u => q.1 • D u +
    ∑ i, (q.2 i * B i u) • siteVector X a (j i) (fun _ => 1) u)
  refine (hm.const_smul q.1).add (Finset.measurable_sum _ ?_)
  intro i _
  exact (((B i).continuous.const_mul (q.2 i)).smul (pulseLog_site_continuous X a (j i))).measurable

theorem pulseLog_hermitian (hh : ∀ u, (D u).IsHermitian) (q : ℝ × Coordinates p) (u : ℝ) :
    (pulseLog X a D j B q u).IsHermitian := by
  rw [pulseLog_apply]
  refine ((hh u).smul (star_trivial q.1)).add ?_
  unfold IsHermitian
  rw [conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact ((pulseLog_site_hermitian X a (j i) u).smul (star_trivial (q.2 i * B i u))).eq

theorem pulseLog_bounded {C : ℝ} (hb : ∀ u, ‖D u‖ ≤ C) (q : ℝ × Coordinates p) :
    ∃ M : ℝ, ∀ u, ‖pulseLog X a D j B q u‖ ≤ M := by
  have b (i : Fin p) : ∃ r : ℝ, ∀ u,
      ‖(q.2 i * B i u) • siteVector X a (j i) (fun _ => 1) u‖ ≤ r := by
    have c : HasCompactSupport (fun u => q.2 i * B i u) :=
      (B i).hasCompactSupport.mul_left (f := fun _ => q.2 i)
    exact (c.smul_right (f' := siteVector X a (j i) (fun _ => 1))).exists_bound_of_continuous
      (((B i).continuous.const_mul (q.2 i)).smul (pulseLog_site_continuous X a (j i)))
  choose r hr using b
  refine ⟨‖q.1‖ * C + ∑ i, r i,fun u => ?_⟩
  rw [pulseLog_apply]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans
    (Finset.sum_le_sum (fun i _ => hr i u))))
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hb u) (norm_nonneg _)

end LieMemory
