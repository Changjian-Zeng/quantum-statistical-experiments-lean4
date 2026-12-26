import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Mul

noncomputable section
namespace LieMemory
open Module Filter Topology
open scoped InnerProductSpace NNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem toeplitz_lower (W : E →L[ℂ] E) {a : ℝ} (ha : 0 < a)
    (hc : ∀ x, a * ‖x‖^2 ≤ (⟪x,W x⟫_ℂ).re) (x : E) : ‖x‖ ≤ a⁻¹ * ‖W x‖ := by
  rw [← mul_le_mul_iff_right₀ ha,← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul]
  by_cases h : x = 0
  · simp [h]
  have k := (hc x).trans ((Complex.re_le_norm _).trans (norm_inner_le_norm x (W x)))
  rw [pow_two,← mul_assoc,mul_comm a, mul_assoc] at k
  exact (mul_le_mul_iff_right₀ (norm_pos_iff.mpr h)).mp k

theorem toeplitz_unit [CompleteSpace E] (W : E →L[ℂ] E) {a : ℝ} (ha : 0 < a)
    (hc : ∀ x, a * ‖x‖^2 ≤ (⟪x,W x⟫_ℂ).re) : IsUnit W := by
  have h : AntilipschitzWith (⟨a⁻¹,(inv_pos.mpr ha).le⟩ : ℝ≥0) W :=
    W.antilipschitz_of_bound (toeplitz_lower W ha hc)
  have cl : IsClosed (W.range : Set E) := h.isClosed_range W.uniformContinuous
  have : CompleteSpace W.range := cl.completeSpace_coe
  refine ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨h.injective,?_⟩
  change Function.Surjective W.toLinearMap
  rw [← LinearMap.range_eq_top]
  rw [← W.range.orthogonal_orthogonal]
  apply Submodule.eq_top_iff'.mpr
  intro x y hy
  have t : ⟪W y,y⟫_ℂ = 0 := hy _ ⟨y,rfl⟩
  have z : ⟪y,W y⟫_ℂ = 0 := by rw [← inner_conj_symm,t,map_zero]
  have hy0 : y = 0 := by
    by_contra hn
    have v := hc y
    rw [z,Complex.zero_re] at v
    exact (mul_pos ha (pow_pos (norm_pos_iff.mpr hn) 2)).not_ge v
  rw [hy0,inner_zero_left]

variable (S : Submodule ℂ E) [CompleteSpace S]

def toeplitzBlock : (E →L[ℂ] E) →L[ℂ] (S →L[ℂ] S) :=
  (ContinuousLinearMap.compL ℂ S E S S.orthogonalProjectionOnto).comp
    ((ContinuousLinearMap.compL ℂ S E E).flip S.subtypeL)

def toeplitzLift : (S →L[ℂ] S) →L[ℂ] (E →L[ℂ] E) :=
  (ContinuousLinearMap.compL ℂ E S E S.subtypeL).comp
    ((ContinuousLinearMap.compL ℂ E S S).flip S.orthogonalProjectionOnto)

def toeplitzGreen (W : E →L[ℂ] E) : E →L[ℂ] E :=
  toeplitzLift S (Ring.inverse (toeplitzBlock S W))

def toeplitzMap (W : E →L[ℂ] E) : E →L[ℂ] E :=
  1 - toeplitzGreen S W * W

theorem toeplitz_block_inner (W : E →L[ℂ] E) (x y : S) :
    ⟪x,toeplitzBlock S W y⟫_ℂ = ⟪(x:E),W y⟫_ℂ :=
  Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left _ _

theorem toeplitz_block_unit (W : E →L[ℂ] E) {a : ℝ} (ha : 0 < a)
    (hc : ∀ x, a * ‖x‖^2 ≤ (⟪x,W x⟫_ℂ).re) : IsUnit (toeplitzBlock S W) := by
  apply toeplitz_unit _ ha
  intro x
  rw [toeplitz_block_inner]
  exact hc x

theorem toeplitz_green_mem (W : E →L[ℂ] E) (x : E) : toeplitzGreen S W x ∈ S :=
  (Ring.inverse (toeplitzBlock S W) (S.orthogonalProjectionOnto x)).property

theorem toeplitz_green_eq (W : E →L[ℂ] E) {a : ℝ} (ha : 0 < a)
    (hc : ∀ x, a * ‖x‖^2 ≤ (⟪x,W x⟫_ℂ).re) (x : E) (y : E) (hy : y ∈ S) :
    ⟪y,W (toeplitzGreen S W x)⟫_ℂ = ⟪y,x⟫_ℂ := by
  let v : S := ⟨y,hy⟩
  let T := toeplitzBlock S W
  let P := S.orthogonalProjectionOnto
  change ⟪(v:E),W (Ring.inverse T (P x))⟫_ℂ = ⟪(v:E),x⟫_ℂ
  rw [← toeplitz_block_inner]
  change ⟪v,(T * Ring.inverse T) (P x)⟫_ℂ = _
  rw [Ring.mul_inverse_cancel _ (toeplitz_block_unit S W ha hc)]
  exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left _ _

theorem toeplitz_map_spec (W : E →L[ℂ] E) {a : ℝ} (ha : 0 < a)
    (hc : ∀ x, a * ‖x‖^2 ≤ (⟪x,W x⟫_ℂ).re) (x : E) :
    toeplitzMap S W x - x ∈ S ∧ ∀ y ∈ S, ⟪y,W (toeplitzMap S W x)⟫_ℂ = 0 := by
  change x - toeplitzGreen S W (W x) - x ∈ S ∧
    ∀ y ∈ S, ⟪y,W (x - toeplitzGreen S W (W x))⟫_ℂ = 0
  constructor
  · rw [sub_right_comm,sub_self,zero_sub]
    exact S.neg_mem (toeplitz_green_mem S W _)
  · intro y hy
    rw [map_sub,inner_sub_right,toeplitz_green_eq S W ha hc _ y hy,sub_self]

theorem toeplitz_minimum (W : E →L[ℂ] E) (hW : ∀ x y, ⟪W x,y⟫_ℂ = ⟪x,W y⟫_ℂ)
    {a : ℝ} (ha : 0 < a) (hc : ∀ x, a * ‖x‖^2 ≤ (⟪x,W x⟫_ℂ).re)
    (x z : E) (hz : z - x ∈ S) :
    let r := toeplitzMap S W x
    (⟪r,W r⟫_ℂ).re + a * ‖z - r‖^2 ≤ (⟪z,W z⟫_ℂ).re := by
  intro r
  obtain ⟨m,k⟩ := toeplitz_map_spec S W ha hc x
  have h : z - r ∈ S := by
    simpa only [sub_sub_sub_cancel_right] using S.sub_mem hz m
  have h1 : ⟪z-r,W r⟫_ℂ = 0 := k _ h
  have h2 : ⟪r,W (z-r)⟫_ℂ = 0 := by rw [← hW,← inner_conj_symm,h1,map_zero]
  have eq : ⟪z,W z⟫_ℂ = ⟪r,W r⟫_ℂ + ⟪z-r,W (z-r)⟫_ℂ := by
    calc
      _ = ⟪r+(z-r),W (r+(z-r))⟫_ℂ := by rw [add_sub_cancel]
      _ = _ := by
        rw [map_add,inner_add_left,inner_add_right,inner_add_right,h1,h2,zero_add,add_zero]
  rw [eq,Complex.add_re]
  exact add_le_add_right (hc (z-r)) _

theorem toeplitz_unique_minimum (W : E →L[ℂ] E)
    (hW : ∀ x y, ⟪W x,y⟫_ℂ = ⟪x,W y⟫_ℂ)
    {a : ℝ} (ha : 0 < a) (hc : ∀ x, a * ‖x‖^2 ≤ (⟪x,W x⟫_ℂ).re)
    (x z : E) (hz : z - x ∈ S) :
    (⟪z,W z⟫_ℂ).re ≤ (⟪toeplitzMap S W x,W (toeplitzMap S W x)⟫_ℂ).re ↔
      z = toeplitzMap S W x := by
  refine ⟨fun h => ?_,by rintro rfl; exact le_rfl⟩
  have e := (toeplitz_minimum S W hW ha hc x z hz).trans h
  by_contra hn
  exact (lt_add_of_pos_right _ (mul_pos ha
    (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) 2))).not_ge e

theorem toeplitz_unique (W : E →L[ℂ] E) {a : ℝ} (ha : 0 < a)
    (hc : ∀ x, a * ‖x‖^2 ≤ (⟪x,W x⟫_ℂ).re) (x z : E) (hz : z - x ∈ S)
    (ho : ∀ y ∈ S, ⟪y,W z⟫_ℂ = 0) : z = toeplitzMap S W x := by
  obtain ⟨m,k⟩ := toeplitz_map_spec S W ha hc x
  have h : z - toeplitzMap S W x ∈ S := by
    simpa only [sub_sub_sub_cancel_right] using S.sub_mem hz m
  have h1 := hc (z - toeplitzMap S W x)
  rw [map_sub,inner_sub_right,ho _ h,k _ h,sub_zero,Complex.zero_re] at h1
  by_contra hn
  exact (mul_pos ha (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) 2)).not_ge h1

theorem toeplitz_bounds (W : E →L[ℂ] E) (hW : ∀ x y, ⟪W x,y⟫_ℂ = ⟪x,W y⟫_ℂ)
    {a b : ℝ} (ha : 0 < a) (hc : ∀ x, a * ‖x‖^2 ≤ (⟪x,W x⟫_ℂ).re)
    (hu : ∀ x, (⟪x,W x⟫_ℂ).re ≤ b * ‖x‖^2) (x : E)
    (hx : ∀ y ∈ S, ⟪x,y⟫_ℂ = 0) :
    let r := toeplitzMap S W x
    a * ‖x‖^2 ≤ (⟪r,W r⟫_ℂ).re ∧ (⟪r,W r⟫_ℂ).re ≤ b * ‖x‖^2 := by
  intro r
  have m : r - x ∈ S := (toeplitz_map_spec S W ha hc x).1
  have h : ‖x‖^2 ≤ ‖r‖^2 := by
    have e := norm_add_sq (𝕜 := ℂ) x (r-x)
    rw [add_sub_cancel,hx _ m,map_zero,mul_zero,add_zero] at e
    rw [e]
    exact le_add_of_nonneg_right (sq_nonneg _)
  refine ⟨(mul_le_mul_of_nonneg_left h ha.le).trans (hc r),?_⟩
  exact (le_add_of_nonneg_right (mul_nonneg ha.le (sq_nonneg _))).trans
    ((toeplitz_minimum S W hW ha hc x x (by simp)).trans (hu x))

theorem toeplitz_minimizer [CompleteSpace E] (S : Submodule ℂ E) (hs : IsClosed (S : Set E))
    (W : E →L[ℂ] E) (hW : ∀ x y, ⟪W x,y⟫_ℂ = ⟪x,W y⟫_ℂ)
    {a : ℝ} (ha : 0 < a) (hc : ∀ x, a * ‖x‖^2 ≤ (⟪x,W x⟫_ℂ).re) :
    ∃ R : E →L[ℂ] E, ∀ x, (R x - x ∈ S ∧ ∀ y ∈ S, ⟪y,W (R x)⟫_ℂ = 0) ∧
      ∀ z, z - x ∈ S → (⟪R x,W (R x)⟫_ℂ).re + a * ‖z-R x‖^2 ≤ (⟪z,W z⟫_ℂ).re := by
  have : CompleteSpace S := hs.completeSpace_coe
  exact ⟨toeplitzMap S W,fun x => ⟨toeplitz_map_spec S W ha hc x,toeplitz_minimum S W hW ha hc x⟩⟩

theorem toeplitz_solution [CompleteSpace E] (S : Submodule ℂ E) (hs : IsClosed (S : Set E))
    (W : E →L[ℂ] E) (hW : ∀ x y, ⟪W x,y⟫_ℂ = ⟪x,W y⟫_ℂ)
    {a : ℝ} (ha : 0 < a) (hc : ∀ x, a * ‖x‖^2 ≤ (⟪x,W x⟫_ℂ).re) :
    ∃ R : E →L[ℂ] E, ∀ x, R x - x ∈ S ∧ ∀ y ∈ S, ⟪y,W (R x)⟫_ℂ = 0 := by
  obtain ⟨R,h⟩ := toeplitz_minimizer S hs W hW ha hc
  exact ⟨R,fun x => (h x).1⟩

theorem toeplitz_green_norm (W : E →L[ℂ] E) {a : ℝ} (ha : 0 < a)
    (hc : ∀ x, a * ‖x‖^2 ≤ (⟪x,W x⟫_ℂ).re) :
    ‖toeplitzGreen S W‖ ≤ a⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_pos.mpr ha).le fun x => ?_
  let T := toeplitzBlock S W
  let P := S.orthogonalProjectionOnto
  have ht (v : S) : a * ‖v‖^2 ≤ (⟪v,T v⟫_ℂ).re := by
    unfold T
    rw [toeplitz_block_inner]
    exact hc v
  have h := toeplitz_lower T ha ht (Ring.inverse T (P x))
  change ‖Ring.inverse T (P x)‖ ≤ a⁻¹ * ‖(T * Ring.inverse T) (P x)‖ at h
  rw [Ring.mul_inverse_cancel _ (toeplitz_block_unit S W ha hc)] at h
  exact h.trans (mul_le_mul_of_nonneg_left (S.norm_orthogonalProjectionOnto_apply_le x)
    (inv_pos.mpr ha).le)

theorem toeplitz_shift (W : E →L[ℂ] E) {a : ℝ} (ha : 0 < a)
    (hc : ∀ x, a * ‖x‖^2 ≤ (⟪x,W x⟫_ℂ).re)
    (D : E →L[ℂ] E) (hD : ∀ y ∈ S, D y ∈ S)
    (x z : E) (hx : D x ∈ S) :
    ⟪D (toeplitzMap S W x),W (toeplitzMap S W z)⟫_ℂ = 0 := by
  apply (toeplitz_map_spec S W ha hc z).2
  have d := hD _ (toeplitz_map_spec S W ha hc x).1
  rw [map_sub] at d
  exact (S.sub_mem_iff_left hx).mp d

theorem toeplitz_transfer_analytic {A D : Type} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] [NormedAddCommGroup D] [NormedSpace ℂ D] (b : D →L[ℂ] A)
    (l : A →L[ℂ] D) (x : D) (ht : IsUnit (b x)) :
    AnalyticAt ℂ (fun y => l (Ring.inverse (b y))) x := by
  have h : AnalyticAt ℂ Ring.inverse (b x) := analyticOnNhd_inverse _ ht
  exact (l.analyticAt _).comp (h.comp (b.analyticAt x))

theorem toeplitz_green_analytic (W : E →L[ℂ] E) {a : ℝ} (ha : 0 < a)
    (hc : ∀ x, a * ‖x‖^2 ≤ (⟪x,W x⟫_ℂ).re) :
    AnalyticAt ℂ (toeplitzGreen S) W := by
  exact toeplitz_transfer_analytic (A := S →L[ℂ] S) (D := E →L[ℂ] E)
    (toeplitzBlock S) (toeplitzLift S) W (toeplitz_block_unit S W ha hc)

theorem toeplitz_map_analytic [CompleteSpace E] (W : E →L[ℂ] E) {a : ℝ} (ha : 0 < a)
    (hc : ∀ x, a * ‖x‖^2 ≤ (⟪x,W x⟫_ℂ).re) :
    AnalyticAt ℂ (toeplitzMap S) W :=
  analyticAt_const.sub ((toeplitz_green_analytic S W ha hc).mul analyticAt_id)

theorem toeplitz_real_analytic [CompleteSpace E] {D : Type} [NormedAddCommGroup D]
    [NormedSpace ℝ D] {W : D → E →L[ℂ] E} {x : D} (hw : AnalyticAt ℝ W x)
    {a : ℝ} (ha : 0 < a) (hc : ∀ z, a * ‖z‖^2 ≤ (⟪z,W x z⟫_ℂ).re) :
    AnalyticAt ℝ (fun u => toeplitzMap S (W u)) x :=
  ((toeplitz_map_analytic S (W x) ha hc).restrictScalars (𝕜 := ℝ)).comp hw

theorem toeplitz_inverse_deriv {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (T : A) (ht : IsUnit T) :
    ∃ D : A →L[ℂ] A, HasFDerivAt Ring.inverse D T ∧
      ∀ H : A, D H = -(Ring.inverse T * H * Ring.inverse T) := by
  obtain ⟨u,rfl⟩ := ht
  refine ⟨_,hasFDerivAt_ringInverse u,?_⟩
  intro H
  rw [Ring.inverse_unit]
  rfl

theorem toeplitz_transfer_deriv {A D : Type} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] [NormedAddCommGroup D] [NormedSpace ℂ D] (b : D →L[ℂ] A)
    (l : A →L[ℂ] D) (x : D) (ht : IsUnit (b x)) :
    ∃ L : D →L[ℂ] D, HasFDerivAt (fun y => l (Ring.inverse (b y))) L x ∧
      ∀ H, L H = -l (Ring.inverse (b x) * b H * Ring.inverse (b x)) := by
  obtain ⟨d,hd,e⟩ := toeplitz_inverse_deriv _ ht
  refine ⟨_,l.hasFDerivAt.comp x (hd.comp x b.hasFDerivAt),?_⟩
  intro H
  change l (d (b H)) = _
  rw [e,map_neg]

theorem toeplitz_green_deriv (W : E →L[ℂ] E) {a : ℝ} (ha : 0 < a)
    (hc : ∀ x, a * ‖x‖^2 ≤ (⟪x,W x⟫_ℂ).re) :
    HasFDerivAt (toeplitzGreen S)
      (-ContinuousLinearMap.mulLeftRight ℂ (E →L[ℂ] E) (toeplitzGreen S W) (toeplitzGreen S W)) W := by
  obtain ⟨D,d,eq⟩ := toeplitz_transfer_deriv (A := S →L[ℂ] S) (D := E →L[ℂ] E)
    (toeplitzBlock S) (toeplitzLift S) W (toeplitz_block_unit S W ha hc)
  convert! d using 1
  apply ContinuousLinearMap.ext
  intro H
  rw [eq]
  rfl

theorem toeplitz_map_deriv (W : E →L[ℂ] E) {a : ℝ} (ha : 0 < a)
    (hc : ∀ x, a * ‖x‖^2 ≤ (⟪x,W x⟫_ℂ).re) :
    HasFDerivAt (toeplitzMap S)
      (-ContinuousLinearMap.mulLeftRight ℂ (E →L[ℂ] E) (toeplitzGreen S W) (toeplitzMap S W)) W := by
  have k := ((toeplitz_green_deriv S W ha hc).mul' (hasFDerivAt_id W)).const_sub (1 : E →L[ℂ] E)
  convert! k using 1
  apply ContinuousLinearMap.ext
  intro H
  let G := toeplitzGreen S W
  change -(G * H * (1-G*W)) = -(G*H + -(G*H*G) * W)
  rw [mul_sub,mul_one,neg_mul,← mul_assoc,sub_eq_add_neg]

end LieMemory
