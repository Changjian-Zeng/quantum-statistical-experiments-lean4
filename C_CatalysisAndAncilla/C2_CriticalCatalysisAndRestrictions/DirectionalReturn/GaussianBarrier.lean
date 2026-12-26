import GaussianSlice
noncomputable section
namespace GaussianRange
open Real Filter Topology LatticeReturn GaussianCuts Finset
set_option maxHeartbeats 2000000

variable {C D : Step} {A B r s : ℝ}

theorem barrier (C D : Step) (d : ℕ) (hv : C.variance 0 < D.variance 0)
    (hs : 0 ≤ s) (h : s < A)
    (neg : ¬ Uniform r (C.variance 0) (D.variance 0) B A) :
    ∀ᶠ n : ℕ in atTop, ∀ g : ℤ → ℝ, (∀ i, 0 ≤ g i) →
      ∀ z ∈ grid n s, 0 < g z →
      (∀ i ∉ grid n s, exp B * g i ≤ (n:ℝ)⁻¹ * g z) →
      ∃ t : ℤ, exp B * sumAt D (n-d) t g < sumAt C n t g := by
  obtain ⟨R,ε,he,w⟩ := witness (C.variance_pos 0) hv hs h neg
  have top : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have small : Tendsto (fun n : ℕ => root / √(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop top
  filter_upwards [uniform_sample C D B (R+s) d (half_pos he),
    small.eventually (gt_mem_nhds (half_pos he)),eventually_gt_atTop 0] with n hu hε hn
  intro g hg z hz hp tail
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have sp := sqrt_pos.mpr np
  have mass : g z ≤ ∑ i ∈ grid n s, g i := single_le_sum (fun i _ => hg i) hz
  obtain ⟨x,hx,hw⟩ := w (grid n s) g (fun i => (i:ℝ)/√(n:ℝ)) (fun _ _ => hg _)
    (fun i hi => by
      rw [abs_div,abs_of_pos sp, div_le_iff₀ sp]
      exact (grid_mem n s i).mp hi) (hp.trans_le mass)
  have e := sampled_gap (C:=C) (D:=D) (d:=d) g hg (grid n s) np hw
    (fun i hi => hu _ ((abs_sub _ _).trans (add_le_add hx (by
      rw [abs_div,abs_of_pos sp,div_le_iff₀ sp]
      exact (grid_mem n s i).mp hi))))
  let t := floorGrid x n
  have k : root * √(n:ℝ) * (n:ℝ)⁻¹ = root / √(n:ℝ) := by
    field_simp
    rw [sq_sqrt np.le]
  have a : (n:ℝ)⁻¹ * g z <
      slice C n t g (grid n s) - exp B * slice D (n-d) t g (grid n s) := by
    apply lt_of_mul_lt_mul_left _ (mul_pos root_pos sp).le
    rw [← mul_assoc,k]
    exact ((mul_lt_mul_of_pos_right hε hp).trans_le (mul_le_mul_of_nonneg_left mass
      (half_pos he).le)).trans_le e
  refine ⟨t,?_⟩
  apply lt_of_le_of_lt (outside D (n-d) t g (grid n s) (by positivity) tail)
  exact (add_lt_of_lt_sub_left a).trans_le (inside C n t g (grid n s) hg)

theorem reject (C D : Step) (d : ℕ) (hv : C.variance 0 < D.variance 0)
    (neg : ¬ Uniform r (C.variance 0) (D.variance 0) B A)
    {b : ℝ} (hb : 0 ≤ b) (hb' : b < A/2) :
    ∃ l : ℝ, 0 < l ∧ l ≤ 1/2 ∧ ∀ᶠ n : ℕ in atTop, ∀ F : ℝ, ∀ g : ℝ → ℝ,
      Score l F g → (∀ t : ℤ, sumAt C n t (fun i => g i) ≤
        exp B * sumAt D (n-d) t (fun i => g i)) →
      F < exp (-(b*√(n:ℝ))) := by
  obtain ⟨a,hba,haA⟩ := exists_between (show 2*b < A by linarith)
  obtain ⟨s,has,hsA⟩ := exists_between haA
  have ha : 0 < a := by linarith
  obtain ⟨l,hp,lu⟩ := exists_between (show (0:ℝ) < min (1/2) ((a/2-b)/a) from
    lt_min (by norm_num) (div_pos (by linarith) ha))
  have hm := (lt_div_iff₀ ha).mp (lt_min_iff.mp lu).2
  refine ⟨l,hp,(lt_min_iff.mp lu).1.le,?_⟩
  filter_upwards [barrier C D d hv (ha.trans has).le hsA neg,center_positive (l:=l) hba,
    shelf_bounds ha.le has,decay (b:=b) B hp has (by linarith)] with n hin hcen hsh htail
  intro F g w e
  by_contra! bad
  obtain ⟨z,hz,hg,he⟩ := three_sites w _ hsh.1
  have hzero := hcen F _ bad (w.center (a*√(n:ℝ)) (by positivity))
  have hmax := hzero.trans (mul_le_mul_of_nonneg_left hg (by norm_num))
  have pos : 0 < probe g z := by linarith [exp_pos (-(b+l*a)*√(n:ℝ))]
  have mem : -z ∈ grid n s := by
    rw [grid_mem,Int.cast_neg,abs_neg]
    exact hz.trans hsh.2.2
  have q := hin (fun i => g i) (fun _ => w.pos _) (-z) mem
  rw [Int.cast_neg] at q
  have outside : ∀ i ∉ grid n s, exp B * g (i:ℝ) ≤ (n:ℝ)⁻¹ * g (-(z:ℝ)) := by
    intro i hi
    have u := not_le.mp (mt (grid_mem n s i).mpr hi)
    have h1 := he (i:ℝ) (hsh.2.2.trans u.le)
    exact (mul_le_mul_of_nonneg_left h1 (exp_pos B).le).trans
      (htail _ _ u hsh.2.1 hmax).le
  obtain ⟨t,ht⟩ := q pos outside
  exact ht.not_ge (e t)
end GaussianRange