import PowerMajorization.OrderSeparation
import PowerMajorization.OrderInterpolation
import PowerMajorization.AtomLaws

noncomputable section
namespace PowerMajorization
open Real
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def posterior (p q : ℝ) := q/(p+q)
def testValue (Y : BinaryClassicalExp ι) (f : ℝ → ℝ) :=
  ∑ i, (Y.p i + Y.q i) * f (posterior (Y.p i) (Y.q i))

theorem posterior_mass {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (p+q) * posterior p q = q := by
  by_cases h : p+q = 0
  · rw [h,zero_mul]
    linarith
  exact mul_div_cancel₀ _ h

theorem test_affine (Y : BinaryClassicalExp ι) (a b : ℝ) :
    testValue Y (fun z => a + b * z) = 2 * a + b := by
  have e (i : ι) : (Y.p i + Y.q i) * (a + b * posterior (Y.p i) (Y.q i)) =
      (Y.p i + Y.q i) * a + b * Y.q i := by
    rw [mul_add,mul_left_comm _ b,posterior_mass (Y.p.nonneg i) (Y.q.nonneg i)]
  unfold testValue
  simp_rw [e]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,Finset.sum_add_distrib,
    Y.p.total,Y.q.total]
  ring

theorem test_sum (Y : BinaryClassicalExp ι) (f g : ℝ → ℝ) (c : ℝ) :
    testValue Y (fun z => f z + c * g z) = testValue Y f + c * testValue Y g := by
  unfold testValue
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem test_hinge (Y : BinaryClassicalExp ι) (r : ℝ) :
    testValue Y (hinge r) = ∑ i, max ((1-r)*Y.q i - r*Y.p i) 0 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hinge,mul_max_of_nonneg _ _ (add_nonneg (Y.p.nonneg i) (Y.q.nonneg i)),
    mul_sub,posterior_mass (Y.p.nonneg i) (Y.q.nonneg i),mul_zero]
  congr 1
  ring

theorem test_hinge_left (Y : BinaryClassicalExp ι) {r : ℝ} (h : r ≤ 0) :
    testValue Y (hinge r) = (1-r) - r := by
  rw [test_hinge]
  have eq (i : ι) : 0 ≤ (1-r)*Y.q i - r*Y.p i := sub_nonneg.mpr
    ((mul_nonpos_of_nonpos_of_nonneg h (Y.p.nonneg i)).trans
      (mul_nonneg (by linarith) (Y.q.nonneg i)))
  simp_rw [max_eq_left (eq _)]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,Y.p.total,Y.q.total,mul_one,mul_one]

theorem test_hinge_right (Y : BinaryClassicalExp ι) {r : ℝ} (h : 1 ≤ r) :
    testValue Y (hinge r) = 0 := by
  rw [test_hinge]
  apply Finset.sum_eq_zero
  intro i _
  exact max_eq_right (sub_nonpos.mpr
    ((mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (Y.q.nonneg i)).trans
      (mul_nonneg (by linarith) (Y.p.nonneg i))))

theorem test_hinge_mid (Y : BinaryClassicalExp ι) {r : ℝ} (hl : 0 < r) (hr : r < 1) :
    testValue Y (hinge r) = (1-r) * (1 - overlap (law Y) (log (r/(1-r)))) := by
  have pos := sub_pos.mpr hr
  rw [test_hinge,overlap_law,exp_log (div_pos hl pos)]
  conv_rhs => rhs; lhs; rw [← Y.q.total]
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_sub,mul_min_of_nonneg _ _ pos.le,← mul_assoc,mul_div_cancel₀ _ pos.ne']
  rcases le_total (r*Y.p i) ((1-r)*Y.q i) with h|h
  · rw [min_eq_left h,max_eq_left (sub_nonneg.mpr h)]
  · rw [min_eq_right h,max_eq_right (sub_nonpos.mpr h),sub_self]

theorem test_hinge_mono (Y : BinaryClassicalExp ι) (X : BinaryClassicalExp κ)
    (h : ∀ t : ℝ, overlap (law Y) t ≤ overlap (law X) t) (r : ℝ) :
    testValue X (hinge r) ≤ testValue Y (hinge r) := by
  by_cases hl : r ≤ 0
  · rw [test_hinge_left X hl,test_hinge_left Y hl]
  by_cases hr : 1 ≤ r
  · rw [test_hinge_right X hr,test_hinge_right Y hr]
  rw [test_hinge_mid X (not_le.mp hl) (not_le.mp hr),
    test_hinge_mid Y (not_le.mp hl) (not_le.mp hr)]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (h _) _) (sub_nonneg.mpr (not_le.mp hr).le)

theorem test_mono (Y : BinaryClassicalExp ι) (X : BinaryClassicalExp κ)
    (h : ∀ t : ℝ, overlap (law Y) t ≤ overlap (law X) t)
    (f m : ℝ → ℝ) (hs : ∀ x y, f x + m x * (y-x) ≤ f y) :
    testValue X f ≤ testValue Y f := by
  let good := fun g => testValue X g ≤ testValue Y g
  have aff (a b : ℝ) : good (fun z => a + b*z) := by
    unfold good
    rw [test_affine,test_affine]
  have step (g : ℝ → ℝ) (hg : good g) (r c : ℝ) (hc : 0 ≤ c) :
      good (fun z => g z + c * hinge r z) := by
    unfold good
    rw [test_sum,test_sum]
    exact add_le_add hg (mul_le_mul_of_nonneg_left (test_hinge_mono Y X h r) hc)
  let S := Finset.univ.image (fun i => posterior (X.p i) (X.q i)) ∪
    Finset.univ.image (fun i => posterior (Y.p i) (Y.q i))
  obtain ⟨g,hg,e,_⟩ := interpolation good aff step f m hs S
  have hx : testValue X g = testValue X f :=
    Finset.sum_congr rfl fun i _ => congrArg _ (e _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  have hy : testValue Y g = testValue Y f :=
    Finset.sum_congr rfl fun i _ => congrArg _ (e _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  rw [← hx,← hy]
  exact hg

end PowerMajorization
