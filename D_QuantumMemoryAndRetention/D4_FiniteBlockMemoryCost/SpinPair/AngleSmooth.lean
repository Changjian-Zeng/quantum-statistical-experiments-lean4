import SmoothInterval

noncomputable section
namespace AngleSmooth
open Real

open scoped ContDiff

def factor (p : Point) := Real.exp (BinomialRatio.logModel p.2.1 p.2.2.1 p.2.2.2)

def value (a : ℝ) (p : Point) :=
  AngleLocal.model p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2 a

variable {p : Point} {a : ℝ}

theorem factor_at (hp : p ∈ interiorSet) : ContDiffAt ℝ ∞ factor p := by
  obtain ⟨_,li,hi,lj,hj⟩ := hp
  have m := (BinomialRatio.model_smooth li hi lj hj).of_le
    (show (∞ : WithTop ℕ∞) ≤ ⊤ from le_top)
  exact (m.comp (f := fun q : Point => q.2) p (by fun_prop)).exp

theorem model_at (ha : 0 ≤ a) (small : a < π/2) (hp : p ∈ interiorSet) :
    ContDiffAt ℝ ∞ (value a) p :=
  (factor_at hp).mul ((normalized_on ha small).contDiffAt (domain_open.mem_nhds hp.1))

theorem model_on (ha : 0 ≤ a) (small : a < π/2) :
    ContDiffOn ℝ ∞ (value a) interiorSet :=
  fun _ hp => (model_at ha small hp).contDiffWithinAt

theorem model_derivative (ha : 0 ≤ a) (small : a < π/2) (hp : p ∈ interiorSet) :
    HasFDerivAt (value a)
      (factor p • ((2*π)⁻¹ • (∫ t in -a..a, fderiv ℝ (fun q => kernel q t) p)) +
        normalized a p • fderiv ℝ factor p) p :=
  ((factor_at hp).differentiableAt (by simp)).hasFDerivAt.mul
    (normalized_derivative ha small hp.1)

theorem model_smooth {c s r h i j : ℝ} (hc : 0 < c) (hs : 0 < s) (hr : 0 < r)
    (gap : c*r < s) (ha : 0 ≤ a) (small : a < π/2) (li : 0 < i) (hi : i < h)
    (lj : 0 < j) (hj : j < h) :
    ContDiffAt ℝ ∞ (fun q : Point =>
      AngleLocal.model q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2.1 q.2.2.2 a) ((c,s,r),(h,i,j)) :=
  model_at ha small ⟨⟨hc,hs,hr,gap⟩,li,hi,lj,hj⟩

theorem log_model_at (ha : 0 ≤ a) (small : a < π/2) (hp : p ∈ interiorSet)
    (positive : 0 < value a p) : ContDiffAt ℝ ∞ (fun q => Real.log (value a q)) p :=
  (model_at ha small hp).log positive.ne'

end AngleSmooth