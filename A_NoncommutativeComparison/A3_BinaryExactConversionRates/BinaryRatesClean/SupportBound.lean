import EpigraphSplit
import MixClosure
import ExactFiber

noncomputable section
namespace CircleLimits
open Matrix Real QCert QuantumCommon BlockDiagMemory JointGrid SingleSign CongruentForms
open TraceStates PeakForms ExteriorPowers
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {L D E : Type} {I : Type*} {p : I → L → ℝ} {h : I → ℝ} {w : L → ℝ}
variable {a b r t : ℝ}

variable [Fintype L]

theorem slope_continuous (y : L → ℝ) : Continuous (fun x => slope x y) :=
  continuous_finsetSum _ (fun i _ => (continuous_apply i).mul continuous_const)

theorem support_iff (m : Mixes p h) (w0 : ∃ i, p i = w) :
    NoGap p h w r ↔ (w,r) ∈ closure (upperSetOf p h) := by
  constructor
  · intro g
    by_contra nh
    obtain ⟨i,hi⟩ := w0
    have u : (w,max (h i) (r+1)) ∈ upperSetOf p h := ⟨i,hi,le_max_left _ _⟩
    obtain ⟨y,k,l,d⟩ := split_point (mix_closure m) isClosed_closure nh
      (subset_closure u) (lt_max_of_lt_right (by linarith))
    exact l.not_ge (g y k (fun j => (d (p j,h j) (subset_closure ⟨j,rfl,le_rfl⟩))))
  · intro z y k l
    have hs : IsClosed {a : (L → ℝ) × ℝ | k ≤ a.2 + slope a.1 y} :=
      isClosed_le continuous_const (continuous_snd.add ((slope_continuous y).comp continuous_fst))
    refine closure_minimal ?_ hs z
    rintro ⟨x,t⟩ ⟨i,hi,hb⟩
    change k ≤ t + slope x y
    change p i = x at hi
    rw [← hi]
    exact (l i).trans (add_le_add_left hb _)

theorem support_actual (m : Mixes p h) (a : Adjusts p h w) (w0 : ∃ i, p i = w)
    (g : NoGap p h w r) {ε : ℝ} (e : 0 < ε) :
    ∃ i, p i = w ∧ h i < r + ε :=
  exact_fiber a ((support_iff m w0).mp g) e

end CircleLimits
#print axioms CircleLimits.slope_continuous
#print axioms CircleLimits.support_iff
#print axioms CircleLimits.support_actual
