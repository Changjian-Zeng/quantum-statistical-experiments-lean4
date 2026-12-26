import GateEnergy
import PowerMix
import MixLabel
import ProductTest

noncomputable section
namespace CircleRead
open Matrix MeasureTheory Filter Topology Set
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

open SphereCalculus SphereMoments CircleLimits JointGrid CongruentForms ExteriorPowers QCert
variable {L : Type} [Fintype L] 

open scoped Classical
variable (W : Packet L) (i j : PhaseLabel L) {s : Set (Unit → ℂ)}

theorem spin_label (h : MeasurableSet s) (P : W.D → Polynomial ℂ) :
    Tendsto (spinMean s fun w => labelForm W 0 (i.pick w) (vecAt P (w ()))) atTop
      (𝓝 ((directions Unit).real s * labelEnergy W 0 i.pick P)) := by
  obtain ⟨C,c⟩ := label_ae_bound i W P
  apply power_mix h _ (label_int W 0 i.pick i.meas P) (C := C)
  filter_upwards [c] with w b
  have a : 0 ≤ labelForm W 0 (i.pick w) (vecAt P (w ())) := by
    rw [labelForm,Pi.zero_apply,Real.exp_zero,one_mul]
    exact (Complex.nonneg_iff.mp ((W.hp _).inv.posSemidef.dotProduct_mulVec_nonneg _)).1
  exact (abs_of_nonneg a).trans_le b

theorem test_piece (P Q : W.D → Polynomial ℂ)
    (e : vecAt P 0 = vecAt Q 0) (h : MeasurableSet s) (ε : ℝ) (p : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, low (toggle i j h n) W (vecAt P 0) ≤
      (directions Unit).real s * labelEnergy W 0 i.pick P +
      (directions Unit).real sᶜ * labelEnergy W 0 j.pick Q + ε := by
  have t := (spin_label W i h P).add (spin_label W j h.compl Q)
  filter_upwards [gate_energy W P Q e h (ε/2) (half_pos p),eventually_gt_atTop 0,
    t.eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos p)))] with n a pn b
  obtain ⟨T,c,l⟩ := a
  have u := (low_le (toggle i j h n) W T).trans (l (toggle i j h n))
  rw [c] at u
  have g := spin_piece h (label_int W 0 i.pick i.meas P) (label_int W 0 j.pick j.meas Q) pn
  have f := integral_congr_ae (μ := directions Unit) (Eventually.of_forall fun w : Unit → ℂ =>
    show labelForm W 0 ((toggle i j h n).pick w)
      (if w ∈ s then vecAt P (w () ^ n) else vecAt Q (w () ^ n)) =
        (if w ∈ s then labelForm W 0 (i.pick (w ^ n)) (vecAt P ((w ^ n) ())) else
          labelForm W 0 (j.pick (w ^ n)) (vecAt Q ((w ^ n) ()))) by
      by_cases q : w ∈ s <;> simp [toggle,q])
  rw [f,g] at u
  refine u.trans ?_
  conv_rhs => rw [← add_halves ε,← add_assoc]
  exact add_le_add_left (le_of_lt b) _

theorem mix_test (a b : ℝ) (p : 0 ≤ a) (q : 0 ≤ b) (u : a+b = 1)
    (s : Set (Unit → ℂ)) (h : MeasurableSet s) (l : (directions Unit).real s = a)
    (r : (directions Unit).real sᶜ = b) (x : W.D → ℂ) (ε : ℝ) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, low (toggle i j h n) W x ≤ a * low i W x + b * low j W x + ε := by
  obtain ⟨P,c,y⟩ := low_approx i W x (half_pos e)
  obtain ⟨Q,d,z⟩ := low_approx j W x (half_pos e)
  have g := test_piece W i j P Q (c.trans d.symm) h (ε/2) (half_pos e)
  rw [l,r,c] at g
  filter_upwards [g] with n t
  linarith only [t,mul_le_mul_of_nonneg_left y.le p,mul_le_mul_of_nonneg_left z.le q,
    congrArg (fun v => v * ε) u]

end CircleRead
#print axioms CircleRead.spin_label
#print axioms CircleRead.test_piece
#print axioms CircleRead.mix_test
