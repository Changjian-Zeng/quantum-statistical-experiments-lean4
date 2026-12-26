import Mathlib
import PairSupport
import PacketBase

noncomputable section
namespace PinRev
open Matrix QCert QuantumCommon BlockDiagMemory WordFixed Set
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius
set_option maxHeartbeats 1700000
variable {D G : Type} [Fintype D] [DecidableEq D] [Group G]
    {U : G → Sq D} {P Q H : Sq D}

structure Representation (U : G → Sq D) : Prop where
  one : U 1 = 1
  mul : ∀ g h, U (g*h) = U g * U h
  inv : ∀ g, U g⁻¹ = (U g)ᴴ

theorem rep_iso (r : Representation U) (g : G) : (U g)ᴴ * U g = 1 := by
  rw [← r.inv,← r.mul,inv_mul_cancel,r.one]

theorem rep_coiso (r : Representation U) (g : G) : U g * (U g)ᴴ = 1 := by
  rw [← r.inv,← r.mul,mul_inv_cancel,r.one]

theorem tr_frobenius (A : Sq D) : ‖A‖ ^ 2 = (Aᴴ * A).trace.re := by
  rw [Matrix.frobenius_norm_def,← Real.sqrt_eq_rpow,Real.sq_sqrt]
  · rw [Finset.sum_comm]
    simp only [Real.rpow_ofNat,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
      Complex.re_sum,conjTranspose_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [mul_comm,← starRingEnd_apply,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  positivity

theorem act_norm (r : Representation U) (g : G) (X : Sq D) :
    ‖U g * X * (U g)ᴴ‖ = ‖X‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [tr_frobenius,tr_frobenius,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ (U g)ᴴ (U g),
    rep_iso r,Matrix.mul_one,Matrix.trace_mul_cycle,← Matrix.mul_assoc,
    rep_iso r,Matrix.one_mul]

theorem norm_mid (A B : Sq D) (e : ‖B‖ = ‖A‖)
    (m : ‖A‖ ≤ ‖(1/2 : ℝ) • A + (1/2 : ℝ) • B‖) : A = B := by
  have d : ‖A+B‖ ^ 2 + ‖A-B‖ ^ 2 = 2 * ‖A‖ ^ 2 + 2 * ‖B‖ ^ 2 := by
    simp only [tr_frobenius,conjTranspose_add,conjTranspose_sub,Matrix.add_mul,
      Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,Matrix.trace_add,Matrix.trace_sub,
      Complex.add_re,Complex.sub_re]
    ring
  rw [← smul_add,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)] at m
  have l : 2 * ‖A‖ ≤ ‖A+B‖ := by linarith
  have k := pow_le_pow_left₀ (by positivity) l 2
  rw [e] at d
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg (A-B)]

def orbit (U : G → Sq D) (P : Sq D) := Set.range (fun g => U g * P * (U g)ᴴ)
def average (U : G → Sq D) (P : Sq D) := closure (convexHull ℝ (orbit U P))

omit [DecidableEq D] [Group G] in
theorem average_convex (U : G → Sq D) (P : Sq D) :
    Convex ℝ (average U P) := (convex_convexHull ℝ _).closure

theorem average_contains (r : Representation U) (P : Sq D) : P ∈ average U P := by
  apply subset_closure
  apply subset_convexHull
  exact ⟨1,by simp [r.one]⟩

theorem average_stable (r : Representation U) (h : H ∈ average U P) (g : G) :
    U g * H * (U g)ᴴ ∈ average U P := by
  let T := fun X : Sq D => U g * X * (U g)ᴴ
  have mt : MapsTo T (convexHull ℝ (orbit U P)) (convexHull ℝ (orbit U P)) := by
    change convexHull ℝ (orbit U P) ⊆ T ⁻¹' convexHull ℝ (orbit U P)
    apply convexHull_min
    · rintro _ ⟨b,rfl⟩
      change T _ ∈ convexHull ℝ (orbit U P)
      apply subset_convexHull
      refine ⟨g*b,?_⟩
      simp only [T,r.mul,conjTranspose_mul,Matrix.mul_assoc]
    intro X hx Y hy a b ha hb e
    change T (a • X + b • Y) ∈ convexHull ℝ (orbit U P)
    simp only [T,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
    exact (convex_convexHull ℝ (orbit U P)) (x := T X) (y := T Y) hx hy ha hb e
  exact mt.closure (by unfold T; fun_prop) h

theorem average_center (r : Representation U) (P : Sq D) :
    ∃ H ∈ average U P, ∀ g, H * U g = U g * H := by
  have b : average U P ⊆ Metric.closedBall 0 ‖P‖ := by
    refine closure_minimal (convexHull_min ?_ (convex_closedBall _ _)) Metric.isClosed_closedBall
    rintro _ ⟨g,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right,act_norm r]
  have c := (isCompact_closedBall 0 ‖P‖).of_isClosed_subset
    (show IsClosed (average U P) from isClosed_closure) b
  obtain ⟨H,h,m⟩ := c.exists_isMinOn ⟨P,average_contains r P⟩ continuous_norm.continuousOn
  refine ⟨H,h,fun g => ?_⟩
  have k := average_stable r h g
  have e := norm_mid H _ (act_norm r g H) (m ((average_convex U P) h k
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)))
  have v := congrArg (fun A : Sq D => A * U g) e
  simpa only [Matrix.mul_assoc,rep_iso r,Matrix.mul_one] using v

end PinRev
#print axioms PinRev.Representation
#print axioms PinRev.rep_iso
#print axioms PinRev.rep_coiso
#print axioms PinRev.tr_frobenius
#print axioms PinRev.act_norm
#print axioms PinRev.norm_mid
#print axioms PinRev.orbit
#print axioms PinRev.average
#print axioms PinRev.average_convex
#print axioms PinRev.average_contains
#print axioms PinRev.average_stable
#print axioms PinRev.average_center