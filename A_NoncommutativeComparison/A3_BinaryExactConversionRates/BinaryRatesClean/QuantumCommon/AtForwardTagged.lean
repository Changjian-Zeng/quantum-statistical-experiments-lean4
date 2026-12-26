import QuantumCommon.AtForwardSpectrum
import QuantumCommon.AtLaw

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 2400000

variable {I H D : Type} [Fintype I] [Fintype H] [Fintype D]
  [DecidableEq I] [DecidableEq H] [DecidableEq D] [Nonempty D]

/-- A finite family of spectral-angle data gives a physical forward channel
    with the true multiplicity of each tag, including the private completion. -/
theorem atForward_tagged (Z s : Fin 2 → Sq I) (z : Fin 2 → H → ℂ)
    (P : Fin 2 → D → Sq I) (E : D → Sq I) (v : Fin 2 → D → ℝ) (c : D → ℝ) (t : ℝ)
    (hZ : ∀ i, IsQuantumState (Z i))
    (hs : ∀ i, (s i).IsHermitian) (hd : ∀ i, s i * s i = s i)
    (hsZ : ∀ i, s i * Z i = Z i) (hz : ∀ i, star (z i) ⬝ᵥ z i = 1)
    (hz01 : star (z 0) ⬝ᵥ z 1 = (t:ℂ))
    (ha : ∀ g, AtAngle (P 0 g) (P 1 g) (E g) (c g))
    (hP : ∀ i g, P i g ≤ s i)
    (hv : ∀ i g, P i g * Z i = (v i g:ℂ) • P i g)
    (hpart : s 0*s 1 = ∑ g, (c g:ℂ) • atAngleU (E g) (P 1 g) (c g))
    (hc : ∀ g, t * Fintype.card D * c g ∈ Set.Icc (0:ℝ) 1) :
    (∀ i g, (E g).trace.re * v i g ∈ Set.Icc (0:ℝ) 1) ∧
    Exact (fun i => vecProj (z i) ⊗ₖ Z i)
      (atTagged (fun g => t * Fintype.card D * c g)
        (fun i g => (E g).trace.re * v i g / Fintype.card D)) := by
  let r := fun g => t * Fintype.card D * c g
  let p := fun i g => (E g).trace.re * v i g / Fintype.card D
  let e := fun i g => atVec (atOverlap r) i (some g)
  have hm := atForward_mass hZ ha hv
  have ht : ∀ i, ∑ g, p i g ≤ 1 := fun i => atMass (fun g => (hm i g).2)
  have hp : ∀ i g, 0 ≤ p i g := fun i g => div_nonneg (hm i g).1 (Nat.cast_nonneg _)
  have hr := atOverlap_bounds hc
  refine ⟨hm, atForward_angle Z s z e (atForwardOps (P 1) E c) (atTagged r p) t c
    hZ (atTagged_state hc hp ht) hs hd hsZ hz ?_ (atForward_threshold ha hP) hz01 ?_ ?_ ?_⟩
  · intro i g
    unfold e
    rw [atFrame_dot _ (fun x => (hr x).1) (fun x => (hr x).2), ite_eq_left rfl, ite_eq_left rfl]
  · intro g
    unfold e
    rw [atFrame_dot _ (fun x => (hr x).1) (fun x => (hr x).2), ite_eq_left rfl,
      ite_eq_right (by decide)]
    rfl
  · simpa only [atForward_cross ha] using hpart
  · intro i
    refine le_trans (le_of_eq ?_) (atTagged_weak r p ht i)
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [atForward_trace ha hv i g]
    unfold p e
    rw [Complex.ofReal_div, Complex.ofReal_natCast, div_eq_mul_inv, mul_comm]

end QuantumCommon
