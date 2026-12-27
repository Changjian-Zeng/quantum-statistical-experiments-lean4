import NcRepSmall
import NcRepEquation
import NcFloorHermitian

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.Operator
variable {U Q : Type} [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q]

variable {m : ℕ} {D R S T : Type} [Fintype D] [Fintype R] [DecidableEq R]
    [Fintype S] [Fintype T] [DecidableEq T] {P : Matrix T T ℝ}

theorem layer_channel (Q : Type) [Fintype Q] [DecidableEq Q] (u : U) {γ a : ℝ}
    (hg : 0 < γ) (hg' : γ ≤ 1/2) (hm : 16 ≤ a*m) (hr : -Real.log (1-γ) ≤ a/8)
    (hd : ‖P - 1‖ ≤ Real.exp (-a*m)) (p : T → S → ℝ)
    (hp : ∀ i, (∑ j, P i j) + ∑ k, p i k = 1) (h₀ : ∀ i j, 0 ≤ p i j)
    (A : T → S → Super m U R Unit) (ha : ∀ i j, QCert.channel (ActionMap (A i j)))
    (hf : ∀ i j, 0 < p i j →
      Nu (FloorRate (U ⊕ Q) γ) (A i j) ≤ Real.exp (a*m/4)) (t : T) :
    (1/2:ℝ) • choiOnPairs (ActionMap (FloorSuper m U Q R γ)) ≤
      choiOnPairs (ActionMap (FloorMix Q u γ (P⁻¹ t) p A)) ∧
    QCert.channel (ActionMap (FloorMix Q u γ (P⁻¹ t) p A)) ∧
    ∃ L : CPTPMap (Space m (U ⊕ Q) R) (Space m (U ⊕ Q) Unit), ∀ X,
      ActionMap (FloorMix Q u γ (P⁻¹ t) p A) X =
        (1/2:ℝ) • ActionMap (FloorSuper m U Q R γ) X + (1/2:ℝ) • L.apply X := by
  have hs := (rep_small hg' hr hm).1
  obtain ⟨hu,hi,hb⟩ := rep_inverse hd (by linarith)
  have ht := row_trace Q u γ hu p hp A (fun i j => (ha i j).1.2) t
  exact floor_mix_cp Q u γ _ p A hg hg' ha ht hm hr
    ((rep_deviation _ _).trans hi) ((rep_row_le _ _).trans hb)
    (rep_weights hd hs p hp).2.2.1 h₀ hf

end NoncommutingTargetRates
