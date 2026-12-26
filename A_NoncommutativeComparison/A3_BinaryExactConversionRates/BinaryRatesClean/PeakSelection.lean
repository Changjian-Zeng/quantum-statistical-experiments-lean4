import PeakControl
import LimitPeak
import PeakInterval

noncomputable section
namespace CircleLimits
open Matrix Real QCert QuantumCommon BlockDiagMemory JointGrid SingleSign CongruentForms
open TraceStates PeakForms ExteriorPowers
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {L D E : Type} {I : Type*} {p : I → L → ℝ} {h : I → ℝ} {w : L → ℝ}
variable {a b r t : ℝ}

variable {X Y : Packet L} {c : L → ℝ} {g : Packet L → ℝ}
variable {N M : I → ∀ W : Packet L, Sq W.D}

open Filter Topology
variable [Fintype L]

theorem pure_of_peak (r : Ordinary c g) (m : ∀ i, Compatible (M i))
    (bound : ∀ X : Packet L, Nonempty X.D →
      ∃ K : ℝ, ∀ i, topValue (M i) 1 X • (M i X)⁻¹ ≤ K • (1 : Sq X.D))
    (p : CommonPeak c g M) : PureTest c g M := by
  intro X Y hx hy
  obtain ⟨K,k⟩ := bound X hx
  let u (n : ℕ) : ℝ := 1 + 1 / ((n : ℝ) + 1)
  have u1 (n : ℕ) : 1 < u n := lt_add_of_pos_right _ (by positivity)
  choose i t using fun n => p X Y hx hy _ (u1 n)
  choose y unit eig using fun n => peak_vector (M := M (i n)) X ((m (i n)).pos X)
  obtain ⟨x,v,vx,s,h⟩ := unit_subseq y unit
  have a := (ordinary_top r).pos X hx
  have b := (ordinary_top r).pos Y hy
  have pos (j : I) : 0 < pureValue (M j X) (M j Y) x := by
    rw [pure_value ((m j).pos X)]
    exact div_pos (mul_pos (inverse_pos ((m j).pos X) vx)
      (lt_of_lt_of_le ((compatible_top (m j)).pos Y hy) (trace_peak (m j) Y)))
      (Nat.cast_pos.mpr Fintype.card_pos)
  obtain ⟨z,q,l⟩ := limit_peak (K := K) (div_pos a b) pos s h (fun n => i (v n))
    (fun n => peak_control (m _) a b (one_pos.trans (u1 _)) (t _) (k _) vx (unit _) (eig _))
  exact ⟨x,z,vx,q,l⟩

theorem peak_iff_pure (r : Ordinary c g) (m : ∀ i, Compatible (M i))
    (u : ∀ i, UpperLaw c (N i))
    (cj : ∀ i X, N i (conjInput X) = (M i X).map star)
    (iv : ∀ i X, N i (invInput X) = (M i X)⁻¹) :
    CommonPeak c g M ↔ PureTest c g M :=
  ⟨pure_of_peak r m (fun X _ => peak_interval r.nonneg r.degree m u cj iv X),
    fun b => (peak_iff_dimension r m).mpr (dimension_of_pure r m b)⟩

end CircleLimits
#print axioms CircleLimits.pure_of_peak
#print axioms CircleLimits.peak_iff_pure
