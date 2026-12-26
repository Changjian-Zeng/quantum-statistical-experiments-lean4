import GramLinear
import GramTensor
import SignedTensor
import GramPositive

noncomputable section
namespace RayForms
open Matrix JointGrid CongruentForms QCert
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1500000

variable {L J : Type} [Fintype L] [Fintype J] {c : L → ℝ} {g : Packet L → ℝ}
    {X Y : Packet L} [Nonempty X.D] [Nonempty Y.D] {T B : Sq X.D}
    {E : J → Sq Y.D} {σ t : J → ℝ} {x : ℝ}

theorem signed_estimate (h : Ordinary c g) (p : T.PosSemidef)
    (e : ∀ i, (E i).PosSemidef) (ht : ∀ i, 0 < t i) (hs : (∑ i, σ i • E i) = 1)
    (hr : ((1 : Sq Y.D) - ∑ i, t i • E i).PosSemidef)
    (hx : (T + x • B).PosDef) (hi : ∀ i, (T + (σ i * x / t i) • B).PosSemidef) :
    envelope c g X (T + x • B) * symRadius c g Y ≤
      (∑ i, t i * (envelope c g X (T + (σ i * x / t i) • B) * envelope c g Y (E i))) +
      envelope c g X T * envelope c g Y ((1 : Sq Y.D) - ∑ i, t i • E i) := by
  let A : J → Sq (X.prod Y).D := fun i => t i • ((T + (σ i * x / t i) • B) ⊗ₖ E i)
  have ha (i : J) : (A i).PosSemidef := ((hi i).kronecker (e i)).smul (ht i).le
  rw [← envelope_tensor_one Y h hx, signed_tensor T B E σ t ht hs x]
  refine (envelope_add (X := X.prod Y) h (Matrix.posSemidef_sum Finset.univ fun i _ => ha i)
    (p.kronecker hr)).trans (add_le_add ?_ (envelope_prod h p hr))
  refine (envelope_sum h Finset.univ ha).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (envelope_le_scale (X := X.prod Y) h ((hi i).kronecker (e i)) (ht i)).trans ?_
  exact mul_le_mul_of_nonneg_left (envelope_prod h (hi i) (e i)) (ht i).le

end RayForms
#print axioms RayForms.signed_estimate