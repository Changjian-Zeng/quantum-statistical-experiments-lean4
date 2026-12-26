import GramOps
import GramExists

noncomputable section
namespace RayForms
open Matrix JointGrid CongruentForms QCert
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 550000

variable {L : Type} [Fintype L] {c : L → ℝ} {g : Packet L → ℝ}
    {X Y : Packet L}

theorem le_envelope_mul {A : Sq X.D} (ha : A.PosSemidef) {b z : ℝ} (hb : 0 ≤ b)
    (e : ∀ a, Decomp c g X A a → z ≤ a*b) : z ≤ envelope c g X A * b := by
  obtain ⟨a,p⟩ := decomp_exists c g X ha
  rcases hb.eq_or_lt with rfl|pos
  · simpa only [mul_zero] using e a p
  apply (div_le_iff₀ pos).mp
  exact le_csInf (s := {u | Decomp c g X A u}) ⟨a,p⟩ fun u q => (div_le_iff₀ pos).mpr (e u q)

theorem envelope_prod (h : Ordinary c g) {A : Sq X.D} {B : Sq Y.D}
    (ha : A.PosSemidef) (hb : B.PosSemidef) :
    envelope c g (X.prod Y) (A ⊗ₖ B) ≤ envelope c g X A * envelope c g Y B := by
  have na : 0 ≤ envelope c g X A :=
    le_csInf (s := {u | Decomp c g X A u}) (decomp_exists c g X ha)
      fun _ p => Bound.nonneg h (Decomp.bound p)
  rw [mul_comm]
  apply le_envelope_mul hb na
  intro b q
  rw [mul_comm]
  exact le_envelope_mul ha (q.bound.nonneg h) fun _ p => (p.prod h q).upper h

end RayForms
#print axioms RayForms.le_envelope_mul
#print axioms RayForms.envelope_prod
