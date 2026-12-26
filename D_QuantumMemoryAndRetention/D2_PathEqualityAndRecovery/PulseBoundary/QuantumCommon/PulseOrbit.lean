import QuantumCommon.PulseReturnPair
import QuantumCommon.PulseJoint

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator Kronecker
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {U V B : ℝ → PulseSpace ι κ}
  {X : ℝ → Matrix ι ι ℂ} {Y : ℝ → Matrix κ κ ℂ}
  {G : StarSubalgebra ℂ (PulseSpace ι κ)}


theorem pulse_adjoint {Z : PulseSpace ι κ} (hz : star Z * Z = 1)
    (h : ∀ t, Z * (X t,Y t) * star Z ∈ pulseJoint X Y) :
    ∀ T ∈ pulseJoint X Y, Z * T * star Z ∈ pulseJoint X Y := by
  intro T ht
  have hi : Z * star Z = 1 := mul_eq_one_comm.mp hz
  unfold pulseJoint at ht
  induction ht using StarAlgebra.adjoin_induction with
  | mem _ he => obtain ⟨t,rfl⟩ := he;exact h t
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one,smul_mul_assoc,hi]
    exact (pulseJoint X Y).smul_mem (one_mem _) _
  | add A B _ _ ha hb =>
    rw [mul_add,add_mul]
    exact add_mem ha hb
  | mul A B _ _ ha hb =>
    have hh := mul_mem ha hb
    rw [mul_assoc (Z*A),← mul_assoc (star Z),← mul_assoc (star Z),hz,one_mul,
      ← mul_assoc,mul_assoc Z A] at hh
    exact hh
  | star A _ ha =>
    have hh := star_mem ha
    rw [star_mul,star_mul,star_star] at hh
    rwa [mul_assoc]

theorem pulse_invariant
    (hU : ∀ s t, U (s+t)=U s*U t) (hV : ∀ s t, V (s+t)=V s*V t)
    (hu : ∀ s, star (U s)*U s=1) (hv : ∀ s, star (V s)*V s=1)
    (hb : B 0=1) (hx : ∀ t, (X t,Y t) = U t * B t * V t)
    (hm : ∀ s t, U s*B t*V s ∈ pulseJoint X Y) :
    ∀ s, ∀ T ∈ pulseJoint X Y, U s * T * star (U s) ∈ pulseJoint X Y := by
  intro s
  apply pulse_adjoint (hu s)
  intro t
  have h₁ := hm (s+t) t
  have h₂ : star (U s * B 0 * V s) ∈ pulseJoint X Y := star_mem (hm s 0)
  have hv' : V s * star (V s) = 1 := mul_eq_one_comm.mp (hv s)
  have hh := mul_mem h₁ h₂
  rw [hU,hV,show V s * V t = V t * V s by rw [← hV,← hV,add_comm],hb,mul_one,
    star_mul,← mul_assoc, mul_assoc _ (V t * V s),mul_assoc (V t),hv',mul_one] at hh
  rw [hx]
  simpa only [mul_assoc] using hh

end QuantumCommon
