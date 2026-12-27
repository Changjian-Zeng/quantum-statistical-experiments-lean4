import LiftTrace

noncomputable section
namespace PacketSystems.Lift
open Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker Classical
set_option maxHeartbeats 2500000
variable {T : Type} {X : States T}


def rep (A : System T) : States T := Classical.choose (normal_record A)

theorem rep_record (A : System T) : inverse A * A = mass (rep A) :=
  Classical.choose_spec (normal_record A)

theorem rescale (A : System T) : density A * mass (rep A) = A := by
  rw [← rep_record,← mul_assoc,mul_comm (density A),inverse_density,one_mul]

def score (f : States T → ℝ) (A : System T) := f (rep A)

variable {f : States T → ℝ} (hf : Stable X f)
include hf

theorem score_record (A : States T) : score f (mass A) = f A := by
  apply hf.congr
  rw [← rep_record,inverse_one (total_lift A),one_mul]

theorem score_mono {A B : System T} (h : reaches A B) : score f A ≤ score f B := by
  apply hf.mono
  rw [← rep_record,← rep_record,inverse_eq (reaches_total h),mul_comm _ A,mul_comm _ B]
  exact (reaches_law T).mul h _

theorem score_prod (A B : System T) : score f (A*B) = score f A + score f B := by
  unfold score
  rw [← hf.prod]
  apply hf.congr
  change mass (rep (A*B)) = mass (rep A) * mass (rep B)
  rw [← rep_record,← rep_record,← rep_record,inverse_prod,mul_mul_mul_comm]

theorem score_one : score f (1 : System T) = 0 := by
  have h := score_prod hf 1 1
  rw [one_mul] at h
  linarith

theorem ray_zero (s : T → ℝ) (hp : ∀ i, 0 < s i) :
    score f (state (ray s hp)) = 0 := by
  let A := state (ray s hp)
  have ha : density A = A := ray_eq (total_ray s hp)
  have e : mass (rep A) = 1 := by
    rw [← rep_record]
    simpa only [ha] using inverse_density A
  rw [← score_one hf]
  change score f A = _
  rw [← e,score_record hf]
  rfl

theorem score_power (A : System T) (n : ℕ) :
    score f (A^n) = n * score f A := by
  induction n with
  | zero => rw [pow_zero,score_one hf,Nat.cast_zero,zero_mul]
  | succ n ih =>
    rw [pow_succ,score_prod hf,ih]
    push_cast
    ring

end PacketSystems.Lift
