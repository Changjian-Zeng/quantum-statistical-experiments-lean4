import BothConclusion

noncomputable section
namespace SlopeForms
open Matrix QuantumCommon QCert BlockDiagMemory JointGrid SingleSign CongruentForms
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 900000

variable {L I : Type} [Fintype I] [DecidableEq I] {Z : Fin 2 → Sq I}

def sample (u : WordFixed.Charts Z) (hz : ∀ i, IsQuantumState (Z i))
    (a : L → Fin 2) (s : L → ℝ) : Packet L where
  D := u.F
  val := fun i => CFC.sqrt (u.form (a i) (s i))
  hp := fun i => form_sqrt_pos (chart_definite u hz (a i) (s i))

theorem sample_trim (u : WordFixed.Charts Z) (hz : ∀ i, IsQuantumState (Z i))
    {k : ℕ} (hk : 2 ≤ k) (P : Slots k → Prop) :
    sample u hz (fun i : {l // P l} => i.val.1) (selected (powerAt k) P) =
      trim P (chartPacket u hz hk) := rfl

variable (u : WordFixed.Charts Z) (hz : ∀ i, IsQuantumState (Z i))
    (a : L → Fin 2) (s : L → ℝ)

theorem sample_plus (i : L) :
    (plusInput (sample u hz a s)).val i = (u.form (a i) (s i))⁻¹ := by
  exact congrArg (fun A : Sq u.F => A⁻¹) (form_root_gram (chart_definite u hz (a i) (s i)))

theorem sample_minus_base (b : L) :
    (minusInput b (sample u hz a s)).val b = u.form (a b) (s b) := by
  refine (minus_base b (fun j => CFC.sqrt (u.form (a j) (s j)))).trans ?_
  rw [sq]
  exact CFC.sqrt_mul_sqrt_self _ (chart_definite u hz (a b) (s b)).posSemidef.nonneg

theorem sample_minus_other (b : L) {i : L} (hi : i ≠ b) :
    (minusInput b (sample u hz a s)).val i =
      CFC.sqrt (u.form (a b) (s b)) * (u.form (a i) (s i))⁻¹ *
        CFC.sqrt (u.form (a b) (s b)) := by
  refine (minus_other b (fun j => CFC.sqrt (u.form (a j) (s j))) hi).trans ?_
  rw [sq, CFC.sqrt_mul_sqrt_self _ (chart_definite u hz (a i) (s i)).posSemidef.nonneg]

end SlopeForms

#print axioms SlopeForms.sample
#print axioms SlopeForms.sample_trim
#print axioms SlopeForms.sample_plus
#print axioms SlopeForms.sample_minus_base
#print axioms SlopeForms.sample_minus_other
