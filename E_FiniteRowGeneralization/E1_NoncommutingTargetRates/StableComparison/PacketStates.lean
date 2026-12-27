import PacketSystems
import LetterRows

noncomputable section
namespace PacketSystems
open Matrix QCert BlockDiagMemory JointGrid QuantumCommon
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1700000
variable {L : Type}

abbrev States (L : Type) := {P : Input L // ∀ i, (P.val.val i).trace = 1}

def mass (X : States L) := state X.val

def pair (X Y : States L) : States L := ⟨PacketSystems.join X.val Y.val,fun i => by
  change (X.val.val.val i ⊗ₖ Y.val.val.val i).trace = 1
  rw [trace_kronecker,X.property,Y.property,one_mul]⟩

def pureUnit (L : Type) : States L := ⟨atom L,fun i => by
  change Matrix.trace (1 : Sq Unit) = 1
  simp⟩

def many (X : States L) (n : ℕ) : States L := ⟨power X.val n,fun i => by
  change (tensorPowerMat (X.val.val.val i) n).trace = 1
  rw [tensorPowerMat_trace,X.property,one_pow]⟩

theorem mass_many (X : States L) (n : ℕ) : mass (many X n) = mass X ^ n := state_power X.val n

theorem states_faithful (X : States L) (i : L) : IsFaithfulState (X.val.val.val i) :=
  ⟨X.val.val.hp i,X.property i⟩

theorem states_valid (X : States L) (i : L) : IsQuantumState (X.val.val.val i) :=
  (states_faithful X i).isQuantumState

theorem mass_floor (X : States L) : reaches 1 (mass X) := by
  obtain ⟨F,hF⟩ := constant_state_channel X.val.val.D (1 : Sq Unit)
    ⟨Matrix.PosSemidef.one,by simp⟩
  apply (reaches_state (atom L) X.val).mpr
  refine ⟨F,fun i => ?_⟩
  exact (hF (X.val.val.val i)).trans (by rw [X.property,one_smul];rfl)

theorem mass_cover [Fintype L] (X : States L) (hi : Function.Injective X.val.val.val)
    (Y : States L) : ∃ n : ℕ, reaches (mass Y) (mass X ^ n) := by
  let : Nonempty Y.val.val.D := Y.val.property
  obtain ⟨n,_,p⟩ := faithful_preparation (states_valid X) (states_faithful Y)
    (fun i j h => congrArg _ (hi h))
  refine ⟨n,?_⟩
  rw [← mass_many]
  exact (reaches_state Y.val (many X n).val).mpr p

structure Stable (X : States L) (f : States L → ℝ) : Prop where
  unit : f X = 1
  pos : ∀ Y, 0 ≤ f Y
  mono : ∀ A B, reaches (mass A) (mass B) → f A ≤ f B
  prod : ∀ A B, f (pair A B) = f A + f B
  bound : ∀ A B Y Z, ∀ C D : System L, mass Y = C * mass A + D → mass Z = C * mass B + D →
    f A ≤ f B → f Y ≤ f Z ∧ f Z - f Y ≤ f B - f A

variable {X : States L} {f : States L → ℝ}

theorem Stable.congr (hf : Stable X f) {A B : States L} (e : mass A = mass B) :
    f A = f B := by
  have r := (reaches_law L).refl
  exact le_antisymm (hf.mono A B (e.symm ▸ r (mass A))) (hf.mono B A (by rw [e];exact r _))

theorem Stable.many_value (hf : Stable X f) (A : States L) (n : ℕ) :
    f (many A n) = n * f A := by
  induction n with
  | zero =>
    have h := hf.congr (A := pair (many A 0) (many A 0)) (B := many A 0)
      (by change mass (many A 0) * mass (many A 0) = _; rw [mass_many,pow_zero,mul_one])
    rw [hf.prod] at h
    push_cast
    linarith
  | succ n ih =>
    have h := hf.congr (A := many A (n+1)) (B := pair (many A n) A)
      (by change _ = mass (many A n) * mass A; rw [mass_many,mass_many,pow_succ])
    rw [h,hf.prod,ih]
    push_cast
    ring
end PacketSystems
