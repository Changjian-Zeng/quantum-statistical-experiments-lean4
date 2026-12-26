import Tensor

noncomputable section
namespace QuantumCommon
open QCert
variable {I : Type}

def wordWeight (p : I → ℝ) : (n : ℕ) → IxPow I n → ℝ :=
  Nat.rec (motive := fun n => IxPow I n → ℝ) (fun _ : Unit => 1)
    (fun _ w x => p x.1 * w x.2)

def wordSum (f : I → ℝ) : (n : ℕ) → IxPow I n → ℝ :=
  Nat.rec (motive := fun n => IxPow I n → ℝ) (fun _ : Unit => 0)
    (fun _ w x => f x.1 + w x.2)

variable [Fintype I]

def pressure (p d : I → ℝ) (s : ℝ) : ℝ := ∑ i, p i * Real.exp (s * Real.log (d i))

def overlap (p d : I → ℝ) (n : ℕ) : ℝ :=
  ∑ i, wordWeight p n i * min 1 (wordWeight d n i)

end QuantumCommon
