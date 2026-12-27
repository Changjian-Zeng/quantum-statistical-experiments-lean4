import OrbitMemoryUpper
import FcbJoint.JointDelivery
import LieMemoryRecurrence
import PulseChart
import TestedBound

noncomputable section
namespace LieMemory
open BlockDiagMemory
variable {d h : ℕ} {X : Fin h → Space d}

theorem uniform_memory (hf : ∀ i, IsFaithfulState (X i)) (a : Fin h) :
    ∃ t : ℕ, 0 < t ∧ ∀ (aux : Bool) (n m : ℕ), m ≤ n →
      1 ≤ cost aux X n m ∧ cost aux X n m ≤ t^exponent X a * (m+1)^exponent X a ∧
      (exponent X a = 0 → cost aux X n m = 1) := by
  obtain ⟨t,ht,upper⟩ := memory_upper hf a
  exact ⟨t,ht,fun aux n m hmn =>
    ⟨(optimal aux hf hmn).1,upper aux n m hmn,fun hzero => zero_cost_one hf a hzero aux hmn⟩⟩

end LieMemory
