import QuantumCommon.PulseRecoverBlocks
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable (G : StarSubalgebra ℂ (Matrix ι ι ℂ × Matrix κ κ ℂ))

private theorem pulse_lift_one (i j : ι) :
    ∃ U ∈ G, U.2 = pulseBlock (1 : Matrix (ι × κ) (ι × κ) ℂ) i j := by
  by_cases h : i = j
  · refine ⟨1,G.one_mem,?_⟩
    ext a b
    simp [pulseBlock,Matrix.one_apply,h]
  · refine ⟨0,G.zero_mem,?_⟩
    ext a b
    simp [pulseBlock,h]

def pulseLift : Subalgebra ℂ (Matrix (ι × κ) (ι × κ) ℂ) where
  carrier := {P | ∀ i j, ∃ U ∈ G, U.2 = pulseBlock P i j}
  zero_mem' := fun _ _ => ⟨0,G.zero_mem,rfl⟩
  one_mem' := pulse_lift_one G
  add_mem' := by
    intro P Q hp hq i j
    obtain ⟨U,hu,hu'⟩ := hp i j
    obtain ⟨V,hv,hv'⟩ := hq i j
    exact ⟨U+V,G.add_mem hu hv,congrArg₂ (· + ·) hu' hv'⟩
  mul_mem' := by
    intro P Q hp hq i j
    choose U hu hu' using hp i
    choose V hv hv' using fun k => hq k j
    refine ⟨∑ k, U k * V k, G.toSubalgebra.sum_mem (fun k _ => G.mul_mem (hu k) (hv k)), ?_⟩
    simp [Prod.snd_sum,pulse_block_mul,hu',hv']
  algebraMap_mem' := by
    intro c i j
    obtain ⟨U,hu,hu'⟩ := pulse_lift_one G i j
    rw [Algebra.algebraMap_eq_smul_one]
    exact ⟨c • U,G.smul_mem hu c,congrArg (c • ·) hu'⟩

end QuantumCommon
