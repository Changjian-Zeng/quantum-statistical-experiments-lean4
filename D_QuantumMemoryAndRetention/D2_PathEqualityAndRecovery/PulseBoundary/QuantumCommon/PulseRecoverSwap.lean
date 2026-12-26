import QuantumCommon.PulseRecoverMap

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable (G : StarSubalgebra ℂ (Matrix ι ι ℂ × Matrix κ κ ℂ))
  {ρ : Matrix ι ι ℂ} {σ : Matrix κ κ ℂ}


def pulseSwap : StarSubalgebra ℂ (Matrix κ κ ℂ × Matrix ι ι ℂ) where
  carrier := {V | V.swap ∈ G}
  zero_mem' := G.zero_mem
  one_mem' := G.one_mem
  add_mem' := fun h k => G.add_mem h k
  mul_mem' := fun h k => G.mul_mem h k
  star_mem' := fun h => G.star_mem' h
  algebraMap_mem' := fun c => G.algebraMap_mem c

end QuantumCommon
