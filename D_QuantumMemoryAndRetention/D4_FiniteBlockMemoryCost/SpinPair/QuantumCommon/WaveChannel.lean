import QuantumCommon.Core

/-! Matrix sums for a family of branches and a family of input vectors. -/
noncomputable section
namespace QuantumCommon
open Matrix

def waveChannel {F G J : Type} [Fintype G] [Fintype J] (K : J → Matrix F G ℂ)
    (X : Matrix G G ℂ) : Matrix F F ℂ :=
  ∑ j, K j * X * (K j)ᴴ

def waveFrame {G I : Type} [Fintype I] (x : I → G → ℂ) : Matrix G G ℂ :=
  ∑ i, vecMulVec (x i) (star (x i))

end QuantumCommon
