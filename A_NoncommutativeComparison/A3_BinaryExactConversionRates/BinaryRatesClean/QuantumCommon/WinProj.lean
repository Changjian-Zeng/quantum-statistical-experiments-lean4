import QuantumCommon.WinBase

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


structure WinProj {W : Type} [Fintype W] [DecidableEq W] (S : Sq W)
    (α : W → ℝ) (E : W → Sq W) : Prop where
  nonneg : ∀ i, 0 ≤ α i
  sum : ∑ i, E i = 1
  mul : ∀ i, S * E i = (α i : ℂ) • E i
  mul' : ∀ i, E i * S = (α i : ℂ) • E i
  psd : ∀ i, (E i).PosSemidef

def winLift {U I D : Type} (J : Matrix U I ℂ) (e : D → ℂ) : Matrix (U × D) I ℂ :=
  Matrix.of fun p i => J p.1 i * e p.2

def winRead {U : Type} [Fintype U] [DecidableEq U]
    (A : Sq U) (J : Matrix U Unit ℂ) (t : ℝ) : ℝ :=
  ((Jᴴ * (1 + (t:ℂ) • A)⁻¹ * J) () ()).re

structure winTbl {U V D : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    [Fintype D] (A : Sq U) (J : Matrix U Unit ℂ) (B : Sq V) (L : Matrix V Unit ℂ)
    (a w : D → ℝ) : Prop where
  pos : ∀ i, 0 < a i
  weight : ∀ i, 0 < w i
  test : ∀ v : ℝ, 0 < v → (∑ i, w i * winRead B L (v*a i)) ≤ ∑ i, w i * winRead A J (v*a i)
end QuantumCommon
