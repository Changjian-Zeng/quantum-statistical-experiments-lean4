import CtResetSupport

namespace CentralTargetRates
open Matrix QuantumCommon QCert BlockDiagMemory DirectionalCalibration Finset Filter Topology
open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {T J D : Type} [Fintype J] [DecidableEq J] [Fintype D]
    {Y : T → Sq J} {B : D → Sq J}

open scoped Classical

structure SlotPrep (Y : T → Sq J) (B : D → Sq J) (σ : Sq J) (γ ε p : ℝ)
    (z π : T → D → ℝ) (ρ : T → D → Sq J) (V : T → Sq J) : Prop where
  white : σ = WhiteState J
  small : 0 < ε ∧ ε ≤ 1/2
  mix : ∀ i, IsFaithfulState (mixedRows Y σ (1-ε) i)
  mass : ∀ i a, 0 < z i a
  total : ∀ i, ∑ a, z i a = 1
  loss : ∀ i, (∑ a, if B a * Y i = 0 then z i a else 0) ≤ ε
  nonneg : ∀ i a, 0 ≤ π i a
  sum : ∀ i, ∑ a, π i a = 1
  off : ∀ i a, B a * Y i = 0 → π i a = 0
  lower : ∀ i a, B a * Y i ≠ 0 → p ≤ π i a
  normed : ∀ i, ∃ s, 1-ε ≤ s ∧ s ≤ 1 ∧ ∀ a, B a * Y i ≠ 0 → z i a = s * π i a
  state : ∀ i a, IsQuantumState (ρ i a)
  fixed : ∀ i a, B a * ρ i a = ρ i a
  cut : ∀ i a, B a * mixedRows Y σ (1-ε) i * B a = (z i a : ℂ) • ρ i a
  split : ∀ i, mixedRows Y σ (1-ε) i = ∑ a, z i a • ρ i a
  valid : ∀ i, IsQuantumState (V i)
  support : ∀ i, LinearMap.range (V i).mulVecLin = LinearMap.range (Y i).mulVecLin
  formula : ∀ i, V i = ∑ a, π i a • LocalDepol γ (SlotWhite (B a)) (ρ i a)

variable {σ : Sq J} {γ ε p : ℝ} {z π : T → D → ℝ} {ρ : T → D → Sq J} {V : T → Sq J}

omit [Fintype J] [DecidableEq J] in
theorem tensor_mixture (q : D → ℝ) (R : D → Sq J) (k : ℕ) :
    tensorPowerMat (∑ a, q a • R a) k =
      ∑ u : Fin k → D, (∏ j, q (u j)) • SlotTensor (fun j => R (u j)) := by
  ext x y
  simp only [tensorPowerMat_apply,Matrix.sum_apply,Matrix.smul_apply,Matrix.of_apply,
    Complex.real_smul,Complex.ofReal_prod,Fintype.prod_sum,prod_mul_distrib]

theorem noisy_words (h : SlotPrep Y B σ γ ε p z π ρ V) (i : T) (k : ℕ) :
    tensorPowerMat (mixedRows Y σ (1-ε) i) k =
      ∑ u : Fin k → D, (∏ j, z i (u j)) • SlotTensor (fun j => ρ i (u j)) := by
  rw [h.split i,tensor_mixture]

theorem target_words (h : SlotPrep Y B σ γ ε p z π ρ V) (i : T) (k : ℕ) :
    tensorPowerMat (V i) k = ∑ u : Fin k → D, (∏ j, π i (u j)) •
      SlotTensor (fun j => LocalDepol γ (SlotWhite (B (u j))) (ρ i (u j))) := by
  rw [h.formula i,tensor_mixture]

end CentralTargetRates
