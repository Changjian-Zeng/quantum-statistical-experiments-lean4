import QuantumCommon.LossEnd
import QuantumCommon.OrderLossBasis
import QuantumCommon.CarryTrace

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

def shortPair (X : Fin 2 → Matrix (Fin d) (Fin d) ℂ)
    (A : Fin 2 → Matrix (Fin r) (Fin r) ℂ) : Prop :=
  (∀ i, (A i).PosDef) ∧ ∃ J : Matrix (Fin d) (Fin r) ℂ,
    Jᴴ * J = 1 ∧
    (∀ x, (∃ u, J *ᵥ u = x) ↔ ∀ i, ∃ z, X i *ᵥ z = x) ∧
    ∀ i (M : Matrix (Fin r) (Fin r) ℂ), J * M * Jᴴ ≤ X i ↔ M ≤ A i

theorem short_pair_of_solution
    {X : Fin 2 → Matrix (Fin d) (Fin d) ℂ} (hx : ∀ i, (X i).PosSemidef)
    {J : Matrix (Fin d) (Fin r) ℂ} {F : Fin 2 → Matrix (Fin d) (Fin r) ℂ}
    (hj : Jᴴ * J = 1) (hf : ∀ i, X i * F i = J)
    (hw : ∀ x, (∀ i, ∃ z, X i *ᵥ z = x) → J *ᵥ (Jᴴ *ᵥ x) = x) :
    shortPair X (fun i => (Jᴴ * F i)⁻¹) :=
  ⟨fun i => (layer_solution_pd (hx i) (hf i) (loss_isometry_inj hj)).inv,
    J,hj,common_support_range_iff hf hw,
    fun i _ => shorted_order_iff (hx i) (hf i) (loss_isometry_inj hj)⟩

variable {e s n m : ℕ} [NeZero e] [NeZero a]
    {X : Fin 2 → Matrix (Fin d) (Fin d) ℂ}
    {Y : Fin 2 → Matrix (Fin e) (Fin e) ℂ}
    {D : Fin 2 → Matrix (Fin a) (Fin a) ℂ}

theorem shared_factor_trace
    {A : Fin 2 → Matrix (Fin r) (Fin r) ℂ} {B : Fin 2 → Matrix (Fin s) (Fin s) ℂ}
    (ha : ∀ i, (A i).PosDef) (hb : ∀ i, (B i).PosDef)
    (h : sharedFactor k n m A B) (i : Fin 2) :
    (A i).trace.re ^ n ≤ (B i).trace.re ^ m := by
  obtain ⟨b,hb',W,hw,Ψ,_,hh⟩ := h
  let _ : NeZero b := ⟨hb'.ne'⟩
  exact carry_trace Ψ (ha i).posSemidef (hb i).posSemidef (hw i) (hh i)

theorem memory_short_pair
    (hx : ∀ i, (X i).PosSemidef) (hy : ∀ i, (Y i).PosSemidef)
    (hd : ∀ i, (D i).PosSemidef) (hn : D 0 * D 1 ≠ 0)
    (hc : ∃ x, x ≠ 0 ∧ ∀ i, ∃ z, X i *ᵥ z = x)
    (ht : ∃ y, y ≠ 0 ∧ ∀ i, ∃ z, Y i *ᵥ z = y)
    (h : ViaMemory k (fun i => tensorPowerMat (X i) n ⊗ₖ D i)
      (fun i => tensorPowerMat (Y i) m ⊗ₖ D i)) :
    ∃ r s : ℕ, 0 < r ∧ 0 < s ∧
      ∃ (A : Fin 2 → Matrix (Fin r) (Fin r) ℂ)
        (B : Fin 2 → Matrix (Fin s) (Fin s) ℂ),
      shortPair X A ∧ shortPair Y B ∧ sharedFactor k n m A B ∧
      ∀ i, (A i).trace.re ^ n ≤ (B i).trace.re ^ m := by
  obtain ⟨r,hr,J,F,hj,hf,hw⟩ := common_support_basis hc
  obtain ⟨s,hs,L,G,hl,hg,hu⟩ := common_support_basis ht
  let _ : NeZero r := ⟨hr.ne'⟩
  have ha := short_pair_of_solution hx hj hf hw
  have hb := short_pair_of_solution hy hl hg hu
  have hc' := memory_short_transfer hx hy hd hn hj hf hw hl hg hu h
  exact ⟨r,s,hr,hs,_,_,ha,hb,hc',shared_factor_trace ha.1 hb.1 hc'⟩

end QuantumCommon
