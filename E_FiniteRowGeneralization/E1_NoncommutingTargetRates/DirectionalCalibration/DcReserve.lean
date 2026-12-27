import RowLists
import QuantumCommon.MaskPrepareBase
import QuantumCommon.TensorRange
import QuantumErasure.Readout

namespace DirectionalCalibration
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder

variable {T I J D : Type} [Fintype T] [Fintype I] [DecidableEq I]
  [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J]

theorem reserve_letters (X : T → Sq I) (hx : ∀ i, IsQuantumState (X i))
    (A : T → Set D) (hc : ∀ U V, Crosses X U V → ∃ a, ∀ i ∈ U ∪ V, a ∈ A i) :
    ∃ b : ℕ, 0 < b ∧ ∃ p : T → D → ℂ,
      Exact (fun i => tensorPowerMat (X i) b) (fun i => diagonal (p i)) ∧
      (∀ i a, 0 ≤ p i a) ∧ (∀ i, ∑ a, p i a = 1) ∧ ∀ i a, a ∉ A i → p i a = 0 := by
  classical
  have h : ∀ L : RowLists.Family X, ∃ a, ∀ i ∈ L.val, a ∈ A i := by
    intro L
    obtain ⟨U,V,hu,he⟩ := L.property.1
    rw [he]
    exact hc U V hu
  choose f hf using h
  obtain ⟨b,hb,P,⟨Φ,hΦ⟩,_,hs⟩ := RowLists.report X hx
  let R i := tensorPowerMat (X i) b
  obtain ⟨F,hF,hS,hR⟩ := QuantumErasure.effects_of_channel Φ
  let E a := ∑ L, if f L = a then F L else 0
  have he (a : D) : (E a).PosSemidef := by
    apply Matrix.posSemidef_sum
    intro L _
    split
    · exact hF L
    · exact PosSemidef.zero
  have ht : ∑ a, E a = 1 := by
    unfold E
    rw [Finset.sum_comm]
    simpa using hS
  obtain ⟨Ψ,hΨ⟩ := QuantumErasure.channel_of_effects E he ht
  let p (i : T) a := (E a * R i).trace
  have heq (i : T) : Ψ.apply (R i) = diagonal (p i) := hΨ _
  have hr (i) : IsQuantumState (R i) := tensorPowerMat_isQuantumState (hx i) b
  refine ⟨b,hb,p,⟨Ψ,heq⟩,?_,?_,?_⟩
  · intro i
    have hp := Ψ.apply_posSemidef (hr i).1
    rw [heq] at hp
    exact posSemidef_diagonal_iff.mp hp
  · intro i
    have ht := Ψ.apply_trace (R i)
    rwa [heq,trace_diagonal,(hr i).2] at ht
  · intro i a ha
    unfold p E
    rw [Matrix.sum_mul,Matrix.trace_sum]
    refine Finset.sum_eq_zero fun L _ => ?_
    split
    · rename_i he'
      unfold R
      rw [hR,hΦ]
      exact hs i L (fun hi => ha (he' ▸ hf L i hi))
    · simp

theorem reserve_states (X : T → Sq I) (hx : ∀ i, IsQuantumState (X i))
    (A : T → Set D) (hc : ∀ U V, Crosses X U V → ∃ a, ∀ i ∈ U ∪ V, a ∈ A i)
    (Y : T → Sq J) (τ : D → Sq J) (ht : ∀ a, IsQuantumState (τ a))
    (hs : ∀ i a, a ∈ A i → LinearMap.range (τ a).mulVecLin ≤ LinearMap.range (Y i).mulVecLin) :
    ∃ b : ℕ, 0 < b ∧ ∃ p : T → D → ℂ,
      Exact (fun i => tensorPowerMat (X i) b) (fun i => diagonal (p i)) ∧
      (∀ i a, 0 ≤ p i a) ∧ (∀ i, ∑ a, p i a = 1) ∧ (∀ i a, a ∉ A i → p i a = 0) ∧
      ∀ k : ℕ, let Z := fun i => ∑ a, p i a • tensorPowerMat (τ a) k
        Exact (fun i => tensorPowerMat (X i) b) Z ∧
        (∀ i, IsQuantumState (Z i)) ∧
        ∀ i, LinearMap.range (Z i).mulVecLin ≤
          LinearMap.range (tensorPowerMat (Y i) k).mulVecLin := by
  obtain ⟨b,hb,p,he,hp,hq,hr⟩ := reserve_letters X hx A hc
  refine ⟨b,hb,p,he,hp,hq,hr,?_⟩
  intro k Z
  have ht' : Exact (fun i => diagonal (p i)) Z :=
    (diagonal_exact_iff _ _).mpr ⟨fun a => tensorPowerMat (τ a) k,
      fun a => tensorPowerMat_isQuantumState (ht a) k,fun _ => rfl⟩
  have h := exact_trans he ht'
  refine ⟨h,?_,?_⟩
  · obtain ⟨Φ,hΦ⟩ := h
    intro i
    have hst := tensorPowerMat_isQuantumState (hx i) b
    rw [← hΦ]
    exact ⟨Φ.apply_posSemidef hst.1,(Φ.apply_trace _).trans hst.2⟩
  · rintro i _ ⟨v,rfl⟩
    unfold Z
    rw [Matrix.mulVecLin_apply,Matrix.sum_mulVec]
    refine Submodule.sum_mem _ fun a _ => ?_
    by_cases ha : a ∈ A i
    · rw [Matrix.smul_mulVec]
      exact Submodule.smul_mem _ _ (tensor_range_mono (hs i a ha) k ⟨v,rfl⟩)
    · simp [hr i a ha]

end DirectionalCalibration
