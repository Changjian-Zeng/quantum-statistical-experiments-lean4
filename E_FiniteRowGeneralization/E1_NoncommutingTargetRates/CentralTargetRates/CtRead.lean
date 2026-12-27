import CtAtoms

namespace CentralTargetRates
open Matrix QuantumCommon QCert BlockDiagMemory Finset Filter Topology CatalystCenterPetz
open scoped MatrixOrder ComplexOrder ENNReal Kronecker
variable {T I J D : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : T → Sq I} {Y : T → Sq J}

open SymmetricCondition DirectionalCalibration

structure Slots (Y : T → Sq J) [Fintype D] (B : D → Sq J) : Prop where
  sum : (∑ a, B a) = 1
  adj : ∀ a, (B a)ᴴ = B a
  idem : ∀ a, B a * B a = B a
  orth : ∀ a b, a ≠ b → B a * B b = 0
  comm : ∀ a i, B a * Y i = Y i * B a
  split : ∀ i a, Ortho (LinearMap.range (Y i).mulVecLin) * B a = B a ∨
      Ortho (LinearMap.range (Y i).mulVecLin) * B a = 0
  ne : ∀ a, B a ≠ 0

theorem slots_exist [Fintype T] [Nonempty J] (hc : Central Y) :
    ∃ (D : Type) (_f : Fintype D) (_e : DecidableEq D) (_n : Nonempty D)
      (B : D → Sq J), Slots Y B := by
  classical
  obtain ⟨D,f,B,hb,hs,hi,ho,hy,he⟩ := atoms_finite Y hc univ
  let S := {a // B a ≠ 0}
  have hz : ∑ a : {a // ¬ B a ≠ 0}, B a.val = 0 :=
    sum_eq_zero fun a _ => not_not.mp a.property
  have h : ∑ a : S, B a.val = 1 := by
    have hh := Fintype.sum_subtype_add_sum_subtype (fun a => B a ≠ 0) B
    rwa [hz,add_zero,hb] at hh
  have hn : Nonempty S := by
    by_contra! hn
    rw [Fintype.sum_empty] at h
    exact zero_ne_one h
  exact ⟨S,inferInstance,inferInstance,hn,fun a => B a.val,h,fun _ => hs _,fun _ => hi _,
    fun _ _ hne => ho _ _ (mt Subtype.ext hne),fun _ => hy _,
    fun i a => he i (mem_univ _) a.val,fun a => a.property⟩

variable [Fintype D] {B : D → Sq J}

theorem slot_positive (h : Slots Y B) (a : D) : (B a).PosSemidef := by
  simpa only [h.adj,h.idem] using posSemidef_conjTranspose_mul_self (B a)

theorem slot_range (h : Slots Y B) (i : T) (a : D) (ha : B a * Y i ≠ 0) :
    LinearMap.range (B a).mulVecLin ≤ LinearMap.range (Y i).mulVecLin := by
  let P := Ortho (LinearMap.range (Y i).mulVecLin)
  obtain ⟨hp,hi,hr⟩ := ortho_spec (LinearMap.range (Y i).mulVecLin)
  rcases h.split i a with h'|h'
  · rw [← hr]
    rintro _ ⟨v,rfl⟩
    exact ⟨B a *ᵥ v,by rw [mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,h']⟩
  · have hh := congrArg Matrix.conjTranspose h'
    rw [conjTranspose_mul,h.adj,hp,conjTranspose_zero] at hh
    exact (ha (by rw [← fixes_range hi hr,← Matrix.mul_assoc,hh,Matrix.zero_mul])).elim

theorem slot_state (h : Slots Y B) (a : D) :
    IsQuantumState ((B a).trace⁻¹ • B a) := by
  have hp := slot_positive h a
  exact ⟨hp.smul (inv_nonneg.mpr hp.trace_nonneg), by
    rw [trace_smul,smul_eq_mul,inv_mul_cancel₀ (hp.trace_eq_zero_iff.not.mpr (h.ne a))]⟩

theorem slot_channel [DecidableEq D] (h : Slots Y B) :
    Exact Y (fun i => diagonal (fun a => (B a * Y i).trace)) := by
  obtain ⟨Φ,hΦ⟩ := QuantumErasure.channel_of_effects B (slot_positive h) h.sum
  exact ⟨Φ,fun _ => hΦ _⟩

end CentralTargetRates
