import OuterComparison.OrderCutTest
import OuterComparison.OuterOrder

/-! Comparisons within each class of labels require no relation
between labels in different classes. A class may be empty. -/
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder

variable {I J τ G : Type} [Fintype I] [Fintype J]
    {C : τ → Sq I} {B : τ → Sq J} {Q : Sq J}

theorem outer_group_test (hc : ∀ i, (C i).PosSemidef)
    (hb : ∀ i, (B i).PosSemidef) (hq : ∀ i, Q * B i * Q = B i) (g : τ → G) :
    (∃ D : G → Sq J,
      (∀ a, (D a).PosSemidef ∧ Q * D a * Q = D a ∧ (D a).trace.re ≤ 1) ∧
      ∀ i, B i = (C i).trace.re • D (g i)) ↔
    (∀ i, (B i).trace.re ≤ (C i).trace.re) ∧
    ∀ i j, g i = g j → (C j).trace.re • B i = (C i).trace.re • B j := by
  constructor
  · rintro ⟨D,hd,e⟩
    constructor
    · intro i
      rw [e, trace_smul, Complex.smul_re, smul_eq_mul]
      exact mul_le_of_le_one_right (Complex.nonneg_iff.mp (hc i).trace_nonneg).1 (hd _).2.2
    · intro i j h
      rw [e i,e j,h,smul_comm]
  · rintro ⟨ht,cross⟩
    have one (a : G) :
        ∃ R : Sq J, R.PosSemidef ∧ Q * R * Q = R ∧ R.trace.re ≤ 1 ∧
          ∀ i : {i // g i = a}, B i.val = (C i.val).trace.re • R :=
      (outer_shape_test (C := fun i : {i // g i = a} => C i.val)
        (B := fun i => B i.val) (Q := Q) (fun i => hc i.val) (fun i => hb i.val)
        (fun i => hq i.val)).mpr ⟨fun i => ht i.val,
          fun i j => cross i.val j.val (i.property.trans j.property.symm)⟩
    choose D hd using one
    exact ⟨D, fun a => ⟨(hd a).1,(hd a).2.1,(hd a).2.2.1⟩,
      fun i => (hd (g i)).2.2.2 ⟨i,rfl⟩⟩

theorem outer_group_factor (hc : ∀ i, (C i).PosSemidef)
    (hb : ∀ i, (B i).PosSemidef) (hq : ∀ i, Q * B i * Q = B i) (g : τ → G)
    (hs : ∀ i j, g i = g j → (C j).trace.re • C i = (C i).trace.re • C j)
    (r : OuterRule C B) :
    ∃ D : G → Sq J,
      (∀ a, (D a).PosSemidef ∧ Q * D a * Q = D a ∧ (D a).trace.re ≤ 1) ∧
      ∀ i, B i = (C i).trace.re • D (g i) := by
  have one (a : G) :
      ∃ R : Sq J, R.PosSemidef ∧ Q * R * Q = R ∧ R.trace.re ≤ 1 ∧
        ∀ i : {i // g i = a}, B i.val = (C i.val).trace.re • R := by
    obtain ⟨A,ha⟩ := (outer_source_test (C := fun i : {i // g i = a} => C i.val)
      (fun i => hc i.val)).mpr (fun i j => hs i.val j.val (i.property.trans j.property.symm))
    exact outer_shared_shape (C := fun i : {i // g i = a} => C i.val)
      (B := fun i => B i.val) (p := fun i => (C i.val).trace.re) (Q := Q)
      (fun i => hb i.val) (fun i => hq i.val)
      (fun i => (Complex.nonneg_iff.mp (hc i.val).trace_nonneg).1) ha
      (fun i => r.1 i.val) (fun i j => r.2 i.val j.val)
  choose D hd using one
  exact ⟨D, fun a => ⟨(hd a).1,(hd a).2.1,(hd a).2.2.1⟩,
    fun i => (hd (g i)).2.2.2 ⟨i,rfl⟩⟩

theorem outer_group_rule (hc : ∀ i, (C i).PosSemidef)
    (hb : ∀ i, (B i).PosSemidef) (hq : ∀ i, Q * B i * Q = B i) (g : τ → G)
    (hs : ∀ i j, g i = g j → (C j).trace.re • C i = (C i).trace.re • C j)
    (r : OuterRule C B) :
    (∀ i, (B i).trace.re ≤ (C i).trace.re) ∧
    ∀ i j, g i = g j → (C j).trace.re • B i = (C i).trace.re • B j :=
  (outer_group_test hc hb hq g).mp (outer_group_factor hc hb hq g hs r)

end QuantumCommon
