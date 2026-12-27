import OuterComparison.OuterDirected
import OuterComparison.OrderCutGroups
import OuterComparison.OuterGroups

/-! Exterior factorization uses support comparisons only inside each group.
No orthogonality between groups is needed for this implication. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped Kronecker ComplexOrder

theorem outer_directed_groups {I J H τ G : Type}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype H] [DecidableEq H]
    {X : τ → Sq I} {Z : τ → Sq J} {K : τ → Sq H} {P : Sq I} {Q : Sq J} {o : τ}
    (hx : ∀ i, IsQuantumState (X i)) (hz : ∀ i, IsQuantumState (Z i))
    (hp : OuterProjection (X o) P) (hq : Q.IsHermitian) (eq : Q * Q = Q)
    (he : Q * Z o * Q = 0) (hk : ∀ i, IsQuantumState (K i))
    (hs : ∀ i, supportedIn (K i) (K o)) (g : τ → G)
    (hw : ∀ i j, i ≠ o → j ≠ o → g i = g j → supportedIn (K i) (K j))
    (hg : ∀ i j, g i = g j →
      outerMass P X j • outerPart P X i = outerMass P X i • outerPart P X j)
    (h : Exact (fun i => X i ⊗ₖ K i) (fun i => Z i ⊗ₖ K i)) :
    ∃ F : G → Sq J, (∀ a, F a ∈ outerDomain Q) ∧
      ∀ i, Q * Z i * Q = outerMass P X i • F (g i) := by
  have hc := outer_part_pos hx hp
  have hb (i) : (outerPart Q Z i).PosSemidef := (outer_mass_bounds (hz i) hq eq).1
  have fix (i) : Q * outerPart Q Z i * Q = outerPart Q Z i := by
    unfold outerPart
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,eq,Matrix.mul_assoc,eq]
  obtain ⟨ht,ord⟩ := outer_directed_comparison hx hz hp hq eq he hk hs h
  have group (a : G) : ∃ D ∈ outerDomain Q,
      ∀ i, i ≠ o → g i = a → outerPart Q Z i = outerMass P X i • D := by
    let S := {i : τ // i ≠ o ∧ g i = a}
    have same (i j : S) : g i.val = g j.val := i.property.2.trans j.property.2.symm
    obtain ⟨A,ha⟩ := (outer_source_test (C := fun i : S => outerPart P X i.val)
      (fun i => hc i.val)).mpr (fun i j => hg i.val j.val (same i j))
    obtain ⟨D,hd,f,td,e⟩ := outer_shared_shape
      (C := fun i : S => outerPart P X i.val) (B := fun i => outerPart Q Z i.val)
      (p := fun i => outerMass P X i.val) (Q := Q) (fun i => hb i.val) (fun i => fix i.val)
      (fun i => (Complex.nonneg_iff.mp (hc i.val).trace_nonneg).1) ha (fun i => ht i.val)
      (fun i j => ord i.val j.val (hw i.val j.val i.property.1 j.property.1 (same i j)))
    exact ⟨D,⟨hd,td,f⟩,fun i hi hi' => e ⟨i,hi,hi'⟩⟩
  choose F hf ef using group
  refine ⟨F,hf,fun i => ?_⟩
  by_cases hi : i = o
  · rw [hi,he,outerMass,hp.2.2.1,trace_zero,Complex.zero_re,zero_smul]
  exact ef (g i) i hi rfl

end QuantumCommon
