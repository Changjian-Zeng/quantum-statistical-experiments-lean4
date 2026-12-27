import QuantumCommon.OrderDomain

/-! Normalized matrices distinguish the classes, including zero rows.
Only pairs with nonzero product need to be compared on the target. -/
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder

variable {I J τ G : Type} [Fintype I] [Fintype J]
    {C : τ → Sq I} {B : τ → Sq J}

theorem outer_partition (hc : ∀ i, (C i).PosSemidef)
    (hs : ∀ i j, C i * C j = 0 ∨ (C j).trace.re • C i = (C i).trace.re • C j) :
    ∃ g : τ → τ,
      (∀ i j, g i = g j → (C j).trace.re • C i = (C i).trace.re • C j) ∧
      ∀ i j, g i ≠ g j → C i * C j = 0 := by
  let f (i : τ) := (C i).trace.re⁻¹ • C i
  have recover (i : τ) : (C i).trace.re • f i = C i := by
    by_cases h : (C i).trace.re = 0
    · have t := (Complex.nonneg_iff.mp (hc i).trace_nonneg).2
      rw [h,zero_smul]
      exact ((hc i).trace_eq_zero_iff.mp (Complex.ext h t.symm)).symm
    · exact smul_inv_smul₀ h _
  have rep (x : Set.range f) : ∃ i, f i = x.val := x.property
  choose k hk using rep
  let g (i : τ) := k ⟨f i,i,rfl⟩
  have eq (i) : f (g i) = f i := hk ⟨f i,i,rfl⟩
  refine ⟨g,?_,?_⟩
  · intro i j h
    have e : f i = f j := by rw [← eq i, h, eq j]
    calc
      _ = (C j).trace.re • ((C i).trace.re • f i) := congrArg _ (recover i).symm
      _ = (C i).trace.re • ((C j).trace.re • f j) := by rw [e,smul_comm]
      _ = _ := congrArg _ (recover j)
  · intro i j h
    rcases hs i j with hz|he
    · exact hz
    by_cases hi : (C i).trace.re = 0
    · have z := recover i
      rw [hi,zero_smul] at z
      rw [← z,Matrix.zero_mul]
    by_cases hj : (C j).trace.re = 0
    · have z := recover j
      rw [hj,zero_smul] at z
      rw [← z,Matrix.mul_zero]
    have e : f i = f j := by
      have k' : C i = (C i).trace.re • f j := by
        calc
          _ = (C j).trace.re⁻¹ • ((C j).trace.re • C i) :=
            (inv_smul_smul₀ hj _).symm
          _ = _ := by rw [he,smul_comm]
      exact (congrArg (fun M => (C i).trace.re⁻¹ • M) k').trans (inv_smul_smul₀ hi _)
    exact (h (congrArg k (Subtype.ext e))).elim

theorem outer_partition_cross (hc : ∀ i, (C i).PosSemidef)
    (hb : ∀ i, (B i).PosSemidef) (ht : ∀ i, (B i).trace.re ≤ (C i).trace.re)
    (g : τ → G)
    (hg : ∀ i j, g i = g j → (C j).trace.re • C i = (C i).trace.re • C j)
    (h : ∀ i j, C i * C j ≠ 0 → (C j).trace.re • B i = (C i).trace.re • B j) :
    ∀ i j, g i = g j → (C j).trace.re • B i = (C i).trace.re • B j := by
  have zero (i) (hi : (C i).trace.re = 0) : B i = 0 := by
    have t := Complex.nonneg_iff.mp (hb i).trace_nonneg
    exact (hb i).trace_eq_zero_iff.mp (Complex.ext
      (le_antisymm ((ht i).trans hi.le) t.1) t.2.symm)
  intro i j hij
  by_cases hne : C i * C j ≠ 0
  · exact h i j hne
  have hz := not_not.mp hne
  by_cases hi : (C i).trace.re = 0
  · rw [hi,zero_smul,zero i hi,smul_zero]
  have e := congrArg (fun M : Sq I => M * C j) (hg i j hij)
  change ((C j).trace.re • C i) * C j = ((C i).trace.re • C j) * C j at e
  rw [Matrix.smul_mul, Matrix.smul_mul, hz, smul_zero] at e
  have z : C j = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp (by
    rw [(hc j).isHermitian.eq]
    exact (smul_eq_zero.mp e.symm).resolve_left hi)
  have hj : (C j).trace.re = 0 := by rw [z,trace_zero]; rfl
  rw [hj,zero_smul,zero j hj,smul_zero]

end QuantumCommon
