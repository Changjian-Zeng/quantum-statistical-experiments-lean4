import ChoiEquations

/-! Strict separation of all the Choi row constraints in one real vector space. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped MatrixOrder ComplexOrder

variable {ι I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def choiLeft (C : Sq (I × J)) : Sq I :=
  Matrix.of fun a b => ∑ j, C (a,j) (b,j)

private def choiData (X : ι → Sq I) : Sq (I × J) →ₗ[ℝ] Sq I × (ι → Sq J) where
  toFun C := (choiLeft C,fun i => linearOfChoi C (X i))
  map_add' := by
    intro C D
    refine Prod.ext ?_ ?_
    · ext a b : 1
      simp [choiLeft,Finset.sum_add_distrib]
    · funext i
      ext a b : 1
      simp [linearOfChoi,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro r C
    refine Prod.ext ?_ ?_
    · ext a b : 1
      simp [choiLeft,Finset.smul_sum]
    · funext i
      ext a b : 1
      simp [linearOfChoi,Finset.smul_sum,mul_left_comm]

open scoped Matrix.Norms.L2Operator in
private theorem choi_trace_compact (d : ℕ) :
    IsCompact {C : Sq I | C.PosSemidef ∧ C.trace = (d : ℂ)} := by
  let R := (d : ℂ) • (1 : Sq I)
  apply (isCompact_closedBall (0 : Sq I) ‖R‖).of_isClosed_subset
  · rw [Set.ofPred_and]
    apply IsClosed.inter
    · simp only [← Matrix.nonneg_iff_posSemidef]
      exact isClosed_Ici
    · apply isClosed_eq _ continuous_const
      change Continuous (fun C : Sq I => ∑ j, C j j)
      exact continuous_finsetSum _ fun j _ => by fun_prop
  · rintro C ⟨hc,ht⟩
    have le : C ≤ R := by
      apply (loewnerLE_iff_le C R).mp
      simpa only [R,ht,Complex.natCast_re,Complex.ofReal_natCast] using
        psd_le_trace_re_smul_one hc
    rw [Metric.mem_closedBall,dist_zero_right]
    exact CStarAlgebra.norm_le_norm_of_le_of_nonneg le hc.nonneg

open scoped Matrix.Norms.L2Operator in
/-- The fixed trace makes the image compact even when no channel is feasible. -/
theorem choi_separate [Fintype ι] (X : ι → Sq I) (Y : ι → Sq J) (e : ¬ Exact X Y) :
    ∃ (f : (Sq I × (ι → Sq J)) →L[ℝ] ℝ) (u : ℝ), f (1,Y) < u ∧
      ∀ C : Sq (I × J), C.PosSemidef → C.trace = (Fintype.card I : ℂ) →
        u < f (choiLeft C,fun i => linearOfChoi C (X i)) := by
  let S := {C : Sq (I × J) | C.PosSemidef ∧ C.trace = (Fintype.card I : ℂ)}
  have hs : Convex ℝ S := by
    rintro C ⟨hc,tc⟩ D ⟨hd,td⟩ a b ha hb ab
    refine ⟨(hc.smul ha).add (hd.smul hb),?_⟩
    rw [trace_add,trace_smul,trace_smul,tc,td,← add_smul,ab,one_smul]
  let L := choiData (J := J) X
  have hk : IsCompact (L '' S) :=
    (choi_trace_compact (Fintype.card I)).image L.continuous_of_finiteDimensional
  have he : (1,Y) ∉ L '' S := by
    rintro ⟨C,⟨hc,_⟩,eq⟩
    apply e
    apply (exact_choi_rows X Y).mpr
    refine ⟨C,hc,?_,?_⟩
    · intro a b
      have h : choiLeft C = 1 := congrArg Prod.fst eq
      exact (congrArg (fun M : Sq I => M a b) h).trans Matrix.one_apply
    · intro t i j
      have h : (fun k => linearOfChoi C (X k)) = Y := congrArg Prod.snd eq
      exact congrArg (fun Z : ι → Sq J => Z t i j) h
  obtain ⟨f,u,lo,hi⟩ := geometric_hahn_banach_point_closed (hs.linear_image L) hk.isClosed he
  exact ⟨f,u,lo,fun C hc ht => hi (L C) ⟨C,⟨hc,ht⟩,rfl⟩⟩

end QuantumCommon
