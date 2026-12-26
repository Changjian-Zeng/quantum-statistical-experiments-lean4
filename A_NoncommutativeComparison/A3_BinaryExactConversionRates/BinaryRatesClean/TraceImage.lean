import LeftSum

noncomputable section
namespace ArcOrder
open Matrix QuantumCommon QCert BlockDiagMemory
open scoped MatrixOrder ComplexOrder

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]

def traceDomain (I O : Type) [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O] :
    Set (Sq (I × O)) := {C | C.PosSemidef ∧ C.trace = (Fintype.card I : ℂ)}

def jointImage (Z : Fin 2 → Sq I) (B : Fin 2 → Sq O) (p : Fin 2 → ℝ) :
    Set (Sq I × (Fin 2 → Sq O)) :=
  (fun C : Sq (I × O) => (leftSum C - 1, fun i =>
    ((p i : ℂ) • linearOfChoi C (Z i)) - B i)) '' traceDomain I O

open scoped Matrix.Norms.L2Operator in
theorem trace_domain_compact : IsCompact (traceDomain I O) := by
  let R := (Fintype.card I : ℂ) • (1 : Sq (I × O))
  apply (isCompact_closedBall (0 : Sq (I × O)) ‖R‖).of_isClosed_subset
  · unfold traceDomain
    rw [Set.ofPred_and]
    apply IsClosed.inter
    · simp only [← Matrix.nonneg_iff_posSemidef]
      exact isClosed_Ici
    · apply isClosed_eq _ continuous_const
      change Continuous (fun C : Sq (I × O) => ∑ j, C j j)
      exact continuous_finsetSum _ fun j _ => by fun_prop
  · rintro C ⟨hp,ht⟩
    have hl : C ≤ R := by
      apply (loewnerLE_iff_le C R).mp
      simpa only [R,ht,Complex.natCast_re,Complex.ofReal_natCast] using
        psd_le_trace_re_smul_one hp
    rw [Metric.mem_closedBall, dist_zero_right]
    exact CStarAlgebra.norm_le_norm_of_le_of_nonneg hl hp.nonneg

theorem trace_domain_convex : Convex ℝ (traceDomain I O) := by
  rintro C ⟨hc,tc⟩ D ⟨hd,td⟩ a b ha hb ab
  refine ⟨(hc.smul ha).add (hd.smul hb), ?_⟩
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, tc, td, ← add_smul, ab, one_smul]

variable (Z : Fin 2 → Sq I) (B : Fin 2 → Sq O) (p : Fin 2 → ℝ)

theorem joint_compact : IsCompact (jointImage Z B p) := by
  apply trace_domain_compact.image
  apply Continuous.prodMk
  · have hc : Continuous (fun C : Sq (I × O) => leftSum C) := by
      apply continuous_matrix
      intro a b
      exact continuous_finsetSum _ fun j _ => by fun_prop
    exact hc.sub continuous_const
  · apply continuous_pi
    intro i
    have hc : Continuous (fun C : Sq (I × O) => linearOfChoi C (Z i)) := by
      apply continuous_matrix
      intro a b
      change Continuous (fun C : Sq (I × O) => ∑ z, ∑ w, Z i z w * C (z,a) (w,b))
      fun_prop
    exact (hc.const_smul (p i : ℂ)).sub (continuous_const (y := B i))

theorem joint_convex : Convex ℝ (jointImage Z B p) := by
  rintro _ ⟨C,hc,rfl⟩ _ ⟨D,hd,rfl⟩ a b ha hb ab
  refine ⟨a • C + b • D, trace_domain_convex hc hd ha hb ab, Prod.ext ?_ ?_⟩
  · have e : leftSum (a • C + b • D) = a • leftSum C + b • leftSum D := by
      ext j k : 1
      simp only [leftSum, of_apply, Matrix.add_apply, Matrix.smul_apply,
        Finset.sum_add_distrib, Finset.smul_sum]
    change leftSum (a • C + b • D) - 1 = a • (leftSum C - 1) + b • (leftSum D - 1)
    rw [e,smul_sub,smul_sub,sub_add_sub_comm,← add_smul,ab,one_smul]
  · funext i
    have e : linearOfChoi (a • C + b • D) (Z i) =
        a • linearOfChoi C (Z i) + b • linearOfChoi D (Z i) := by
      ext j k : 1
      simp only [linearOfChoi, LinearMap.coe_mk, AddHom.coe_mk, of_apply,
        Matrix.add_apply, Matrix.smul_apply, mul_add, mul_smul_comm, Finset.sum_add_distrib,
        Finset.smul_sum]
    change (p i : ℂ) • linearOfChoi (a • C + b • D) (Z i) - B i =
      a • ((p i : ℂ) • linearOfChoi C (Z i) - B i) +
      b • ((p i : ℂ) • linearOfChoi D (Z i) - B i)
    simp only [e, smul_add, smul_sub,
      smul_comm (p i : ℂ) a, smul_comm (p i : ℂ) b]
    rw [sub_add_sub_comm, ← add_smul, ab, one_smul]

theorem joint_iff :
    FcFits Z B p ↔ ∃ W ∈ jointImage Z B p, W.1 = 0 ∧ W.2 ≤ 0 := by
  rw [fcFits_choi]
  constructor
  · rintro ⟨⟨C,hc,tc⟩, h⟩
    have dom : C ∈ traceDomain I O := by
      refine ⟨hc, ?_⟩
      simp [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, tc]
    have e : leftSum C = 1 := by
      ext i j : 1
      exact (tc i j).trans Matrix.one_apply.symm
    exact ⟨_, ⟨C,dom,rfl⟩, sub_eq_zero.mpr e, fun i => sub_nonpos.mpr (h i)⟩
  · rintro ⟨_,⟨C,hc,rfl⟩, e, h⟩
    have t : leftSum C = 1 := sub_eq_zero.mp e
    have dom : C ∈ fcChannels I O := by
      refine ⟨hc.1, fun i j => ?_⟩
      exact (congrArg (fun M : Sq I => M i j) t).trans Matrix.one_apply
    exact ⟨⟨C,dom⟩, fun i => sub_nonpos.mp (h i)⟩

end ArcOrder
#print axioms ArcOrder.traceDomain
#print axioms ArcOrder.jointImage
#print axioms ArcOrder.trace_domain_compact
#print axioms ArcOrder.trace_domain_convex
#print axioms ArcOrder.joint_compact
#print axioms ArcOrder.joint_convex
#print axioms ArcOrder.joint_iff
