import QuantumCommon.MaskPrepareBase
import QuantumCommon.Sufficient

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1500000

variable {ι I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

open scoped Matrix.Norms.L2Operator in
theorem stable_positive [Nonempty J] {α : Type} {l : Filter α}
    {Z : α → Sq J} {U : Sq J} (hu : U.PosDef)
    (hz : ∀ᶠ x in l, (Z x).IsHermitian) (ht : Tendsto Z l (𝓝 U)) :
    ∀ᶠ x in l, (Z x).PosDef := by
  have hs := hu.isUnit.isStrictlyPositive hu.posSemidef.nonneg
  obtain ⟨r,hr,le⟩ := (CFC.exists_pos_algebraMap_le_iff U hu.isHermitian.isSelfAdjoint).2
    (fun x hx => hs.spectrum_pos hx)
  have h : Tendsto (fun x => ‖U - Z x‖) l (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := U)).sub ht).norm
  have unit := ht.eventually (Units.isOpen.mem_nhds hu.isUnit)
  filter_upwards [hz,h.eventually (gt_mem_nhds hr),unit] with x hx he hunit
  have hi := IsSelfAdjoint.le_algebraMap_norm_self (U - Z x) (hu.isHermitian.sub hx).isSelfAdjoint
  have hj : U - Z x ≤ U := hi.trans (le_trans (by
    simp only [Algebra.algebraMap_eq_smul_one]
    exact smul_le_smul_of_nonneg_right he.le zero_le_one) le)
  exact (nonneg_iff_posSemidef.mp (show 0 ≤ Z x by simpa using sub_le_comm.mp hj)).posDef_iff_isUnit.mpr hunit

theorem faithful_preparation [Fintype ι] [Nonempty J] {X : ι → Sq I} {Y : ι → Sq J}
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsFaithfulState (Y i))
    (h : ∀ i j, X i = X j → Y i = Y j) : Prepared X Y := by
  have he (i : ι) : LinearMap.range (Y i).mulVecLin = ⊤ :=
    LinearMap.range_eq_top.mpr (Matrix.mulVec_surjective_iff_isUnit.mpr (hy i).1.isUnit)
  apply prepare_of_tests hx (fun i => (hy i).isQuantumState)
  refine ⟨h,fun i j _ => by rw [he,he],?_⟩
  intro S T _
  have hm (S : Set ι) : InCommon Y S (1 : J → ℂ) := by
    intro i _
    rw [he]
    exact Submodule.mem_top
  exact ⟨1,1,hm S,hm T,fun e => one_ne_zero (dotProduct_star_self_eq_zero.mp e)⟩

variable [Fintype ι] [DecidableEq ι]
def letterWeight (i j : ι) : ℝ :=
  ((Fintype.card ι : ℝ) + 1)⁻¹ + if i = j then ((Fintype.card ι : ℝ) + 1)⁻¹ else 0

def noisyLetter (i : ι) : Sq ι := diagonal (fun j => (letterWeight i j : ℂ))

theorem noisy_letter_faithful (i : ι) : IsFaithfulState (noisyLetter i) := by
  constructor
  · apply posDef_diagonal_iff.mpr
    intro j
    have h : 0 < letterWeight i j := by unfold letterWeight; split <;> positivity
    exact_mod_cast h
  · have hs : ∑ j, letterWeight i j = 1 := by
      simp [letterWeight,Finset.sum_add_distrib]
      field_simp
    rw [noisyLetter,trace_diagonal,← Complex.ofReal_sum,hs,Complex.ofReal_one]

def letterDecode (Z : ι → Sq J) (j : ι) : Sq J :=
  ((Fintype.card ι : ℝ) + 1) • Z j - ∑ k, Z k

omit [Fintype J] [DecidableEq J] in
theorem letter_inverse (Z : ι → Sq J) (i : ι) :
    ∑ j, (letterWeight i j : ℂ) • letterDecode Z j = Z i := by
  have sa : (∑ j, letterDecode Z j) = ∑ j, Z j := by
    simp only [letterDecode,Finset.sum_sub_distrib,← Finset.smul_sum,
      Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℝ]
    module
  simp only [letterWeight,Complex.ofReal_add,apply_ite Complex.ofReal,Complex.ofReal_zero,
    add_smul,ite_smul,zero_smul,Finset.sum_add_distrib,← Finset.smul_sum,sa,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  change ((Fintype.card ι : ℝ)+1)⁻¹ • (∑ j, Z j) +
    ((Fintype.card ι : ℝ)+1)⁻¹ • letterDecode Z i = Z i
  rw [← smul_add,letterDecode,add_sub_cancel,inv_smul_smul₀ (by positivity)]

theorem letter_neighborhood [Nonempty J] {α : Type} {l : Filter α}
    {Z : α → ι → Sq J} {U : Sq J} (hu : U.PosDef)
    (hz : ∀ᶠ x in l, ∀ i, (Z x i).IsHermitian ∧ (Z x i).trace = 1)
    (ht : ∀ i, Tendsto (fun x => Z x i) l (𝓝 U)) :
    ∀ᶠ x in l, Exact noisyLetter (Z x) := by
  have hd (i : ι) : ∀ᶠ x in l, (letterDecode (Z x) i).PosDef := by
    apply stable_positive hu
    · filter_upwards [hz] with x hx
      have hs : (∑ j, Z x j).IsHermitian := by
        simp [IsHermitian,Matrix.conjTranspose_sum,show ∀ j, (Z x j)ᴴ = Z x j from fun j => (hx j).1.eq]
      exact (show (((Fintype.card ι : ℝ)+1) • Z x i).IsHermitian by
        simp [IsHermitian,(hx i).1.eq]).sub hs
    · have hs := tendsto_finsetSum Finset.univ (fun j _ => ht j)
      have hh := ((ht i).const_smul ((Fintype.card ι : ℝ)+1)).sub hs
      have he : ((Fintype.card ι : ℝ)+1) • U - ∑ _j : ι, U = U := by
        rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℝ]
        module
      rw [he] at hh
      exact hh
  filter_upwards [hz,eventually_all.mpr hd] with x hx hp
  apply (diagonal_exact_iff _ _).mpr
  refine ⟨letterDecode (Z x),fun i => ⟨(hp i).posSemidef,?_⟩,letter_inverse _⟩
  simp [letterDecode,trace_sum,show ∀ j, (Z x j).trace = 1 from fun j => (hx j).2]

end QuantumCommon
