import NobExRare
import NobExPick
import NobExLocal
import NobExTail

namespace NonorthogonalBalancing
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {T D : Type} [Fintype D] [DecidableEq D] [Fintype T] [DecidableEq T]
variable [Nonempty T]

theorem exclusion_test (P : T → Sq D)
    (hs : ∀ i, (P i)ᴴ = P i) (hp : ∀ i, P i * P i = P i)
    {μ : ℝ} (hu : μ ≤ 1) (hμ : μ • (1:Sq D) ≤ ExclusionMean P)
    (L l : ℕ) (hl : (Fintype.card T:ℝ) * l ≤ μ * L/2) :
    ∃ U : T → Sq (Fin L → D),
      (∀ i, exclusionDomain (P i) L l ≤ LinearMap.ker (U i).mulVecLin) ∧
      (∑ i, (U i)ᴴ * U i) ≤ 1 ∧
      (1 - Real.exp (-μ * L/8)) • (1:Sq (Fin L → D)) ≤ ∑ i, (U i)ᴴ * U i := by
  obtain ⟨A,ha,hsum,hA,hb⟩ := exclusion_effects P hs hp hμ
  obtain ⟨f,hf,hc⟩ := choose_excess (T := T) (L := L) l
  let E (w : Fin L → Unit ⊕ T) := SlotTensor (fun j => A (w j))
  let G (a : Unit ⊕ T) := ByTag f E a
  have hn (a) : 0 ≤ G a := by
    apply Finset.sum_nonneg
    intro w _
    split
    · exact (piMat_pos (E := fun _ : Fin L => D) (A := fun j => A (w j)) (fun j => ha _)).nonneg
    exact le_rfl
  have he : G (.inl ()) + ∑ i, G (.inr i) = 1 := by
    have eq : ∑ i, G i = 1 := (by_tag_sum f E).trans (one_word_sum A hsum)
    simpa only [Fintype.sum_sum_type,Fintype.sum_unique] using eq
  have ht : G (.inl ()) ≤ Real.exp (-μ * L/8) • (1:Sq (Fin L → D)) := by
    unfold G
    dsimp only
    rw [← Finset.sum_filter]
    exact weighted_tail A ha hu hb
      (fun w => f w = .inl ()) (Fintype.card T * l) hc (by push_cast; exact hl)
  let U := fun i => CFC.sqrt (G (.inr i))
  have hu' (i) : (U i)ᴴ * U i = G (.inr i) := by
    unfold U
    rw [(CFC.sqrt_nonneg _).posSemidef.isHermitian.eq,CFC.sqrt_mul_sqrt_self _ (hn _)]
  refine ⟨U,?_,?_,?_⟩
  · intro i
    rw [← Matrix.ker_mulVecLin_conjTranspose_mul_self,hu']
    intro x hx
    rw [LinearMap.mem_ker,Matrix.mulVecLin_apply]
    unfold G
    dsimp only
    rw [Matrix.sum_mulVec]
    apply Finset.sum_eq_zero
    intro w _
    split
    · exact LinearMap.mem_ker.mp (excess_kills A (P i) i (hA i) w l (hf w i ‹_›) hx)
    exact Matrix.zero_mulVec _
  · simp_rw [hu']
    exact (le_add_of_nonneg_left (hn _)).trans he.le
  simp_rw [hu']
  rw [sub_smul,one_smul,sub_le_iff_le_add']
  exact he.ge.trans (add_le_add_left ht _)

end NonorthogonalBalancing
