import QuantumCommon.IndexEntireFrameChannel
import QuantumCommon.IndexDegreeBlocks
import QuantumCommon.MeanDualRebase

/-! Ordinary channels between powers of commuting experiments. -/
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder
set_option maxHeartbeats 1400000

variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J} {A B U : Sq I} {C D V : Sq J}
    {p : τ → I → ℝ} {q : τ → J → ℝ} {n m : ℕ}

/-- Any joint channel on the diagonal laws lifts to the original experiment.
The input and output changes of basis work for every row and every block size. -/
theorem index_joint_plain_blocks (hu : Uᴴ * U = 1) (hu' : U * Uᴴ = 1)
    (hv : Vᴴ * V = 1) (hv' : V * Vᴴ = 1)
    (hx : ∀ j, X j = U * diagLaw (p j) * Uᴴ) (hy : ∀ j, Y j = V * diagLaw (q j) * Vᴴ)
    (h : plainBlocks (fun j => diagLaw (p j)) (fun j => diagLaw (q j)) n m) :
    plainBlocks X Y n m :=
  mean_plain_transport (index_unitary_channels (Y := fun j => diagLaw (p j)) hu hu' hx).1
    h (index_unitary_channels (Y := fun j => diagLaw (q j)) hv hv' hy).2

/-- A commuting pair is equivalent to a positive diagonal pair with the same profile. -/
theorem index_commuting_pair (ha : State A) (hb : State B) (hab : Commute A B) :
    ∃ x z : I → ℝ, (∀ i, 0 < x i) ∧ (∀ i, 0 < z i) ∧
      Exact (binaryRows A B) (binaryRows (diagLaw x) (diagLaw z)) ∧
      Exact (binaryRows (diagLaw x) (diagLaw z)) (binaryRows A B) ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1, commonProfile A B t = commonProfile (diagLaw x) (diagLaw z) t := by
  have hx (i : Fin 2) : State (binaryRows A B i) := by
    fin_cases i
    · exact ha
    · exact hb
  have hc (i j : Fin 2) : Commute (binaryRows A B i) (binaryRows A B j) := by
    fin_cases i <;> fin_cases j
    · exact Commute.refl A
    · exact hab
    · exact hab.symm
    · exact Commute.refl B
  obtain ⟨w, hw, _, hf, hg, he⟩ := index_joint_diagonal hx hc
  have e : (fun j => diagLaw (w j)) = binaryRows (diagLaw (w 0)) (diagLaw (w 1)) := by
    funext j
    fin_cases j <;> rfl
  rw [e] at hf hg
  exact ⟨w 0, w 1, hw 0, hw 1, hf, hg, he 0 1⟩

/-- An exact ordinary conversion at the two prescribed lengths, using one channel on both rows. -/
theorem index_commuting_blocks (ha : State A) (hb : State B) (hc : State C) (hd : State D)
    (hab : Commute A B) (hcd : Commute C D)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, commonProfile A B t ^ n = commonProfile C D t ^ m) :
    plainBlocks (binaryRows A B) (binaryRows C D) n m := by
  obtain ⟨x,z,hx,hz,hf,_,he⟩ := index_commuting_pair ha hb hab
  obtain ⟨u,v,hu,hv,_,hg,hk⟩ := index_commuting_pair hc hd hcd
  refine mean_plain_transport hf (indexDegree_diag_blocks hx hz hu hv ?_) hg
  intro t ht
  rw [← he t ht, ← hk t ht, h t ht]

end QuantumCommon
