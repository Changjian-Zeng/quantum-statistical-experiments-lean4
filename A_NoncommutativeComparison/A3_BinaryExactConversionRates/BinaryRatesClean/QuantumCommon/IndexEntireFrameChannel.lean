import QuantumCommon.IndexEntireFrameUnitary
import QuantumCommon.RootProfile

/-! Reversible changes of orthonormal basis for a whole commuting family. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1200000

variable {I τ : Type} [Fintype I] [DecidableEq I] {X Y : τ → Sq I} {U : Sq I}

/-- The two channels have one Kraus matrix each. The same channel is used on all rows. -/
theorem index_unitary_channels (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1)
    (he : ∀ j, X j = U * Y j * Uᴴ) : Exact X Y ∧ Exact Y X := by
  have hf : ∑ _ : Fin 1, (Uᴴ)ᴴ * Uᴴ = 1 := by simp [hv]
  have hg : ∑ _ : Fin 1, Uᴴ * U = 1 := by simp [hu]
  constructor
  · refine ⟨⟨⟨1, fun _ => Uᴴ⟩, hf⟩, fun i => ?_⟩
    change (∑ _ : Fin 1, Uᴴ * X i * (Uᴴ)ᴴ) = Y i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul,
      conjTranspose_conjTranspose, he i]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, Matrix.one_mul,
      Matrix.mul_assoc, hu, Matrix.mul_one]
  · refine ⟨⟨⟨1, fun _ => U⟩, hg⟩, fun i => ?_⟩
    change (∑ _ : Fin 1, U * Y i * Uᴴ) = X i
    simp [← he i]

/-- Normalized strictly positive diagonal laws, with one reversible basis change
and all pairwise profiles preserved on the full closed interval. -/
theorem index_joint_diagonal (hx : ∀ j, State (X j)) (hc : ∀ i j, Commute (X i) (X j)) :
    ∃ p : τ → I → ℝ, (∀ j i, 0 < p j i) ∧ (∀ j, ∑ i, p j i = 1) ∧
      Exact X (fun j => diagLaw (p j)) ∧ Exact (fun j => diagLaw (p j)) X ∧
      ∀ i j, ∀ t ∈ Set.Icc (0:ℝ) 1, commonProfile (X i) (X j) t =
        commonProfile (diagLaw (p i)) (diagLaw (p j)) t := by
  obtain ⟨U,p,hu,hv,hp,he⟩ := index_joint_positive (fun j => (hx j).1) hc
  obtain ⟨hf,hg⟩ := index_unitary_channels (Y := fun j => diagLaw (p j)) hu hv he
  refine ⟨p, hp, ?_, hf, hg, ?_⟩
  · intro j
    have ht := (hx j).2
    rw [he j, trace_mul_cycle, hu, Matrix.one_mul, diagLaw, trace_diagonal] at ht
    simpa using congrArg Complex.re ht
  · intro i j t ht
    have hU : IsUnit U := ⟨⟨U, Uᴴ, hv, hu⟩, rfl⟩
    have e (k : τ) : diagLaw (p k) =
        (1 : Sq I) * diagonal (fun i => (p k i : ℂ)) * (1 : Sq I)ᴴ := by simp [diagLaw]
    have hn (k : τ) (l : I) := (hp k l).le
    rw [profile_eq hU (hn i) (hn j) (he i) (he j) ht,
      profile_eq isUnit_one (hn i) (hn j) (e i) (e j) ht]
    have hcol : colMass U = colMass (1 : Sq I) := by
      funext k
      simp [colMass, hu]
    rw [hcol]

end QuantumCommon
