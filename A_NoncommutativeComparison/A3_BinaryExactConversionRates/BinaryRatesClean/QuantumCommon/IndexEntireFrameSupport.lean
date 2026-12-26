import QuantumCommon.MeanFrameRebase
import QuantumCommon.MeanBlockDomain
import QuantumCommon.MeanDualRebase

/-! Compress an experiment to its common support without changing its block conversions. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1400000

variable {I H τ : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
    {X : τ → Sq I} {Z : τ → Sq H} {V : Matrix I H ℂ}

theorem index_support_positive (i : τ) (hp : (Z i).PosDef)
    (hz : ∀ j, IsQuantumState (Z j)) (hf : Exact X Z)
    (hs : ∀ j k, supportedIn (X j) (X k)) (k : τ) : State (Z k) := by
  refine ⟨(hz k).1.posDef_iff_isUnit.mpr (Matrix.mulVec_surjective_iff_isUnit.mp ?_), (hz k).2⟩
  intro v
  obtain ⟨u,hu⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hp.isUnit v
  exact domain_range hp.posSemidef (hz k).1
    (mean_domain_exact k hf (fun j => hs j k) i) (show v ∈ LinearMap.range (Z i).mulVecLin from ⟨u,hu⟩)

omit [DecidableEq I] [DecidableEq H] in
theorem index_support_embed (hx : ∀ j, (X j).IsHermitian)
    (he : ∀ j, V * Vᴴ * X j = X j) (j : τ) : V * (Vᴴ * X j * V) * Vᴴ = X j := by
  have h := congrArg Matrix.conjTranspose (he j)
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, (hx j).eq] at h
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, he, Matrix.mul_assoc, h]

omit [DecidableEq I] in
theorem index_support_commute (hv : Vᴴ * V = 1) (he : ∀ j, X j = V * Z j * Vᴴ)
    (j k : τ) : Commute (X j) (X k) ↔ Commute (Z j) (Z k) := by
  have prod (a b : τ) : X a * X b = V * (Z a * Z b) * Vᴴ := by
    rw [he a, he b]
    simp only [← Matrix.mul_assoc, Matrix.mul_assoc _ Vᴴ V, hv, Matrix.mul_one]
  constructor
  · intro h
    have e := congrArg (fun A : Sq I => Vᴴ * A * V) h.eq
    simp only [prod, ← Matrix.mul_assoc, hv, Matrix.one_mul,
      Matrix.mul_assoc _ Vᴴ V, Matrix.mul_one] at e
    exact e
  · intro h
    show X j * X k = X k * X j
    rw [prod, prod k j, h.eq]

omit [DecidableEq I] in
theorem index_support_rank {A : Sq I} (hp : (Vᴴ * A * V).PosDef) (he : V * Vᴴ * A = A) :
    Fintype.card H = A.rank := by
  apply le_antisymm
  · rw [← Matrix.rank_of_isUnit _ hp.isUnit]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  · calc
      A.rank = (V * Vᴴ * A).rank := congrArg Matrix.rank he.symm
      _ ≤ V.rank := (rank_mul_le_left _ _).trans (rank_mul_le_left _ _)
      _ ≤ Fintype.card H := rank_le_card_width _

/-- The dimension of the faithful realization is the rank of every original row.
One common pair of channels implements compression and re-embedding. -/
theorem index_support_frame (i : τ) (hx : ∀ j, IsQuantumState (X j))
    (hs : ∀ j k, supportedIn (X j) (X k)) :
    ∃ (H : Type) (_f : Fintype H) (_d : DecidableEq H) (_n : Nonempty H) (Z : τ → Sq H),
      (∀ j, State (Z j)) ∧ (∀ j, Fintype.card H = (X j).rank) ∧
      Fintype.card H ≤ Fintype.card I ∧ Exact X Z ∧ Exact Z X ∧
      (∀ j k, X j ≠ X k ↔ Z j ≠ Z k) ∧
      (∀ j k, Commute (X j) (X k) ↔ Commute (Z j) (Z k)) := by
  obtain ⟨H,f,d,a,V,hv,he,hp,hz,hf,hg⟩ := frame_rebase_isometry i hx (fun j => hs j i)
  let Z := fun j => Vᴴ * X j * V
  have hst : ∀ j, State (Z j) := index_support_positive i hp hz hf hs
  have hr : ∀ j, Fintype.card H = (X j).rank := fun j => index_support_rank (hst j).1 (he j)
  have hback (j : τ) : X j = V * Z j * Vᴴ :=
    (index_support_embed (fun j => (hx j).1.1) he j).symm
  refine ⟨H,f,d,a,Z,hst,hr,(hr i).trans_le (rank_le_card_width _),hf,hg,?_,
    index_support_commute hv hback⟩
  intro j k
  constructor
  · intro hn e
    apply hn
    rw [hback j, hback k, e]
  · intro hn e
    exact hn (congrArg (fun A => Vᴴ * A * V) e)

end QuantumCommon
