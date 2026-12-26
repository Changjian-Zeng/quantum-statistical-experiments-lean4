import QuantumSpectral.PathLoss
import QuantumSpectral.BallRadii

noncomputable section
namespace QuantumSpectral
open Matrix Set
open scoped Matrix.Norms.Frobenius

variable {m : ℕ} {S R A : Set (Space m)}

private theorem compact_disk (m : ℕ) : IsCompact {U : Space m | sq U ≤ 1} := by
  have disk : {U : Space m | sq U ≤ 1} = Metric.closedBall (0 : Space m) 1 := by
    ext U
    rw [mem_ofPred_eq, frobenius_square, sq_le_one_iff₀ (norm_nonneg _),
      Metric.mem_closedBall, dist_zero_right]
  rw [disk]
  exact isCompact_closedBall _ _

theorem left_compact (ks : IsCompact S) : IsCompact (leftDomain S) := by
  have he : leftDomain S = (fun p : Space m × Space m => p.1 * p.2) ''
      (S ×ˢ {U | sq U ≤ 1}) := by
    ext Z
    constructor
    · intro h
      obtain ⟨P,hp,U,hu,rfl⟩ := mem_iUnion₂.mp h
      exact ⟨(P,U),⟨hp,hu⟩,rfl⟩
    · rintro ⟨⟨P,U⟩,⟨hp,hu⟩,rfl⟩
      exact mem_iUnion₂.mpr ⟨P,hp,U,hu,rfl⟩
  rw [he]
  exact (ks.prod (compact_disk m)).image (continuous_fst.mul continuous_snd)

theorem right_compact (kr : IsCompact R) : IsCompact (rightDomain R) := by
  have he : rightDomain R = (fun p : Space m × Space m => p.1 * p.2) ''
      ({U | sq U ≤ 1} ×ˢ R) := by
    ext Z
    constructor
    · intro h
      obtain ⟨Q,hq,U,hu,rfl⟩ := mem_iUnion₂.mp h
      exact ⟨(U,Q),⟨hu,hq⟩,rfl⟩
    · rintro ⟨⟨U,Q⟩,⟨hu,hq⟩,rfl⟩
      exact mem_iUnion₂.mpr ⟨Q,hq,U,hu,rfl⟩
  rw [he]
  exact ((compact_disk m).prod kr).image (continuous_fst.mul continuous_snd)

theorem poly_hull_closed (A : Set (Space m)) : IsClosed (hull A) := by
  apply isClosed_of_closure_subset
  intro Z hz f hf b hb
  have hc : IsClosed {X | ‖f X‖ ≤ b} := isClosed_le hf.cont.norm continuous_const
  have sub : hull A ⊆ {X | ‖f X‖ ≤ b} := fun _ hx => hx f hf b hb
  exact closure_minimal sub hc hz

theorem poly_hull_compact (ka : IsCompact A) : IsCompact (hull A) := by
  obtain ⟨M,hM⟩ := ka.isBounded.exists_norm_le
  apply (isCompact_closedBall (0 : Space m) ((m:ℝ)*|M|)).of_isClosed_subset (poly_hull_closed A)
  intro Z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hull_norm (abs_nonneg M) (fun W hw => (hM W hw).trans (le_abs_self M)) Z hz

private theorem disk_smul {U : Space m} {a : ℂ} (ha : ‖a‖ ≤ 1) (hu : sq U ≤ 1) :
    sq (a • U) ≤ 1 := by
  rw [frobenius_square, sq_le_one_iff₀ (norm_nonneg _)] at hu ⊢
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hu

theorem left_smul {Z : Space m} {a : ℂ} (ha : ‖a‖ ≤ 1) (hz : Z ∈ leftDomain S) :
    a • Z ∈ leftDomain S := by
  obtain ⟨P,hp,U,hu,rfl⟩ := mem_iUnion₂.mp hz
  exact mem_iUnion₂.mpr ⟨P,hp,_,disk_smul ha hu,(Matrix.mul_smul _ _ _).symm⟩

theorem right_smul {Z : Space m} {a : ℂ} (ha : ‖a‖ ≤ 1) (hz : Z ∈ rightDomain R) :
    a • Z ∈ rightDomain R := by
  obtain ⟨Q,hq,U,hu,rfl⟩ := mem_iUnion₂.mp hz
  exact mem_iUnion₂.mpr ⟨Q,hq,_,disk_smul ha hu,(Matrix.smul_mul _ _ _).symm⟩

end QuantumSpectral
