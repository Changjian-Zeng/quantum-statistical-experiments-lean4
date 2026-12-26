import QuantumFlags.OverlapRigid
import QuantumFlags.FlagRows

noncomputable section
namespace QuantumFlags
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker
variable {I O J R : Type*} [Fintype I] [DecidableEq I] [Fintype O]
  [Fintype J] [DecidableEq J] [Fintype R]

/-- The overlap vanishes at any label absent on at least one side. -/
structure OverlapData (a b : J → ℝ) (d : J → ℂ)
    (M N : J → J → R → Matrix O I ℂ) : Prop where
  shared : ∀ j, d j ≠ 0 → 0 < a j ∧ 0 < b j
  witness : ∃ j, d j ≠ 0
  gram : ∀ j, d j ≠ 0 →
    ∑ k, ∑ r, d k • ((M j k r)ᴴ * N j k r) = d j • (1 : Matrix I I ℂ)

omit [DecidableEq J] in
theorem peak_labels (a b : J → ℝ) (d : J → ℂ)
    (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ)
    (M N : J → J → R → Matrix O I ℂ)
    (l : FlagRow a X U M) (s : FlagRow b Y V N) (h : OverlapData a b d M N) :
    ∃ S : Finset J, S.Nonempty ∧ (∀ j ∈ S, 0 < a j ∧ 0 < b j) ∧
      (∀ j ∈ S, ∀ k ∉ S, ∀ r, M j k r = 0 ∧ N j k r = 0) ∧
      ∀ j ∈ S, ∀ k ∈ S, ∀ r, M j k r * Y * (M j k r)ᴴ = N j k r * Y * (N j k r)ᴴ := by
  obtain ⟨u, hu⟩ := h.witness
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image Finset.univ (fun k => ‖d k‖)
    ⟨u, Finset.mem_univ u⟩
  have bound (k) : ‖d k‖ ≤ ‖d p‖ := hp k (Finset.mem_univ k)
  have pos : 0 < ‖d p‖ := (norm_pos_iff.mpr hu).trans_le (bound u)
  let S := Finset.univ.filter (fun k => ‖d k‖ = ‖d p‖)
  have mem (k) : k ∈ S ↔ ‖d k‖ = ‖d p‖ := by simp [S]
  have nz (j) (hj : j ∈ S) : d j ≠ 0 := norm_pos_iff.mp (by rw [(mem j).mp hj]; exact pos)
  have rigid (j) (hj : j ∈ S) : ∀ k r, M j k r = (d k / d j) • N j k r ∧
      (‖d k / d j‖ < 1 → M j k r = 0 ∧ N j k r = 0) := by
    obtain ⟨ha,hb⟩ := h.shared j (nz j hj)
    apply column_rigid (M j) (N j) (fun k => d k / d j) (l.tp j ha) (s.tp j hb)
    · intro k
      rw [norm_div, (mem j).mp hj]
      exact (div_le_one pos).mpr (bound k)
    · simp only [div_eq_inv_mul, mul_smul, ← Finset.smul_sum]
      have he := h.gram j (nz j hj)
      simp only [← Finset.smul_sum] at he
      rw [he, smul_smul, inv_mul_cancel₀ (nz j hj), one_smul]
  refine ⟨S, ⟨p, (mem p).mpr rfl⟩, fun j hj => h.shared j (nz j hj), ?_, ?_⟩
  · intro j hj k hk r
    apply (rigid j hj k r).2
    rw [norm_div, (mem j).mp hj]
    exact (div_lt_one pos).mpr ((bound k).lt_of_ne (mt (mem k).mpr hk))
  · intro j hj k hk r
    apply phase_action _ _ _ _ (rigid j hj k r).1
    rw [norm_div, (mem j).mp hj, (mem k).mp hk, div_self pos.ne']

end QuantumFlags
