import QuantumFlags.ChannelExclusion
import QuantumFlags.ClosedFlow

noncomputable section
namespace QuantumFlags
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker
variable {I O J R : Type*} [Fintype I] [DecidableEq I] [Fintype O]
  [Fintype J] [DecidableEq J] [Fintype R]

/-- A row in support coordinates. Only occupied columns require an isometry. -/
structure FlagRow (a : J → ℝ) (X : Matrix I I ℂ) (U : Matrix O O ℂ)
    (M : J → J → R → Matrix O I ℂ) : Prop where
  weights : ∀ j, 0 ≤ a j
  positive : X.PosSemidef
  sourceMass : X.trace = 1
  targetMass : U.trace = 1
  tp : ∀ j, 0 < a j → ∑ k, ∑ r, (M j k r)ᴴ * M j k r = 1
  output : ∀ k, ∑ j, a j • (∑ r, M j k r * X * (M j k r)ᴴ) = a k • U

omit [DecidableEq J] in
theorem flag_flux (a : J → ℝ) (X : Matrix I I ℂ) (U : Matrix O O ℂ)
    (M : J → J → R → Matrix O I ℂ) (h : FlagRow a X U M) (j : J) :
    ∑ k, (a j • ∑ r, M j k r * X * (M j k r)ᴴ).trace.re = a j := by
  rcases (h.weights j).eq_or_lt with e|e
  · simp [← e]
  have hm : (∑ k, ∑ r, (M j k r * X * (M j k r)ᴴ).trace) = 1 := by
    simp_rw [Matrix.trace_mul_cycle (M j _ _) X]
    simp only [← Matrix.trace_sum, ← Matrix.sum_mul, h.tp j e, Matrix.one_mul, h.sourceMass]
  simp only [Matrix.trace_smul, Matrix.trace_sum, ← Complex.re_sum, Complex.real_smul,
    ← Finset.mul_sum, hm, mul_one, Complex.ofReal_re]

omit [DecidableEq I] [Fintype O] in
theorem phase_action (A B : Matrix O I ℂ) (X : Matrix I I ℂ) (t : ℂ)
    (e : A = t • B) (u : ‖t‖ = 1) : A * X * Aᴴ = B * X * Bᴴ := by
  have ht : t * star t = 1 := by
    change t * (starRingEnd ℂ) t = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, u]
    norm_num
  rw [e, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, ht, one_smul]

/-- Restrict a row to any closed set of occupied labels, with no inflow assumption. -/
theorem restricted_row (a : J → ℝ) (X : Matrix I I ℂ) (U : Matrix O O ℂ)
    (M : J → J → R → Matrix O I ℂ) (h : FlagRow a X U M)
    (S : Finset J) (active : ∀ j ∈ S, 0 < a j)
    (closed : ∀ j ∈ S, ∀ k ∉ S, ∀ r, M j k r = 0) :
    (∀ j : S, ∑ k : S, ∑ r, (M j k r)ᴴ * M j k r = 1) ∧
    (∀ k : S, ∑ j : S, a j • (∑ r, M j k r * X * (M j k r)ᴴ) = a k • U) := by
  constructor
  · intro j
    rw [Finset.sum_coe_sort S (fun k => ∑ r, (M j k r)ᴴ * M j k r), ← h.tp j (active j j.property)]
    refine Finset.sum_subset (Finset.subset_univ S) ?_
    intro k _ hk
    simp [closed j j.property k hk]
  · intro k
    let f := fun j k => a j • (∑ r, M j k r * X * (M j k r)ᴴ)
    have hf (j k) : (f j k).PosSemidef := by
      apply PosSemidef.smul _ (h.weights j)
      apply Matrix.nonneg_iff_posSemidef.mp
      exact Finset.sum_nonneg fun r _ => (h.positive.mul_mul_conjTranspose_same _).nonneg
    rw [Finset.sum_coe_sort S (fun j => a j • (∑ r, M j k r * X * (M j k r)ᴴ))]
    refine closed_flow a U f S h.targetMass hf (flag_flux a X U M h) h.output ?_ k k.property
    intro j hj l hl
    simp [f, closed j hj l hl]

omit [Fintype J] [DecidableEq J] [Fintype O] in
theorem normalize_row (a : J → ℝ) (S : Finset J) (ne : S.Nonempty)
    (act : ∀ j ∈ S, 0 < a j) (f : S → S → Matrix O O ℂ) (U : Matrix O O ℂ)
    (out : ∀ k : S, ∑ j : S, a j • f j k = a k • U) :
    ∃ b : S → ℝ, (∀ j, 0 < b j) ∧ ∑ j, b j = 1 ∧
      ∀ k, ∑ j, b j • f j k = b k • U := by
  have pos := Finset.sum_pos act ne
  refine ⟨fun j => (∑ i ∈ S, a i)⁻¹ * a j,
    fun j => mul_pos (inv_pos.mpr pos) (act j j.property), ?_, ?_⟩
  · rw [← Finset.mul_sum, Finset.sum_coe_sort, inv_mul_cancel₀ pos.ne']
  · intro k
    simp only [mul_smul, ← Finset.smul_sum, out k]

end QuantumFlags
