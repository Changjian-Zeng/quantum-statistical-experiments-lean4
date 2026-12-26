import QuantumSpectral.MomentSparse

/-! A common nonzero trace saves one point in the finite representation. -/
namespace QuantumSpectral
open Matrix Set
open scoped MatrixOrder ComplexOrder

private theorem moment_trace_drop {β : Type} [Fintype β] {S : Set (Mat β)}
    (ne : S.Nonempty) {a : ℂ} (ha : a ≠ 0) (ht : ∀ X ∈ S, X.trace = a) :
    Module.finrank ℂ (vectorSpan ℂ S) + 1 ≤ Module.finrank ℂ (Submodule.span ℂ S) := by
  have tr : vectorSpan ℂ S ≤ LinearMap.ker (traceLinearMap β ℂ ℂ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨X, hx, Y, hy, rfl⟩
    change (X - Y).trace = 0
    rw [trace_sub, ht X hx, ht Y hy, sub_self]
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge (moment_direction_le S) ?_
  intro bad
  obtain ⟨X, hx⟩ := ne
  have e : X.trace = 0 := tr (bad (Submodule.subset_span hx))
  exact ha ((ht X hx).symm.trans e)

theorem moment_sharp {d : ℕ} {G : Set (Space d)} {W : Submodule ℂ (Space d)}
    (hG : G ⊆ (W : Set (Space d))) {P : Mat (Fin d × Fin d)}
    (hP : P ∈ convexHull ℝ ((fun g => vecMulVec (flat g) (star (flat g))) '' G))
    (hm : ∃ a : ℝ, a ≠ 0 ∧ ∀ g ∈ G, sq g = a) :
    ∃ F : Finset (Space d), (F : Set (Space d)) ⊆ G ∧
      F.card ≤ (Module.finrank ℂ W)^2 ∧
      P ∈ convexHull ℝ ((fun g => vecMulVec (flat g) (star (flat g))) '' (F : Set (Space d))) := by
  let R := fun g : Space d => vecMulVec (flat g) (star (flat g))
  obtain ⟨a, ha, h⟩ := hm
  have ht : ∀ X ∈ R '' G, X.trace = (a : ℂ) := by
    rintro _ ⟨g, hg, rfl⟩
    rw [show R g = vecMulVec (flat g) (star (flat g)) from rfl,
      trace_vecMulVec, dotProduct_comm, flat_dot]
    exact Complex.ext (h g hg)
      (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self g).trace_nonneg).2.symm
  have ne : (R '' G).Nonempty := (convexHull_nonempty_iff (𝕜 := ℝ)).mp ⟨P, hP⟩
  obtain ⟨F, sub, le, mem⟩ := finite_moment_support
    (fun g _ => (posSemidef_vecMulVec_self_star (flat g)).isHermitian) hP
  exact ⟨F, sub, le.trans ((moment_trace_drop ne (Complex.ofReal_ne_zero.mpr ha) ht).trans
    (moment_rank_span hG)), mem⟩

end QuantumSpectral
