import QuantumSpectral.FarThreshold

noncomputable section
namespace QuantumSpectral
open Matrix Set
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius
variable {m : ℕ} {T E : Set (Space m)}

theorem polynomial_hull_compact (ce : IsCompact E) : IsCompact (hull E) := by
  have closed : IsClosed (hull E) := by
    apply isClosed_of_closure_subset
    intro X hx p hp b hb
    have sub : hull E ⊆ {Y | ‖p Y‖ ≤ b} := fun _ hy => hy p hp b hb
    exact closure_minimal sub (isClosed_le hp.cont.norm continuous_const) hx
  obtain ⟨R,hR⟩ := ce.isBounded.exists_norm_le
  apply (isCompact_closedBall (0 : Space m) ((m:ℝ) * |R|)).of_isClosed_subset closed
  intro X hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact hull_norm (abs_nonneg R) (fun Z hz => (hR Z hz).trans (le_abs_self _)) X hx

theorem bareRegion_trace (ht : StateFamily T) {G : Space m} (h : G ∈ bareRegion T) :
    G.trace.re ≤ 1 := by
  obtain ⟨⟨Y,hy⟩,le⟩ := h.2 1 _ (trial_trace m 1)
  simpa only [pow_one,(ht.2 Y hy).2,Complex.one_re] using le

theorem bareRegion_grams (ht : StateFamily T) (ct : IsCompact T) :
    bareRegion T = (fun X : Space m => X * Xᴴ) '' hull (gramSet T) := by
  have pos : ∀ Y ∈ T, Y.PosSemidef := fun Y hy => (ht.2 Y hy).1
  ext G
  constructor
  · rintro ⟨hg,tr⟩
    obtain ⟨X,hx⟩ := gram_root hg
    refine ⟨X,(gram_hull ht.1 ct pos).mpr ?_,hx⟩
    rwa [hx]
  · rintro ⟨X,hx,rfl⟩
    exact ⟨posSemidef_self_mul_conjTranspose _,(gram_hull ht.1 ct pos).mp hx⟩

theorem bareRegion_compact (ht : StateFamily T) (ct : IsCompact T) :
    IsCompact (bareRegion T) := by
  rw [bareRegion_grams ht ct]
  apply (polynomial_hull_compact (compact_grams ct (fun Y hy => (ht.2 Y hy).1))).image
  simp only [← Matrix.star_eq_conjTranspose]
  exact continuous_id.mul continuous_id.star

end QuantumSpectral

#print axioms QuantumSpectral.polynomial_hull_compact
#print axioms QuantumSpectral.bareRegion_trace
#print axioms QuantumSpectral.bareRegion_grams
#print axioms QuantumSpectral.bareRegion_compact
