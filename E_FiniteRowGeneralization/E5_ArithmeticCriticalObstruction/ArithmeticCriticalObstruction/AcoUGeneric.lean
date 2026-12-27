import AcoTCurve

namespace ArithmeticCriticalObstruction
open Set Filter Topology

theorem curve_ring_countable (S : Set ℝ) (hs : S.Countable) : Countable (Subring.closure S) := by
  let : Countable S := hs.to_subtype
  let f : MvPolynomial S ℤ →+* ℝ := (MvPolynomial.aeval (Subtype.val : S → ℝ)).toRingHom
  have h : Subring.closure S ≤ f.range := by
    apply Subring.closure_le.mpr
    intro x hx
    exact ⟨MvPolynomial.X ⟨x,hx⟩,MvPolynomial.aeval_X (Subtype.val : S → ℝ) ⟨x,hx⟩⟩
  exact ((countable_range f).mono h).to_subtype

theorem curve_generic (S : Set ℝ) (hs : S.Countable) :
    ∃ (x : ℝ) (xs : ℕ → ℝ), x ∈ CurveNo ∧ (∀ n, xs n ∈ CurveYes) ∧
      Tendsto xs atTop (nhds x) ∧ ¬ IsAlgebraic (Subring.closure S) x := by
  let := curve_ring_countable S hs
  have h : ¬ CurveNo ⊆ {x : ℝ | IsAlgebraic (Subring.closure S) x} :=
    fun h' => curve_uncountable ((Algebraic.countable (Subring.closure S) ℝ).mono h')
  obtain ⟨x,hx,ha⟩ := Set.not_subset.mp h
  have hb : x ∈ CurveBand := by rw [curve_split]; exact Or.inr hx
  obtain ⟨xs,hs',ht⟩ := mem_closure_iff_seq_limit.mp (curve_dense hb)
  exact ⟨x,xs,hx,hs',ht,ha⟩

theorem basic_relation {S : Set ℝ} {x : ℝ} (hx : ¬ IsAlgebraic (Subring.closure S) x)
    (xs : ℕ → ℝ) (p : Polynomial (Subring.closure S))
    (he : (p.map (Subring.closure S).subtype).eval x = 0) :
    ∀ n, (p.map (Subring.closure S).subtype).eval (xs n) = 0 := by
  have hp : p = 0 := by
    by_contra hn
    apply hx
    refine ⟨p,hn,?_⟩
    rw [Polynomial.aeval_def]
    rw [Polynomial.eval_map] at he
    exact he
  simp [hp]

end ArithmeticCriticalObstruction

