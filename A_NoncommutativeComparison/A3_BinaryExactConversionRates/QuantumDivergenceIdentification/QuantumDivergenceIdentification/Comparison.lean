import QuantumDivergenceIdentification.Extremes

noncomputable section
namespace QuantumDivergenceIdentification
open DivergenceBarycenter NestOrder Set
open scoped ENNReal

variable {A : Type*} [AddCommMonoid A] {P : Law A} (p : Process P) (u : A)
abbrev face := spectrum (system p u) (boundary p u)


theorem test_iff (y : p.domain u) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal r ≤ NestOrder.span P u y.val ↔ ∀ k : face p u, r * k.val y ≤ 1 := by
  have e := (p.inside u).test (y := y) (x := p.unit u)
    (p.universal u) ⟨1,by rw [one_smul]; exact p.refl _⟩ hr
  have a := extreme_tests p u
  constructor
  · intro h k
    have d := a.laws k
    have f : k.val ∈ normalized (p.moves u) (p.unit u) :=
      ⟨d.2,d.1.nonneg,d.1.prod,d.1.mono⟩
    exact ((e.mp h) ⟨_,f⟩).trans_eq d.2
  · intro h
    apply (boundary_test p u (p.unit u) y hr ⟨1,by rw [one_smul]; exact p.refl _⟩).mpr
    intro g hg
    have ge : normalize (system p u) g = g := by
      ext x
      exact (congrArg (g x / ·) hg.1.1).trans (div_one _)
    have mem : g ∈ face p u := subset_closure ⟨g,hg,ge⟩
    exact (h ⟨g,mem⟩).trans_eq hg.1.1.symm

theorem strict_iff (y : p.domain u) :
    1 < NestOrder.span P u y.val ↔ ∀ k : face p u, k.val y < 1 := by
  constructor
  · intro h k
    obtain ⟨r,_,a,b⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
    rw [ENNReal.one_lt_ofReal] at a
    have e := (test_iff p u y (zero_lt_one.trans a)).mp b.le k
    by_contra! hy
    nlinarith
  intro h
  have e : ∃ r : ℝ, 1 < r ∧ ∀ k : face p u, r * k.val y ≤ 1 := by
    by_cases ne : Nonempty (face p u)
    · let _ : CompactSpace (face p u) := isCompact_iff_compactSpace.mp (extreme_tests p u).compact
      obtain ⟨k,_,hk⟩ := isCompact_univ.exists_isMaxOn univ_nonempty (coord (K := face p u) y).continuous.continuousOn
      refine ⟨2-k.val y,by linarith [h k],fun j => ?_⟩
      have le : j.val y ≤ k.val y := hk (mem_univ j)
      nlinarith [h k,sq_nonneg (1-k.val y)]
    exact ⟨2,by norm_num,fun k => (ne ⟨k⟩).elim⟩
  obtain ⟨r,a,b⟩ := e
  exact lt_of_lt_of_le (ENNReal.one_lt_ofReal.mpr a)
    ((test_iff p u y (zero_lt_one.trans a)).mpr b)

theorem weak_iff (y : p.domain u) :
    1 ≤ NestOrder.span P u y.val ↔ ∀ k : face p u, k.val y ≤ 1 := by
  simpa using test_iff p u y one_pos

end QuantumDivergenceIdentification
