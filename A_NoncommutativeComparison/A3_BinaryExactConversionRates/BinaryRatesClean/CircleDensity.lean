import ShearData
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

noncomputable section
namespace SphereCalculus
open Matrix

def circlePoint (z : ℂ) (b : Bool) : ℂ := if b then z else star z

theorem circle_poly {s : Set ℂ} {f : C(s, ℂ)}
    (h : f ∈ (polynomialFunctions s).starClosure) :
    ∃ P : MvPolynomial Bool ℂ, ∀ z : s, MvPolynomial.eval (circlePoint z) P = f z := by
  rw [polynomialFunctions.starClosure_eq_adjoin_X] at h
  induction h using Algebra.adjoin_induction with
  | mem f hf =>
    push _ ∈ _ at hf
    rw [star_eq_iff_star_eq, eq_comm (b := f)] at hf
    obtain (rfl | rfl) := hf
    · refine ⟨MvPolynomial.X true, ?_⟩
      intro z
      rw [MvPolynomial.eval_X, Polynomial.toContinuousMapOnAlgHom_apply,
        Polynomial.toContinuousMapOn_X_eq_restrict_id]
      rfl
    · refine ⟨MvPolynomial.X false, ?_⟩
      intro z
      rw [MvPolynomial.eval_X, Polynomial.toContinuousMapOnAlgHom_apply,
        Polynomial.toContinuousMapOn_X_eq_restrict_id]
      rfl
  | algebraMap r =>
    refine ⟨MvPolynomial.C r, fun z => ?_⟩
    rw [MvPolynomial.eval_C]
    rfl
  | add f g _ _ hf hg =>
    obtain ⟨P, hp⟩ := hf
    obtain ⟨Q, hq⟩ := hg
    exact ⟨P + Q, fun z => by rw [map_add, hp, hq, ContinuousMap.add_apply]⟩
  | mul f g _ _ hf hg =>
    obtain ⟨P, hp⟩ := hf
    obtain ⟨Q, hq⟩ := hg
    exact ⟨P * Q, fun z => by rw [map_mul, hp, hq, ContinuousMap.mul_apply]⟩

theorem circle_sum (P : MvPolynomial Bool ℂ) :
    ∃ (n : ℕ) (a : Fin n → ℂ) (j k : Fin n → ℕ), ∀ z : ℂ,
      (∑ i, a i * z ^ j i * (star z) ^ k i) = MvPolynomial.eval (circlePoint z) P := by
  let e := (Fintype.equivFin ↥P.support).symm
  refine ⟨_, fun i => P.coeff (e i).val, fun i => (e i).val true,
    fun i => (e i).val false, fun z => ?_⟩
  have q (v : Bool →₀ ℕ) :
      MvPolynomial.eval (circlePoint z) (MvPolynomial.monomial v (P.coeff v)) =
        P.coeff v * z ^ v true * (star z) ^ v false := by
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp),
      Fintype.prod_bool, mul_assoc]
    rfl
  conv_rhs => rw [MvPolynomial.as_sum P, map_sum, ← Finset.sum_attach]
  simp_rw [q]
  exact e.sum_comp (fun v => P.coeff v.val * z ^ v.val true * (star z) ^ v.val false)

theorem circle_density (g : (Unit → ℂ) → ℝ) (b : Continuous g) (ε : ℝ) (e : 0 < ε) :
    ∃ (n : ℕ) (a : Fin n → ℂ) (j k : Fin n → ℕ), ∀ w : Unit → ℂ, star w ⬝ᵥ w = 1 →
      ‖(∑ i, a i * w () ^ j i * (star (w ())) ^ k i) - (g w : ℂ)‖ < ε := by
  let s := Metric.sphere (0 : ℂ) 1
  let _ : CompactSpace s := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let G : C(s, ℂ) := ⟨fun z => (g (fun _ => z.val) : ℂ),
    Complex.continuous_ofReal.comp (b.comp (continuous_pi fun _ => continuous_subtype_val))⟩
  have d : G ∈ closure ((polynomialFunctions s).starClosure : Set C(s, ℂ)) := by
    change G ∈ (polynomialFunctions s).starClosure.topologicalClosure
    rw [polynomialFunctions.starClosure_topologicalClosure]
    trivial
  obtain ⟨f, hf, t⟩ := Metric.mem_closure_iff.mp d ε e
  obtain ⟨P, hp⟩ := circle_poly hf
  obtain ⟨n, a, j, k, r⟩ := circle_sum P
  refine ⟨n, a, j, k, fun w u => ?_⟩
  have p : ‖w ()‖ ^ 2 = 1 := by
    simpa only [dotProduct, Fintype.sum_unique, Pi.star_apply, norm_mul, norm_star,
      norm_one, sq] using congrArg norm u
  have m : w () ∈ s := by
    rw [Metric.mem_sphere, dist_zero_right]
    nlinarith [norm_nonneg (w ())]
  let z : s := ⟨w (), m⟩
  have v : (fun _ : Unit => z.val) = w := by funext i; cases i; rfl
  have rG : G z = (g w : ℂ) := by
    change (g (fun _ => z.val) : ℂ) = _
    rw [v]
  rw [r, hp z, ← rG, ← dist_eq_norm]
  exact (ContinuousMap.dist_apply_le_dist z).trans_lt (by rw [dist_comm]; exact t)

end SphereCalculus

#print axioms SphereCalculus.circlePoint
#print axioms SphereCalculus.circle_poly
#print axioms SphereCalculus.circle_sum
#print axioms SphereCalculus.circle_density
