import LpiReesLift

namespace LocalPolynomialInterpolation
open Finset MvPolynomial MonomialOrder SymmetricCondition

variable {σ ι : Type} [Fintype σ] [Fintype ι]
local notation "Mono" => ReesVar σ ι →₀ ℕ
local notation "Poly" => MvPolynomial (ReesVar σ ι) ℂ

omit [Fintype σ] in
theorem rees_tag_degree (g : ι → MvPolynomial σ ℂ) {e : ℕ}
    (hg : ∀ i, (g i).IsHomogeneous e) (b : ι →₀ ℕ) :
    (∏ j, g j ^ b j).IsHomogeneous (e * b.degree) := by
  rw [Finsupp.degree_eq_sum,mul_sum]
  exact IsHomogeneous.prod univ _ _ (fun i _ => (hg i).pow _)

theorem rees_witness (s : Finset σ) (g : ι → MvPolynomial σ ℂ) {e n D : ℕ}
    (hg : ∀ i, (g i).IsHomogeneous e) (p : MvPolynomial σ ℂ)
    (hp : p.IsHomogeneous n) (hj : p ∈ (Ideal.span (Set.range g))^D) :
    ∃ f : Poly, reesShape s e n D f ∧ (∀ d ∈ f.support, reesT d = 0) ∧
      aeval (ReesSub g) f = p := by
  classical
  obtain ⟨q,hq,he⟩ := (Ideal.mem_span_pow_iff_exists_isHomogeneous g p).mp hj
  let v (b : ι →₀ ℕ) := q.coeff b
  let t (b : ι →₀ ℕ) := (v b).support.filter (fun a => a.degree + e*b.degree = n)
  let f (b : ι →₀ ℕ) (a : σ →₀ ℕ) := monomial (ReesWord s 0 a b) ((v b).coeff a)
  refine ⟨∑ b ∈ q.support, ∑ a ∈ t b, f b a,?_,?_,?_⟩
  · apply rees_shape_sum
    intro b hb
    apply rees_shape_sum
    intro a ha x hx
    rw [mem_singleton.mp (support_monomial_subset hx)]
    obtain ⟨ht,_,hv,hu,hv',_⟩ := rees_word s 0 a b
    refine ⟨hv',?_,?_⟩
    · unfold reesDegree
      rw [hv,hu]
      exact (mem_filter.mp ha).2
    · unfold reesLevel
      rw [ht,hu,zero_add,Finsupp.degree_eq_weight_one]
      exact hq (mem_support_iff.mp hb)
  · intro d hd
    obtain ⟨b,_,hbd⟩ := mem_biUnion.mp (MvPolynomial.support_sum hd)
    obtain ⟨a,_,had⟩ := mem_biUnion.mp (MvPolynomial.support_sum hbd)
    rw [mem_singleton.mp (support_monomial_subset had)]
    exact (rees_word s 0 a b).1
  have h : homogeneousComponent n p = p := by
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule n p).mpr hp),ite_eq_left rfl]
  refine Eq.trans ?_ h
  rw [← he]
  conv_rhs => rw [q.as_sum]
  rw [map_sum,map_sum,map_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  change _ = homogeneousComponent n (v b * _)
  conv_rhs => rw [(v b).as_sum]
  unfold t
  rw [map_sum,sum_mul,map_sum,Finset.sum_filter]
  refine sum_congr rfl fun a _ => ?_
  have hh := (isHomogeneous_monomial ((v b).coeff a) (rfl : a.degree = a.degree)).mul
    (rees_tag_degree g hg b)
  rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hh),
    rees_eval_word s 0 g a b ((v b).coeff a)]
  simp only [eq_comm (a := n)]

end LocalPolynomialInterpolation
