import AcoProjection
import AcoTAxis

namespace ArithmeticCriticalObstruction
open Filter Topology

abbrev Coord := Bool × Bool × Site × Site

def entryAt (z : ℝ) (c : Coord)
    (f : ℝ → ℝ → Bool → Bool → QCert.Sq Site := experiment)
    (inv : ℝ → ℝ := Inv.inv) : ℝ :=
  (f 2 (inv z) c.1 c.2.1 c.2.2.1 c.2.2.2).re

theorem entry_axis :
    ∃ (Q : Polynomial ℝ) (P : Coord → Polynomial ℝ),
    ∀ z ∈ CurveBand, Q.eval z ≠ 0 ∧ ∀ i, entryAt z i = (P i).eval z / Q.eval z := by
  obtain ⟨Q,P,_,_,h⟩ := axis_forms
  refine ⟨Q,fun c => P c.1 c.2.1 c.2.2.1 c.2.2.2,fun z hz => ?_⟩
  obtain ⟨hq,he⟩ := h z (lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _) hz.1)
  exact ⟨hq.ne',fun i => by simp only [entryAt, he, Complex.ofReal_re]⟩

variable {A : Type} [CommRing A] {S : Set ℝ} {x : ℝ} {xs : ℕ → ℝ}
    {f : A →+* ℝ} {g : ℕ → A →+* ℝ}

theorem eval_lift (hc : Preserves S f g) (ha : ∃ a, f a = x ∧ ∀ n, g n a = xs n)
    (p : Polynomial ℝ) (hp : Set.range p.coeff ⊆ S) :
    ∃ b, f b = p.eval x ∧ ∀ n, g n b = p.eval (xs n) := by
  obtain ⟨a,h,k⟩ := ha
  choose c u v using fun j => hc (p.coeff j) (hp ⟨j,rfl⟩)
  refine ⟨∑ j ∈ Finset.range (p.natDegree+1), c j * a^j,?_,fun n => ?_⟩
  · simp only [Polynomial.eval_eq_sum_range, map_sum,map_mul,map_pow,u,h]
  · simp only [Polynomial.eval_eq_sum_range, map_sum,map_mul,map_pow,v,k]

theorem eval_ratio (hc : Preserves S f g) (ha : ∃ a, f a = x ∧ ∀ n, g n a = xs n)
    (h0 : ∀ b, f b = 0 → ∀ᶠ n in atTop, g n b = 0)
    (p q : Polynomial ℝ) (hp : Set.range p.coeff ⊆ S) (hq : Set.range q.coeff ⊆ S)
    (hn : ∀ n, q.eval (xs n) ≠ 0) {w : A}
    (hw : f w = p.eval x / q.eval x) (hx : q.eval x ≠ 0) :
    ∀ᶠ n in atTop, g n w = p.eval (xs n) / q.eval (xs n) := by
  obtain ⟨a,ea,ga⟩ := eval_lift hc ha p hp
  obtain ⟨b,eb,gb⟩ := eval_lift hc ha q hq
  have h : f (w*b-a) = 0 := by rw [map_sub,map_mul,ea,eb,hw,div_mul_cancel₀ _ hx,sub_self]
  filter_upwards [h0 _ h] with n he
  rw [map_sub,map_mul,ga,gb,sub_eq_zero] at he
  exact (eq_div_iff (hn n)).mpr he

end ArithmeticCriticalObstruction

