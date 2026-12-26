import SymmetricReturn.Existence

noncomputable section
namespace SymmetricReturn
open Real AuxiliaryRadius LatticeReturn FlagCriteria.Radius
variable {m : ℕ} {A u v B : ℝ}

/-- A nonnegative finite sum suffices. Zero terms are removed before reflection. -/
theorem positive_comparison {p y : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hy : ∀ i, 0 < p i → |y i| ≤ A)
    (neg : ∀ x : ℝ, ∑ i, p i * difference u v B (x-y i) < 0) :
    ∃ (r : ℕ) (P : Profile r), (∀ i, 0 < P.p i) ∧ P.bound A ∧ P.strict u v B := by
  let s := Finset.univ.filter (fun i => 0 < p i)
  let e := s.equivFin.symm
  have pos (i) : 0 < p (e i) := (Finset.mem_filter.mp (e i).property).2
  refine ⟨s.card+s.card,?_⟩
  apply reflect_sum (p:=fun i => p (e i)) (y:=fun i => y (e i)) pos (fun i => hy _ (pos i))
  intro x
  have eq := Equiv.sum_comp e (fun i : s => p i * difference u v B (x-y i))
  rw [Finset.sum_coe_sort s (fun i => p i * difference u v B (x-y i))] at eq
  refine eq.trans_lt (lt_of_eq_of_lt ?_ (neg x))
  exact Finset.sum_filter_of_ne (fun i _ hne => lt_of_le_of_ne (hp i)
    (fun he => hne (by rw [← he,zero_mul])))

def approximable (u v B A : ℝ) : Prop :=
  ∀ R : ℝ, A < R → ∃ (r : ℕ) (p y : Fin r → ℝ), (∀ i, 0 ≤ p i) ∧
    (∀ i, 0 < p i → |y i| ≤ R) ∧ ∀ x : ℝ, ∑ i, p i * difference u v B (x-y i) < 0

theorem Profile.approx (P : Profile m) (h : P.strict u v B) (hy : P.bound A) :
    approximable u v B A := by
  intro R hr
  refine ⟨m,P.p,P.y,P.nonneg,fun i _ => (hy i).trans hr.le,?_⟩
  intro x
  have g := sub_neg.mpr (h x)
  unfold mix at g
  rw [Finset.mul_sum,← Finset.sum_sub_distrib] at g
  apply lt_of_eq_of_lt _ g
  apply Finset.sum_congr rfl
  intro i _
  unfold difference
  ring

variable {C D : Step} {J : ℝ} {d : ℕ}

theorem upper_of_approx (h : Contact C D J)
    (ha : approximable (C.variance 0) (D.variance 0) ((d:ℝ)*J) A) :
    classicalUpper C.diagonal D.diagonal d A := by
  intro b hb
  obtain ⟨m,p,y,hp,hy,neg⟩ := ha (A/2+b) (by linarith)
  obtain ⟨_,P,pos,bound,cmp⟩ := positive_comparison hp hy neg
  exact P.upper h pos bound cmp b (by linarith)

theorem limit_of_approx (h : Contact C D J)
    (ha : approximable (C.variance 0) (D.variance 0) ((d:ℝ)*J) A)
    (lo : lowerCuts C.diagonal D.diagonal d A) :
    radiusLimit C.diagonal D.diagonal d A :=
  radius_of_cuts _ _ _ lo (upper_of_approx h ha)

end SymmetricReturn
