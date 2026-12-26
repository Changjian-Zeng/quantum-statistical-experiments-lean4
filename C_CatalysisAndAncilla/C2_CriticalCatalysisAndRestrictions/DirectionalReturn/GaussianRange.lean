import GaussianRatio

noncomputable section
namespace GaussianRange
open Real LatticeReturn AuxiliaryRadius FlagCriteria.Radius
set_option maxHeartbeats 2000000

variable {C D : Step} {J : ℝ}

def gain (C D : Step) (J : ℝ) (d : ℕ) : Prop :=
  ∃ A : ℝ, 0 < A ∧
    IsLeast (values (C.variance 0) (D.variance 0) A) (exp ((d:ℝ)*J)) ∧
    (∀ a : ℝ, 0 ≤ a →
      IsLeast (values (C.variance 0) (D.variance 0) a) (exp ((d:ℝ)*J)) → a = A) ∧
    lowerCuts C.diagonal D.diagonal d A ∧ classicalUpper C.diagonal D.diagonal d A ∧
    radiusLimit C.diagonal D.diagonal d A

theorem fixed_gain (h : Contact C D J) (hj : 0 < J) (d : ℕ) (hd : 0 < d)
    (lt : (d:ℝ)*J < log (√(D.variance 0 / C.variance 0))) : gain C D J d := by
  have p := mul_pos (Nat.cast_pos.mpr hd : 0 < (d:ℝ)) hj
  have v := C.variance_pos 0
  have ha := positive v h.spread p lt
  have hb := critical v h.spread p lt
  refine ⟨_,ha,(minimum_iff v h.spread).mpr hb,?_,lower_all h d,upper_all h hj d hd,physical h hj d hd⟩
  exact fun a x y => (unique_radius v h.spread p lt).unique ⟨x,(minimum_iff v h.spread).mp y⟩ ⟨ha.le,hb⟩

theorem all_gains (h : Contact C D J) (hj : 0 < J) (k : ℕ)
    (level : log (√(D.variance 0 / C.variance 0)) = J*((k:ℝ)-1/2)) :
    ∀ d : ℕ, 1 ≤ d → d < k → gain C D J d := by
  intro d hd hk
  apply fixed_gain h hj d hd
  rw [level,mul_comm J]
  apply mul_lt_mul_of_pos_right _ hj
  have z : (d:ℝ)+1 ≤ (k:ℝ) := by exact_mod_cast (show d+1 ≤ k from hk)
  linarith

open LatticeReturn.Family

theorem concrete (k : ℕ) (hk : 2 ≤ k) :
    ∃ (B : ℕ) (a : ℝ) (hb : 1 < (B:ℝ)) (ha : 0 < a) (ha' : a < 1),
      let C := spread B a hb ha ha'
      Contact C base cost ∧ C.variance 0 = target k ∧
      (∀ d : ℕ, 1 ≤ d → d < k → gain C base cost d) ∧
      PairUpper C.diagonal base.diagonal (k-1) (radius (target k) (1/2) cost) ∧
      radiusLimit C.diagonal base.diagonal (k-1) (radius (target k) (1/2) cost) := by
  obtain ⟨B,a,hb,ha,ha',c,u,up,e⟩ := GaussianCuts.concrete_limit k hk
  exact ⟨B,a,hb,ha,ha',c,u,all_gains c cost_pos k (by rw [base_var,u,target_eq]),up,e⟩

end GaussianRange
