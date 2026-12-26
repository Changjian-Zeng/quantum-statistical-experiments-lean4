import GaussianTranslation
noncomputable section
namespace GaussianRange
open Real Set
set_option maxHeartbeats 1800000

variable {u v B A r s : ℝ}

theorem witness (hu : 0 < u) (hv : u < v) (hs : 0 ≤ s) (h : s < A)
    (neg : ¬ Uniform r u v B A) :
    ∃ R ε : ℝ, 0 < ε ∧ ∀ (D : Finset ℤ) (p y : ℤ → ℝ),
      (∀ i ∈ D, 0 ≤ p i) → (∀ i ∈ D, |y i| ≤ s) → 0 < ∑ i ∈ D, p i →
      ∃ x : ℝ, |x| ≤ R ∧ ε * (∑ i ∈ D, p i) ≤
        ∑ i ∈ D, p i * kernel u v B (x - y i) := by
  obtain ⟨L,S,hS,hL,hw⟩ := shifted hu hv hs h neg
  let f : ℝ → ℝ := fun z => ∑ t ∈ S, L (graph r u v B (z+t))
  have cf : Continuous f := by
    apply continuous_finsetSum
    intro t _
    have q : Continuous (graph r u v B) :=
      continuous_iff_continuousAt.mpr fun z => (graph_analytic _ _ _ _ z).continuousAt
    exact L.continuous.comp (q.comp (continuous_id.add continuous_const))
  obtain ⟨a,ha,least⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (neg_le_self hs)) cf.continuousOn
  have fa : 0 < f a := hw ⟨a,ha⟩
  have lp : 0 < L 1 := by
    have e := hL (-1) (by intro x; simp)
    rw [map_neg] at e
    linarith
  have card : 0 < (S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  let ε := f a / (S.card * L 1)
  let R := r + ∑ t ∈ S, |t|
  refine ⟨R,ε,div_pos fa (mul_pos card lp),?_⟩
  intro D p y hp hy mass
  by_contra! bad
  let F (t : ℝ) : C(Band r,ℝ) :=
    ∑ i ∈ D, p i • graph r u v B (y i+t)
  let q := ε * ∑ i ∈ D, p i
  have up (t : ℝ) (ht : t ∈ S) : L (F t) < q * L 1 := by
    have e : StrictNegative (F t - q • 1) := by
      intro x
      have hh : |(x:ℝ)-t| ≤ R := (abs_sub _ _).trans (add_le_add
        (abs_le.mpr x.property) (Finset.single_le_sum (f:=fun j => |j|)
          (fun _ _ => abs_nonneg _) ht))
      have d := bad ((x:ℝ)-t) hh
      rw [ContinuousMap.sub_apply,sub_neg,ContinuousMap.smul_apply,ContinuousMap.one_apply,
        smul_eq_mul,mul_one]
      unfold F q
      simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
      convert d using 1
      apply Finset.sum_congr rfl
      intro i _
      unfold graph
      simp only [ContinuousMap.coe_mk]
      rw [show (x:ℝ) - (y i+t) = (x:ℝ)-t-y i by ring]
    have v := hL _ e
    rwa [map_sub,map_smul,smul_eq_mul,sub_neg] at v
  have total := Finset.sum_lt_sum_of_nonempty hS up
  have identity : (∑ t ∈ S, q*L 1) = (∑ i ∈ D, p i)*f a := by
    rw [Finset.sum_const,nsmul_eq_mul]
    unfold q ε
    field_simp
  rw [identity] at total
  simp only [F,map_sum,map_smul,smul_eq_mul] at total
  rw [Finset.sum_comm,Finset.sum_mul] at total
  apply total.not_ge
  apply Finset.sum_le_sum
  intro i hi
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (least (abs_le.mp (hy i hi))) (hp i hi)

end GaussianRange
