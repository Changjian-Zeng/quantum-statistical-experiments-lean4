import SymmetricReturn.Core

noncomputable section
namespace SymmetricReturn
open LatticeReturn Real AuxiliaryRadius
variable {m : ℕ} {u v B A : ℝ}

def difference (u v B x : ℝ) := curve u x - exp B * curve v x

theorem reflect_sum {p y : Fin m → ℝ} (hp : ∀ i, 0 < p i)
    (hy : ∀ i, |y i| ≤ A)
    (neg : ∀ x : ℝ, ∑ i, p i * difference u v B (x-y i) < 0) :
    ∃ P : Profile (m+m), (∀ i, 0 < P.p i) ∧ P.bound A ∧ P.strict u v B := by
  have hm : 0 < m := by
    by_contra! he
    have h := neg 0
    obtain rfl := Nat.eq_zero_of_le_zero he
    simp at h
  have : NeZero m := ⟨hm.ne'⟩
  let e : Fin m ⊕ Fin m ≃ Fin (m+m) := finSumFinEquiv
  let τ := e.symm.trans ((Equiv.sumComm (Fin m) (Fin m)).trans e)
  let w := fun i => Sum.elim p p (e.symm i)
  let z := fun i => Sum.elim y (-y) (e.symm i)
  have wp (i) : 0 < w i := by
    unfold w
    cases e.symm i <;> exact hp _
  have flip_w (i) : w (τ i) = w i := by
    simp only [w,τ,Equiv.trans_apply,Equiv.symm_apply_apply]
    cases e.symm i <;> rfl
  have flip_z (i) : z (τ i) = -z i := by
    simp only [z,τ,Equiv.trans_apply,Equiv.symm_apply_apply]
    cases e.symm i <;> simp
  have hsum : 0 < ∑ i, w i :=
    Finset.sum_pos (fun i _ => wp i) (Finset.univ_nonempty)
  let P : Profile (m+m) := {
    p := fun i => w i / ∑ j, w j
    y := z
    nonneg := fun i => (div_pos (wp i) hsum).le
    total := by rw [← Finset.sum_div,div_self hsum.ne']
    flip := τ
    weight := fun i => by rw [flip_w]
    reflect := flip_z }
  refine ⟨P,fun i => div_pos (wp i) hsum,?_,?_⟩
  · intro i
    change |z i| ≤ A
    unfold z
    cases e.symm i with
    | inl j => exact hy j
    | inr j => simpa using hy j
  intro x
  have op (t : ℝ) : difference u v B (x-(-t)) = difference u v B (-x-t) := by
    unfold difference curve
    rw [show (-x-t)^2 = (x-(-t))^2 by ring]
  have both : ∑ i, w i * difference u v B (x-z i) < 0 := by
    rw [← Equiv.sum_comp e,Fintype.sum_sum_type]
    simp only [w,z,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,op]
    exact add_neg (neg x) (neg (-x))
  apply sub_neg.mp
  convert div_neg_of_neg_of_pos both hsum using 1
  unfold Profile.mix
  rw [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  change w i / (∑ i,w i) * curve u (x-z i) -
    exp B * (w i / (∑ i,w i) * curve v (x-z i)) = _
  unfold difference
  ring

theorem beyond (hu : 0 < u) (hv : u < v) (hb : 0 < B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, K < |x| → difference u v B x < 0 := by
  have g := sub_pos.mpr (one_div_lt_one_div_of_lt hu hv)
  have t := sub_pos.mpr (Real.log_lt_log hu hv)
  let K := √((log v-log u)/(1/u-1/v))
  have hk : 0 ≤ K := sqrt_nonneg _
  refine ⟨K,hk,?_⟩
  intro x hx
  have w := pow_lt_pow_left₀ hx hk (by decide : 2 ≠ 0)
  rw [sq_abs, show K^2 = _ from sq_sqrt (div_pos t g).le,div_lt_iff₀ g] at w
  rw [difference,sub_neg,curve,curve,← exp_add,exp_lt_exp]
  have eq (a : ℝ) : x^2 / (2*a) = x^2 * (1/a) / 2 := by ring
  rw [eq u,eq v]
  linarith

theorem extend_sum {p y : Fin m → ℝ} (hp : ∀ i, 0 < p i) (hy : ∀ i, |y i| ≤ A)
    {K w : ℝ} (hr : 0 < A+K) (hk : ∀ x : ℝ, K < |x| → difference u v B x < 0)
    (hg : ∀ x : ℝ, |x| ≤ A+K →
      ∑ i, p i * (difference u v B (x-y i) * curve w (y i)) < 0) :
    ∃ P : Profile (m+m), (∀ i, 0 < P.p i) ∧ P.bound A ∧ P.strict u v B := by
  have hm : 0 < m := by
    have l := hg 0 (by simpa using hr.le)
    by_contra! he
    obtain rfl := Nat.eq_zero_of_le_zero he
    simp at l
  have : NeZero m := ⟨hm.ne'⟩
  apply reflect_sum (p:=fun i => p i * curve w (y i)) (fun i => mul_pos (hp i) (exp_pos _)) hy
  intro x
  rcases le_or_gt |x| (A+K) with h|h
  · convert hg x h using 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  apply Finset.sum_neg _ Finset.univ_nonempty
  intro i _
  apply mul_neg_of_pos_of_neg (mul_pos (hp i) (exp_pos _))
  apply hk
  have a := abs_add_le (x-y i) (y i)
  rw [sub_add_cancel] at a
  linarith [hy i]

end SymmetricReturn
