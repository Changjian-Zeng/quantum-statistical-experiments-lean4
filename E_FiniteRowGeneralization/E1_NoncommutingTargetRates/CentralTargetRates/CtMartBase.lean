import QuantumCommon.Laws

namespace CentralTargetRates
open Finset QuantumCommon

scoped notation "Patch" => (fun {D : Type} {k : ℕ} (v w : Fin k → D) (r : ℕ) (j : Fin k) =>
  ite ((j:ℕ) < r) (v j) (w j))

scoped notation "CondAvg" => (fun {D : Type} [Fintype D] {k : ℕ} (p : D → ℝ)
    (g : (Fin k → D) → ℝ) (v : Fin k → D) (r : ℕ) =>
  ∑ w : Fin k → D, law p k w * g (Patch v w r))

scoped notation "CutWord" => (fun {D : Type} {k : ℕ} (v : Fin k → D) (z : D) =>
  Sum.elim (fun _ : Unit => v) (fun j : Fin k => Function.update v j z))

scoped notation "Offset" => (fun {D : Type} [Fintype D] {k : ℕ} (p : D → ℝ)
    (g : (Fin k → D) → ℝ) (v : Fin k → D) =>
  Sum.elim (fun _ : Unit => g v - CondAvg p g v 0)
    (fun j : Fin k => CondAvg p g v j - CondAvg p g v ((j:ℕ)+1)))

variable {D : Type} [Fintype D] {k : ℕ} (p : D → ℝ)
    (g : (Fin k → D) → ℝ) (v : Fin k → D)

theorem offset_linear :
    ∃ L : ((Fin k → D) → ℝ) →ₗ[ℝ] (Fin k → D) → (Unit ⊕ Fin k) → ℝ,
      ∀ g, L g = Offset p g := by
  refine ⟨{toFun := Offset p, map_add' := ?_, map_smul' := ?_},fun _ => rfl⟩
  · intro a b
    funext w i
    cases i <;> simp [mul_add,sum_add_distrib] <;> ring
  · intro c a
    funext w i
    have h (r : ℕ) : CondAvg p (c • a) w r = c * CondAvg p a w r := by
      dsimp only [Pi.smul_apply,smul_eq_mul]
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    cases i with
    | inl =>
      change c * a w - CondAvg p (c • a) w 0 = c * (a w - CondAvg p a w 0)
      rw [h,mul_sub]
    | inr j =>
      change CondAvg p (c • a) w j - CondAvg p (c • a) w ((j:ℕ)+1) =
        c * (CondAvg p a w j - CondAvg p a w ((j:ℕ)+1))
      rw [h,h,mul_sub]

theorem offset_spare :
    Offset p g v (.inl ()) = g v - ∑ w, law p k w * g w := by
  simp

variable [DecidableEq D]

theorem offset_total (hs : ∑ a, p a = 1) :
    (∑ a, Offset p g v a) = 0 := by
  let f := CondAvg p g v
  have hk : f k = g v := by
    have he (w : Fin k → D) : Patch v w k = v := by
      funext i
      simp
    change (∑ w, law p k w * g (Patch v w k)) = g v
    simp only [he,← sum_mul,law_sum p k hs,one_mul]
  have ht : (∑ j : Fin k, (f j - f ((j:ℕ)+1))) = f 0 - f k :=
    (Fin.sum_univ_eq_sum_range (fun j => f j - f (j+1)) k).trans (sum_range_sub' f k)
  rw [Fintype.sum_sum_type,Fintype.sum_unique]
  change g v - f 0 + ∑ j : Fin k, (f j - f ((j:ℕ)+1)) = 0
  rw [ht,hk]
  ring

theorem avg_bound (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1)
    {B : ℝ} (hg : ∀ w, |g w| ≤ B) (r : ℕ) : |CondAvg p g v r| ≤ B := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ w, law p k w * B := by
      refine sum_le_sum fun w _ => ?_
      rw [abs_mul,abs_of_nonneg (law_nonneg p k hp w)]
      exact mul_le_mul_of_nonneg_left (hg _) (law_nonneg p k hp w)
    _ = B := by rw [← sum_mul,law_sum p k hs,one_mul]

theorem offset_bound (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1)
    {B : ℝ} (hg : ∀ w, |g w| ≤ B) (a : Unit ⊕ Fin k) : |Offset p g v a| ≤ 2*B := by
  have h := avg_bound p g v hp hs hg
  rw [two_mul]
  cases a with
  | inl => exact (abs_sub _ _).trans (add_le_add (hg v) (h 0))
  | inr j => exact (abs_sub _ _).trans (add_le_add (h j) (h (j.val + 1)))

end CentralTargetRates
