import CtMartBase

namespace CentralTargetRates
open Finset QuantumCommon

variable {D : Type} {k : ℕ}

theorem patch_swap (v w : Fin k → D) (j : Fin k) :
    Patch (Function.update v j (w j)) (Function.update w j (v j)) ((j:ℕ)+1) =
      Patch v w j := by
  funext i
  by_cases h : i = j
  · subst i; simp
  have he : (i:ℕ) < (j:ℕ)+1 ↔ (i:ℕ) < (j:ℕ) := by omega
  simp [he,h]

theorem density_swap (p : D → ℝ) (v w : Fin k → D) (j : Fin k) :
    law p k (Function.update v j (w j)) * law p k (Function.update w j (v j)) =
      law p k v * law p k w := by
  unfold law
  rw [← prod_mul_distrib,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by by_cases h : i = j <;> simp [h,mul_comm]

variable [Fintype D]

theorem average_pair (p : D → ℝ) (g F : (Fin k → D) → ℝ) (r : ℕ) :
    (∑ v, law p k v * F v * CondAvg p g v r) =
      ∑ x : (Fin k → D) × (Fin k → D),
        law p k x.1 * law p k x.2 * F x.1 * g (Patch x.1 x.2 r) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  dsimp only
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem average_exchange (p : D → ℝ) (g F : (Fin k → D) → ℝ) (j : Fin k) (z : D) :
    (∑ v, law p k v * F (Function.update v j z) * CondAvg p g v j) =
      ∑ v, law p k v * F (Function.update v j z) * CondAvg p g v ((j:ℕ)+1) := by
  let s (x : (Fin k → D) × (Fin k → D)) :=
    (Function.update x.1 j (x.2 j), Function.update x.2 j (x.1 j))
  have h : Function.Involutive s := by
    intro x
    simp [s]
  let e := Equiv.ofBijective s h.bijective
  rw [average_pair p g (fun v => F (Function.update v j z)),
    average_pair p g (fun v => F (Function.update v j z))]
  conv_rhs => rw [← e.sum_comp]
  refine sum_congr rfl fun x _ => ?_
  change _ = law p k (Function.update x.1 j (x.2 j)) *
    law p k (Function.update x.2 j (x.1 j)) *
    F (Function.update (Function.update x.1 j (x.2 j)) j z) *
    g (Patch (Function.update x.1 j (x.2 j)) (Function.update x.2 j (x.1 j)) ((j:ℕ)+1))
  rw [density_swap,Function.update_idem,patch_swap]

theorem cut_cancellation (p : D → ℝ) (g F : (Fin k → D) → ℝ) (j : Fin k) (z : D) :
    (∑ v, law p k v * F (CutWord v z (.inr j)) * Offset p g v (.inr j)) = 0 := by
  change (∑ v, law p k v * F (Function.update v j z) *
    (CondAvg p g v j - CondAvg p g v ((j:ℕ)+1))) = 0
  simp only [mul_sub,sum_sub_distrib]
  exact sub_eq_zero.mpr (average_exchange p g F j z)

end CentralTargetRates
