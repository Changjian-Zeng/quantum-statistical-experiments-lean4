import DiskData

noncomputable section
namespace SphereCalculus
open Polynomial

theorem disk_substitution {D I : Type} [Fintype I] (P : D → Polynomial ℂ)
    (Q : I → D → Polynomial ℂ) (R : I → Polynomial ℂ) (h : ∀ i, (R i).eval 0 = 0)
    (u : Unit → ℂ) :
    ∃ T : D → Polynomial ℂ, vecAt T 0 = vecAt P 0 ∧
      ∀ w : Unit → ℂ, vecAt T (w ()) = vecAt P (w ()) +
        ∑ i, ((R i).eval (w ()) * u ()) • vecAt (Q i) ((R i).eval (w ()) * u ()) := by
  let S := fun i => R i * C (u ())
  let T := fun d => P d + ∑ i, S i * (Q i d).comp (S i)
  have a (z : ℂ) : vecAt T z =
      vecAt P z + ∑ i, ((R i).eval z * u ()) • vecAt (Q i) ((R i).eval z * u ()) := by
    funext d
    simp only [T, S, vecAt, eval_add, eval_finsetSum, eval_mul, eval_C, eval_comp,
      Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact ⟨T, by simp [a, h], fun w => a (w ())⟩

theorem disk_factor {D : Type} (z v : D → ℂ) (Q : Polynomial ℂ) (q : Q.eval 0 = 1) :
    ∃ T : D → Polynomial ℂ, vecAt T 0 = z ∧
      ∀ w : Unit → ℂ, vecAt T (w ()) = Q.eval (w ()) • (z + w () • v) := by
  let T := fun d => Q * (C (z d) + X * C (v d))
  have a (t : ℂ) : vecAt T t = Q.eval t • (z + t • v) := by
    funext d
    simp only [T, vecAt, eval_mul, eval_add, eval_C, eval_X, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul]
  exact ⟨T, by simp [a, q], fun w => a (w ())⟩

end SphereCalculus

#print axioms SphereCalculus.disk_substitution
#print axioms SphereCalculus.disk_factor
