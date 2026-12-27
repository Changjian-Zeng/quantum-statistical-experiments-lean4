import FiveStates

namespace FiveLabelGain
open Matrix

abbrev Domain := Src × G
abbrev Codomain := Tgt × G

def skip (s t : G) : ℂ := if s = t then 0 else 1

variable (A : Amplitudes)

def L (s t : G) : Fin 4 → Matrix Codomain Domain ℂ :=
  ![single (0,s) (e,t) (A.a s t : ℂ) + single (1,s) (f t,t) (A.c s t : ℂ),
    single (0,s) (f t,t) (A.d s t : ℂ),
    single (1,s) (f t,t) (A.b s t : ℂ),
    single (0,s) (f s,t) (skip s t)]

theorem L_zero (s t : G) : L A s t 0 =
    single (0,s) (e,t) (A.a s t : ℂ) + single (1,s) (f t,t) (A.c s t : ℂ) := rfl

theorem L_one (s t : G) : L A s t 1 = single (0,s) (f t,t) (A.d s t : ℂ) := rfl

theorem L_two (s t : G) : L A s t 2 = single (1,s) (f t,t) (A.b s t : ℂ) := rfl

theorem L_three (s t : G) : L A s t 3 = single (0,s) (f s,t) (skip s t) := rfl

theorem a_square (s t : G) : (A.a s t : ℂ) * A.a s t = T s t := by
  rw [← Complex.ofReal_mul, ← pow_two, A.a_sq]

theorem cross (s t : G) : (A.a s t : ℂ) * A.c s t = (tau s t : ℂ) * w := by
  rw [← Complex.ofReal_mul, A.ac, Complex.ofReal_mul]

theorem d_square (s t : G) : (A.d s t : ℂ) * A.d s t = (U s t : ℂ) - tau s t / 2 := by
  rw [← Complex.ofReal_mul, ← pow_two, A.d_sq]
  push_cast
  rfl

theorem cb_square (s t : G) :
    (A.c s t : ℂ) * A.c s t + (A.b s t : ℂ) * A.b s t = (tau s t : ℂ) / 2 := by
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    ← pow_two, ← pow_two, A.cb_sq]
  push_cast
  rfl

theorem skip_star (s t : G) : star (skip s t) = skip s t := by
  unfold skip
  split <;> simp

theorem skip_sq (s t : G) : skip s t * skip s t = skip s t := by
  unfold skip
  split <;> simp

theorem local_effect (s t : G) :
    ∑ j, (L A s t j)ᴴ * L A s t j =
      single (e,t) (e,t) (T s t : ℂ) +
      single (f t,t) (f t,t) (U s t : ℂ) + single (f s,t) (f s,t) (skip s t) := by
  have hn : ((0,s) : Codomain) ≠ (1,s) := by simp
  rw [Fin.sum_univ_four]
  simp only [L_zero, L_one, L_two, L_three, conjTranspose_add, conjTranspose_single,
    Matrix.add_mul, Matrix.mul_add, single_mul_single_same,
    single_mul_single_of_ne _ _ _ _ hn, single_mul_single_of_ne _ _ _ _ hn.symm,
    zero_add, add_zero, skip_star, skip_sq]
  simp only [RCLike.star_def, Complex.conj_ofReal]
  rw [a_square, d_square]
  apply congrArg₂ (· + ·) _ rfl
  rw [add_assoc (single (e,t) _ _), add_assoc (single (e,t) _ _), ← single_add, ← single_add]
  apply congrArg₂ (· + ·) rfl
  apply congrArg (single (f t,t) (f t,t))
  linear_combination cb_square A s t

theorem sum_single {α β ι : Type} [DecidableEq α] [DecidableEq β] [Fintype ι]
    (i : α) (j : β) (v : ι → ℂ) :
    ∑ k, single i j (v k) = single i j (∑ k, v k) := by
  ext x y
  by_cases h : i = x ∧ j = y <;> simp [Matrix.sum_apply, h]

theorem off_sum (t : G) :
    single (f t,t) (f t,t) (1 : ℂ) + ∑ s, single (f s,t) (f s,t) (skip s t) =
      ∑ s, single (f s,t) (f s,t) (1 : ℂ) := by
  have h : single (f t,t) (f t,t) (1 : ℂ) =
      ∑ s, if s = t then single (f s,t) (f s,t) (1 : ℂ) else 0 := by simp
  rw [h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : s = t <;> simp [skip, hs]

theorem effect_t (t : G) :
    ∑ s, ∑ j, (L A s t j)ᴴ * L A s t j =
      ∑ x : Src, single (x,t) (x,t) (1 : ℂ) := by
  simp_rw [local_effect]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_single, sum_single,
    ← Complex.ofReal_sum, ← Complex.ofReal_sum, sum_T, sum_U, Complex.ofReal_one,
    add_assoc, off_sum, Fintype.sum_sum_type]
  simp [e, f]

theorem effect :
    ∑ s, ∑ t, ∑ j, (L A s t j)ᴴ * L A s t j = 1 := by
  rw [Finset.sum_comm]
  simp_rw [effect_t]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type (fun x : Domain => single x x (1 : ℂ))]
  ext i j
  simp [Matrix.sum_apply, Matrix.one_apply, single_apply, ite_and]

end FiveLabelGain
