import QuantumSpectral.Homogeneous
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Fin

/-! A polynomial law that scales with a single degree is a homogeneous
form of that degree. Extract the coefficient along each complex ray. -/
namespace QuantumSpectral

variable {m n k : ℕ} {f g : Space m → ℂ}

theorem homogeneous_zero (m n : ℕ) : Homogeneous n (fun _ : Space m => 0) :=
  ⟨fun _ => 0, fun _ => by simp⟩

theorem Homogeneous.add (hf : Homogeneous n f) (hg : Homogeneous n g) :
    Homogeneous n (fun Z => f Z + g Z) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨fun w => a w + b w, fun Z => by simp only [ha, hb, add_mul, Finset.sum_add_distrib]⟩

theorem Homogeneous.mul (hf : Homogeneous n f) (hg : Homogeneous k g) :
    Homogeneous (n+k) (fun Z => f Z * g Z) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  let e := Fin.appendEquiv (α := Fin m × Fin m) n k
  refine ⟨fun w => a (e.symm w).1 * b (e.symm w).2, fun Z => ?_⟩
  change f Z * g Z = _
  rw [ha, hb, ← e.sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [Equiv.symm_apply_apply]
  have eq : e (u,v) = Fin.append u v := rfl
  rw [eq, Fin.prod_univ_add (a := n) (b := k)]
  simp only [Fin.append_left, Fin.append_right]
  ring

theorem homogeneous_sum {ι : Type} (s : Finset ι) (p : ι → Space m → ℂ)
    (h : ∀ i ∈ s, Homogeneous n (p i)) : Homogeneous n (fun Z => ∑ i ∈ s, p i Z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using homogeneous_zero m n
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem homogeneous_entry (i j : Fin m) : Homogeneous 1 (fun Z : Space m => Z i j) := by
  let w : Fin 1 → Fin m × Fin m := fun _ => (i,j)
  refine ⟨fun v => if v = w then 1 else 0, fun Z => ?_⟩
  simp [ite_mul, w]

open Polynomial

theorem ray_polynomial (hf : Poly f) :
    ∃ p : Space m → Polynomial ℂ, (∀ Z c, (p Z).eval c = f (c • Z)) ∧
      (∀ n, Homogeneous n (fun Z => (p Z).coeff n)) ∧ ∃ N : ℕ, ∀ Z, (p Z).natDegree ≤ N := by
  induction hf with
  | const a =>
    refine ⟨fun _ => C a, fun _ _ => eval_C, fun n => ?_, 0, fun _ => by simp⟩
    by_cases hn : n = 0
    · subst n
      exact ⟨fun _ => a, fun Z => by simp⟩
    · simpa only [coeff_C, hn, ↓reduceIte] using homogeneous_zero m n
  | entry i j =>
    refine ⟨fun Z => C (Z i j) * X^1, fun Z c => ?_, fun n => ?_, 1, fun Z => ?_⟩
    · rw [eval_mul, eval_C, eval_pow, eval_X, pow_one]
      exact mul_comm (Z i j) c
    · by_cases hn : n = 1
      · subst n
        simpa only [coeff_C_mul_X_pow, ↓reduceIte] using homogeneous_entry i j
      · simpa only [coeff_C_mul_X_pow, hn, ↓reduceIte] using homogeneous_zero m n
    · exact natDegree_mul_le.trans (by simp)
  | add _ _ ih jh =>
    obtain ⟨p, hp, cp, N, np⟩ := ih
    obtain ⟨q, hq, cq, M, nq⟩ := jh
    refine ⟨fun Z => p Z + q Z, fun Z c => by rw [eval_add, hp, hq], fun n => ?_,
      max N M, fun Z => (natDegree_add_le _ _).trans (max_le_max (np Z) (nq Z))⟩
    simp only [coeff_add]
    exact (cp n).add (cq n)
  | mul _ _ ih jh =>
    obtain ⟨p, hp, cp, N, np⟩ := ih
    obtain ⟨q, hq, cq, M, nq⟩ := jh
    refine ⟨fun Z => p Z * q Z, fun Z c => by rw [eval_mul, hp, hq], fun n => ?_,
      N + M, fun Z => natDegree_mul_le.trans (Nat.add_le_add (np Z) (nq Z))⟩
    simp only [coeff_mul]
    refine homogeneous_sum (Finset.antidiagonal n)
      (fun a Z => (p Z).coeff a.1 * (q Z).coeff a.2) fun a ha => ?_
    exact (Finset.mem_antidiagonal.mp ha) ▸ (cp a.1).mul (cq a.2)

theorem homogeneous_scale_iff (n : ℕ) (f : Space m → ℂ) :
    Homogeneous n f ↔ Poly f ∧ ∀ (c : ℂ) Z, f (c • Z) = c^n * f Z := by
  refine ⟨fun h => ⟨h.poly, h.scale⟩, ?_⟩
  rintro ⟨hf, h⟩
  obtain ⟨p, hp, cp, _⟩ := ray_polynomial hf
  have eq (Z : Space m) : p Z = C (f Z) * X^n := by
    refine Polynomial.funext fun c => ?_
    rw [hp, h, eval_mul, eval_C, eval_pow, eval_X, mul_comm]
  have ext : (fun Z => (p Z).coeff n) = f := by
    funext Z
    simp only [eq, coeff_C_mul_X_pow, ↓reduceIte]
  exact ext ▸ cp n

end QuantumSpectral
