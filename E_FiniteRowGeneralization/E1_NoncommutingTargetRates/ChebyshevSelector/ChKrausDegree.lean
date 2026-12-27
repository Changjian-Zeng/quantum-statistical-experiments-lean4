import ChSos

namespace ChebyshevSelector
open Polynomial Finset
variable {D : Type} [DecidableEq D] {d k : ℕ} {f g : Finset D → ℝ}

inductive Low {D : Type} [DecidableEq D] : ℕ → (Finset D → ℝ) → Prop
  | const (c : ℝ) : Low 0 (fun _ => c)
  | slot (j : D) : Low 1 (fun A => if j ∈ A then 1 else 0)
  | add {m : ℕ} {u v : Finset D → ℝ} : Low m u → Low m v → Low m (fun A => u A + v A)
  | mul {m n : ℕ} {u v : Finset D → ℝ} :
      Low m u → Low n v → Low (m+n) (fun A => u A * v A)
  | mono {m n : ℕ} {u : Finset D → ℝ} : Low m u → m ≤ n → Low n u

theorem Low.scale (hf : Low d f) (c : ℝ) : Low d (fun A => c * f A) := by
  simpa only [zero_add] using (Low.const c).mul hf

theorem Low.sub (hf : Low d f) (hg : Low d g) : Low d (fun A => f A - g A) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem Low.power (hf : Low d f) (n : ℕ) : Low (d*n) (fun A => f A ^ n) := by
  induction n with
  | zero => simpa using (Low.const (D := D) 1)
  | succ n ih =>
    simp only [Nat.mul_succ,pow_succ]
    exact ih.mul hf

theorem Low.sum {I : Type} (s : Finset I) (u : I → Finset D → ℝ)
    (h : ∀ i ∈ s, Low d (u i)) : Low d (fun A => ∑ i ∈ s, u i A) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact (Low.const 0).mono (Nat.zero_le d)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Low.eval (hf : Low 1 f) (z : ℝ[X]) :
    Low z.natDegree (fun A => z.eval (f A)) := by
  simp only [eval_eq_sum_range]
  refine Low.sum _ (fun i A => z.coeff i * f A ^ i) ?_
  intro i hi
  exact ((hf.power i).scale (z.coeff i)).mono
    (by rw [one_mul]; exact Nat.le_of_lt_succ (mem_range.mp hi))

variable [Fintype D]

theorem sum_slots (A : Finset D) :
    (∑ j : D, if j ∈ A then (1:ℝ) else 0) = A.card := by
  rw [sum_boole,filter_mem_eq_inter,univ_inter]

theorem Low.card (s : ℝ) : Low (D := D) 1 (fun A => s + A.card) := by
  have h := Low.sum univ (fun j A => if j ∈ A then 1 else 0)
    (fun j _ => Low.slot (D := D) j)
  simp only [sum_slots] at h
  exact ((Low.const s).mono zero_le_one).add h

end ChebyshevSelector
