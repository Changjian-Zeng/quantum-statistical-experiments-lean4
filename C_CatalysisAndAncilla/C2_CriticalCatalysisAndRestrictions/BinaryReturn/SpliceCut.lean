import SpliceShift

noncomputable section
namespace FlagSplice
open Real Matrix QuantumFlags FlagSlopes
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 2000000

variable {I J O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype J] [DecidableEq J]
  {X Y E F : Matrix I I ℂ} {U V B C : Matrix O O ℂ}


variable {n : ℕ}

theorem slide (f : ℕ → ℂ) (m k : ℕ) :
    (∑ j ∈ Finset.range k, (f j - if m ≤ j then f (j-m) else 0)) =
      ∑ r ∈ Finset.range m, if r < k then f (k-1-r) else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,ih]
    let g (r : ℕ) := if r ≤ k then f (k-r) else 0
    have t := Finset.sum_range_succ' g m
    rw [Finset.sum_range_succ] at t
    have a (r : ℕ) : g (r+1) = if r < k then f (k-1-r) else 0 := by
      unfold g
      rw [Nat.add_comm r 1,← Nat.sub_sub]
      split_ifs <;> first | rfl | omega
    simp only [a] at t
    simp only [Nat.succ_sub_one,Nat.lt_succ_iff]
    have h : g 0 = f k := by simp [g]
    rw [h] at t
    unfold g at t
    linear_combination -t

theorem initialBlock (f : ℕ → ℂ) (t : Fin (n+1)) :
    (∑ j : Fin (n+1), if j ≤ t then f j else 0) = ∑ j ∈ Finset.range (t.val+1), f j := by
  simp only [Fin.le_def]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i ≤ t.val then f i else 0),
    ← Finset.sum_filter]
  congr 1
  ext j
  simp
  omega

omit [DecidableEq O] [Fintype O] in
theorem weight_out (w : ℕ → ℝ) (h : ∀ j, 0 < w j) (m : ℕ) (P Q : ℕ → Matrix O O ℂ)
    (j : Fin (n+1)) :
    w j • (∑ k, transport w m P Q j k) =
    (if j.val+m ≤ n then w (j.val+m) • P (j.val+m) else 0) +
    (if m ≤ j.val then w (j.val-m) • Q (j.val-m) else 0) := by
  rw [transport_row]
  simp only [smul_add,smul_ite,smul_zero,smul_smul,mul_div_cancel₀ _ (h j).ne']

def drift (n m : ℕ) (w : ℕ → ℝ) (P Q : ℕ → Matrix O O ℂ) (j : ℕ) : ℂ :=
  if j+m ≤ n then w (j+m) * (P (j+m)).trace - w j * (Q j).trace else 0

omit [DecidableEq I] [DecidableEq O] in
theorem drift_eq {Z : Matrix I I ℂ} {D : Fin (n+1) → Fin (n+1) → Matrix I I ℂ}
    {w : ℕ → ℝ} (h : ∀ j, 0 < w j) {m : ℕ} {P Q : ℕ → Matrix O O ℂ}
    (u : ∀ j k, (Z * D j k).trace = (transport w m P Q j k).trace)
    (j : Fin (n+1)) :
    current Z (fun t => w t.val) D j =
      drift n m w P Q j - (if m ≤ j.val then drift n m w P Q (j.val-m) else 0) := by
  have e : current Z (fun t => w t.val) D j =
      (w j • (∑ k, transport w m P Q j k)).trace -
      (incoming (fun i => w i.val) (transport w m P Q) j).trace := by
    simp only [current,Finset.sum_sub_distrib,u,incoming,trace_sum,trace_smul,
      Complex.real_smul,Finset.mul_sum]
  rw [e,weight_out _ h,transport_in _ h]
  unfold drift
  by_cases x : m ≤ j.val
  · simp only [x,ite_true,Nat.sub_add_cancel x,show j.val ≤ n by omega]
    split <;> simp only [trace_add,trace_zero,trace_smul,Complex.real_smul,add_zero,zero_add] <;> ring
  simp only [x,ite_false]
  split <;> simp only [trace_add,trace_zero,trace_smul,Complex.real_smul,add_zero,zero_add] <;> ring

omit [DecidableEq I] [DecidableEq O] in
theorem drift_flux {Z : Matrix I I ℂ} {D : Fin (n+1) → Fin (n+1) → Matrix I I ℂ}
    {w : ℕ → ℝ} (h : ∀ j, 0 < w j) {m : ℕ} {P Q : ℕ → Matrix O O ℂ}
    (u : ∀ j k, (Z * D j k).trace = (transport w m P Q j k).trace)
    (t : Fin (n+1)) :
    flux Z (fun i => w i.val) D t =
      ∑ r ∈ Finset.range m, if r ≤ t.val then drift n m w P Q (t.val-r) else 0 := by
  simp only [flux,drift_eq h u]
  rw [initialBlock (fun i => drift n m w P Q i - if m ≤ i then drift n m w P Q (i-m) else 0),slide]
  simp [Nat.lt_succ_iff]

end FlagSplice
