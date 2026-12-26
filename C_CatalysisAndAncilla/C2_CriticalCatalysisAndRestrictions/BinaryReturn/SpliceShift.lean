import SpliceBase

noncomputable section
namespace FlagSplice
open Real Matrix QuantumFlags FlagSlopes
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 2000000

variable {I J O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype J] [DecidableEq J]
  {X Y E F : Matrix I I ℂ} {U V B C : Matrix O O ℂ}


variable {n : ℕ} {T : Type} [AddCommMonoid T]

def forward (m : ℕ) (P : ℕ → T) (j k : Fin (n+1)) := if j.val + m = k.val then P k else 0

def backward (m : ℕ) (P : ℕ → T) (j k : Fin (n+1)) := if k.val + m = j.val then P k else 0

def strand (m : ℕ) (P Q : ℕ → T) (j k : Fin (n+1)) := forward m P j k + backward m Q j k

theorem forward_column (m : ℕ) (P : ℕ → T) (k : Fin (n+1)) :
    ∑ j, forward m P j k = if m ≤ k.val then P k else 0 := by
  unfold forward
  split
  · let u : Fin (n+1) := ⟨k.val - m,by omega⟩
    rw [Fintype.sum_eq_single u]
    · simp [u,Nat.sub_add_cancel ‹_›]
    intro j hj
    have d : j.val+m ≠ k.val := by
      intro e
      exact hj (Fin.ext (by dsimp [u]; omega))
    simp [d]
  exact Finset.sum_eq_zero fun j _ => by split <;> first | rfl | omega

theorem backward_column (m : ℕ) (P : ℕ → T) (k : Fin (n+1)) :
    ∑ j, backward m P j k = if k.val + m ≤ n then P k else 0 := by
  unfold backward
  split
  · let u : Fin (n+1) := ⟨k.val + m,by omega⟩
    rw [Fintype.sum_eq_single u]
    · simp [u]
    intro j hj
    have d : k.val+m ≠ j.val := fun e => hj (Fin.ext e.symm)
    simp [d]
  exact Finset.sum_eq_zero fun j _ => by split <;> first | rfl | omega

theorem forward_row (m : ℕ) (P : ℕ → T) (j : Fin (n+1)) :
    ∑ k, forward m P j k = if j.val + m ≤ n then P (j.val+m) else 0 := by
  unfold forward
  split
  · let u : Fin (n+1) := ⟨j.val+m,by omega⟩
    rw [Fintype.sum_eq_single u]
    · simp [u]
    intro k hk
    have d : j.val + m ≠ k.val := fun e => hk (Fin.ext e.symm)
    simp [d]
  exact Finset.sum_eq_zero fun k _ => by split <;> first | rfl | omega

theorem backward_row (m : ℕ) (P : ℕ → T) (j : Fin (n+1)) :
    ∑ k, backward m P j k = if m ≤ j.val then P (j.val-m) else 0 := by
  unfold backward
  split
  · let u : Fin (n+1) := ⟨j.val-m,by omega⟩
    rw [Fintype.sum_eq_single u]
    · simp [u,Nat.sub_add_cancel ‹_›]
    intro k hk
    have d : k.val+m ≠ j.val := by
      intro e
      exact hk (Fin.ext (by dsimp [u]; omega))
    simp [d]
  exact Finset.sum_eq_zero fun k _ => by split <;> first | rfl | omega

def transport (w : ℕ → ℝ) (m : ℕ) (P Q : ℕ → Matrix O O ℂ) (j k : Fin (n+1)) :=
  (w k / w j) • strand m P Q j k

omit [DecidableEq O] [Fintype O] in
theorem transport_row (w : ℕ → ℝ) (m : ℕ) (P Q : ℕ → Matrix O O ℂ) (j : Fin (n+1)) :
    ∑ k, transport w m P Q j k =
    (if j.val + m ≤ n then (w (j.val+m) / w j) • P (j.val+m) else 0) +
    (if m ≤ j.val then (w (j.val-m) / w j) • Q (j.val-m) else 0) := by
  have e (k : Fin (n+1)) :
      transport w m P Q j k = strand m (fun i => (w i/w j) • P i)
        (fun i => (w i/w j) • Q i) j k := by
    simp [transport,strand,forward,backward,smul_add,smul_ite]
  simp only [e,strand,Finset.sum_add_distrib,forward_row,backward_row]

omit [DecidableEq O] in
theorem transport_in (w : ℕ → ℝ) (hw : ∀ j, 0 < w j) (m : ℕ) (P Q : ℕ → Matrix O O ℂ)
    (k : Fin (n+1)) :
    incoming (fun i => w i.val) (transport w m P Q) k =
      w k • ((if m ≤ k.val then P k else 0) + (if k.val+m ≤ n then Q k else 0)) := by
  simp only [incoming,transport,smul_smul,fun j : Fin (n+1) =>
    mul_div_cancel₀ (w k) (hw j.val).ne',← Finset.smul_sum,strand,
    Finset.sum_add_distrib,forward_column,backward_column]

end FlagSplice
