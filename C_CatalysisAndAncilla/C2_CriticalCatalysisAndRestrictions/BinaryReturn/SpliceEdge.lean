import SpliceFlux

noncomputable section
namespace FlagSplice
open Real Matrix QuantumFlags FlagSlopes
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 2000000

variable {I J O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype J] [DecidableEq J]
  {X Y E F : Matrix I I ℂ} {U V B C : Matrix O O ℂ}


variable {n : ℕ}

def edge (u v : J) (F : Matrix I I ℂ) (j k : J) : Matrix I I ℂ :=
  if j = u then if k = v then F else 0 else 0

omit [DecidableEq I] [Fintype I] in
theorem edge_row (u v : J) (F : Matrix I I ℂ) (j : J) :
    ∑ k, edge u v F j k = if j = u then F else 0 := by
  by_cases h : j = u <;> simp [h,edge]

omit [DecidableEq I] in
theorem flux_edge (Z : Matrix I I ℂ) (w : Fin (n+1) → ℝ)
    (u v : Fin (n+1)) (F : Matrix I I ℂ) (t : Fin (n+1)) :
    flux Z w (edge u v F) t =
      (if u ≤ t then w u * (Z * F).trace else 0) -
      (if v ≤ t then w u * (Z * F).trace else 0) := by
  rw [flux_expand]
  simp only [Finset.sum_sub_distrib]
  congr 1
  · rw [Fintype.sum_eq_single u]
    · rw [Fintype.sum_eq_single v]
      · simp [edge]
      intro k hk
      simp [edge,hk]
    intro j hj
    simp [edge,hj]
  · rw [Fintype.sum_eq_single u]
    · rw [Fintype.sum_eq_single v]
      · simp [edge]
      intro k hk
      simp [edge,hk]
    intro j hj
    simp [edge,hj]

omit [DecidableEq I] [DecidableEq J] in
theorem flux_sum (Z : Matrix I I ℂ) (w : Fin (n+1) → ℝ)
    (D : J → Fin (n+1) → Fin (n+1) → Matrix I I ℂ) (t : Fin (n+1)) :
    flux Z w (fun j k => ∑ r, D r j k) t = ∑ r, flux Z w (D r) t := by
  unfold flux
  rw [Finset.sum_comm (f := fun (r : J) j => if j ≤ t then current Z w (D r) j else 0)]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j ≤ t
  · simp only [h,ite_true,current,trace_sum,Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
  simp [h]

def ladder (F G : Fin n → Matrix I I ℂ) (j k : Fin (n+1)) :=
  ∑ r : Fin n, (edge r.castSucc r.succ (F r) j k + edge r.succ r.castSucc (G r) j k)

omit [DecidableEq I] in
theorem flux_ladder (Z : Matrix I I ℂ) (w : Fin (n+1) → ℝ)
    (F G : Fin n → Matrix I I ℂ) (t : Fin n) :
    flux Z w (ladder F G) t.castSucc =
      w t.castSucc * (Z * F t).trace - w t.succ * (Z * G t).trace := by
  unfold ladder
  rw [flux_sum,Fintype.sum_eq_single t]
  · rw [flux_add,flux_edge,flux_edge]
    have h : ¬t.succ ≤ t.castSucc := by simp only [Fin.le_def,Fin.val_succ,Fin.val_castSucc]; omega
    simp [h,sub_eq_add_neg]
  intro r hr
  rw [flux_add,flux_edge,flux_edge]
  rcases lt_or_gt_of_ne hr with e|e
  · have h : r.succ ≤ t.castSucc := by simp only [Fin.le_def,Fin.val_succ,Fin.val_castSucc]; omega
    have g : r.castSucc ≤ t.castSucc := by simp only [Fin.le_def,Fin.val_succ,Fin.val_castSucc]; omega
    simp only [h,g,ite_true,sub_self,add_zero]
  have h : ¬ r.succ ≤ t.castSucc := by simp only [Fin.le_def,Fin.val_succ,Fin.val_castSucc]; omega
  have g : ¬ r.castSucc ≤ t.castSucc := by simp only [Fin.le_def,Fin.val_succ,Fin.val_castSucc]; omega
  simp only [h,g,ite_false,sub_self,add_zero]

omit [DecidableEq I] [Fintype I] in
theorem ladder_pos {F G : Fin n → Matrix I I ℂ} (hp : ∀ t, 0 ≤ F t)
    (hq : ∀ t, 0 ≤ G t) (j k : Fin (n+1)) :
    0 ≤ ladder F G j k := by
  refine Finset.sum_nonneg fun i _ => add_nonneg ?_ ?_
  · unfold edge
    split_ifs <;> simp [hp]
  unfold edge
  split_ifs <;> simp [hq]

omit [DecidableEq I] [Fintype I] in
theorem ladder_cap {F G : Fin n → Matrix I I ℂ} {M : Matrix I I ℂ}
    (h : 0 ≤ M) (hp : ∀ t, F t ≤ M) (hq : ∀ t, G t ≤ M) (j : Fin (n+1)) :
    ∑ k, ladder F G j k ≤ M + M := by
  unfold ladder
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib,edge_row]
  apply add_le_add
  · by_cases e : ∃ r : Fin n, j = r.castSucc
    · obtain ⟨r,rfl⟩ := e
      simpa using hp r
    push Not at e
    simpa [e]
  by_cases e : ∃ r : Fin n, j = r.succ
  · obtain ⟨r,rfl⟩ := e
    simpa using hq r
  push Not at e
  simpa [e]

end FlagSplice
