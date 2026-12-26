import LabelLeak
noncomputable section
namespace RegularBridge
open Real Matrix QuantumCommon QCert BlockDiagMemory
open scoped MatrixOrder ComplexOrder

def LabelFamily {J : Type} (d : J → ℝ) (g s : ℝ) (N : ℕ) : Prop :=
  ∃ (L D : Type) (_ : Fintype L) (_ : Nonempty L) (_ : Fintype D)
    (a : D → ℝ) (w : L → D → ℝ) (e : J ≃ (Fin N → L)),
    (∀ i, 0 < a i) ∧ (∀ j i, 0 ≤ w j i) ∧ (∀ j, ∑ i, w j i = 1) ∧
    (∑ i, (∑ j, w j i) * a i) ≤ exp (-g) ∧
    ∀ j, d j = ∏ k, (∑ i, w (e j k) i * a i ^ (-s)) ^ (-1/s)

theorem label_power {J : Type} [Fintype J] {d : J → ℝ} {g s : ℝ} {N : ℕ}
    (hl : -1 ≤ s) (ne : s ≠ 0) (h : LabelFamily d g s N) :
    (∀ j, 0 < d j) ∧ 0 < ∑ j, d j ∧ ∑ j, d j ≤ exp (-g*N) := by
  obtain ⟨L,D,fl,nl,fd,a,w,e,ha,hw,ht,hm,eq⟩ := h
  let f (j : L) := (∑ i, w j i * a i ^ (-s)) ^ (-1/s)
  have fp (j : L) : 0 < f j := by
    obtain ⟨i,hi,pi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ i, w j i ≠ 0 by rw [ht]; exact one_ne_zero)
    have pp := lt_of_le_of_ne (hw j i) (Ne.symm pi)
    exact rpow_pos_of_pos (Finset.sum_pos'
      (fun k _ => mul_nonneg (hw j k) (rpow_pos_of_pos (ha k) _).le)
      ⟨i,hi,mul_pos pp (rpow_pos_of_pos (ha i) _)⟩) _
  have all (j : J) : 0 < d j := by
    rw [eq]
    exact Finset.prod_pos fun k _ => fp _
  have sum : (∑ j, d j) = (∑ l, f l)^N := by
    calc
      _ = ∑ z : Fin N → L, ∏ k, f (z k) := Fintype.sum_equiv e _ _ eq
      _ = ∏ _ : Fin N, ∑ l, f l := (Fintype.prod_sum (fun (_ : Fin N) l => f l)).symm
      _ = _ := by simp
  have sp : 0 < ∑ l, f l := Finset.sum_pos (fun l _ => fp l) Finset.univ_nonempty
  rw [sum, mul_comm (-g), exp_nat_mul]
  exact ⟨all,pow_pos sp N,pow_le_pow_left₀ sp.le (label_leak ha hw ht hl ne hm) N⟩

end RegularBridge
#print axioms RegularBridge.LabelFamily
#print axioms RegularBridge.label_power
