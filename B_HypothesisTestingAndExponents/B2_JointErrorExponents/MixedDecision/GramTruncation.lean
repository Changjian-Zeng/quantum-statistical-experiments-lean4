import KeptLoss

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder

variable {I H A : Type} [Fintype I] [LinearOrder I] [Fintype H] [DecidableEq H]
  [Fintype A] [DecidableEq A]

theorem sum_pairs_tail (q : I → ℝ) :
    ∑ e : Edge I, (q e.val.1 + q e.val.2) =
      ((Fintype.card I : ℝ)-1) * ∑ i, q i := by
  have eq := subset_sum (fun p : I × I => p.1 < p.2) (fun p => q p.1 + q p.2)
  rw [Fintype.sum_prod_type] at eq
  rw [eq]
  have h (i j : I) : (if i < j then q i + q j else 0) =
      (if i < j then q i else 0) + (if i < j then q j else 0) := by split <;> simp
  simp only [h,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if i < j then q j else 0),← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  have hh (j : I) : (if i < j then q i else 0) + (if j < i then q i else 0) =
      q i - if i = j then q i else 0 := by
    rcases lt_trichotomy i j with t|t|t
    · simp [t,t.ne,not_lt.mpr t.le]
    · simp [t]
    simp [t,t.ne',not_lt.mpr t.le]
  simp only [hh,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte]
  ring

variable {X : I → Mat H} {w : I → ℝ} {V : Matrix H A ℂ} {g : A → I}
  {v : A → ℝ} {Q : I → Mat H}

omit [DecidableEq H] in
theorem discarded_pairs (Q : I → Mat H) :
    ∑ e : Edge I, discarded (Q ∘ endpoint e) =
      ((Fintype.card I : ℝ)-1) * discarded Q := by
  simp only [discarded,Fintype.sum_bool,Function.comp_apply,endpoint,↓reduceIte]
  rw [← sum_pairs_tail (fun i => (Q i).trace.re)]
  exact Finset.sum_congr rfl fun _ _ => add_comm _ _

theorem pair_kept_bounds (h : Retains X w V g v Q) (hd : deviation (Vᴴ * V) < 1/4)
    (e : Edge I) :
    (1-deviation (Vᴴ * V)) * edgeValue V v g e ≤ optimum (weighted w) (edgeError X e) ∧
    optimum (weighted w) (edgeError X e) ≤
      (1+16*deviation (Vᴴ * V)) * edgeValue V v g e + discarded (Q ∘ endpoint e) := by
  have h1 := restricted_deviation V g e
  have he := kept_bounds (restricted_retains h e) (h1.trans_lt hd)
  have hn : 0 ≤ edgeValue V v g e :=
    div_nonneg (Finset.sum_nonneg fun _ _ =>
      gram_term_nonneg (fun a : Selected g e => h.pos a.val) _ _ _) (by norm_num)
  rw [binary_identity]
  exact ⟨(mul_le_mul_of_nonneg_right (by linarith) hn).trans he.1,
    he.2.trans (add_le_add_left (mul_le_mul_of_nonneg_right (by linarith) hn) _)⟩

theorem pair_mass_bounds (h : Retains X w V g v Q) (hd : deviation (Vᴴ * V) < 1/4) :
    (1-deviation (Vᴴ * V)) * gramSum (Vᴴ * V) v ≤ pairSum X w ∧
    pairSum X w ≤ (1+16*deviation (Vᴴ * V)) * gramSum (Vᴴ * V) v +
      ((Fintype.card I : ℝ)-1) * discarded Q := by
  rw [pairSum,← edge_recovery v h.normalized,← discarded_pairs Q,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact ⟨Finset.sum_le_sum fun e _ => (pair_kept_bounds h hd e).1,
    Finset.sum_le_sum fun e _ => (pair_kept_bounds h hd e).2⟩

theorem truncated_additivity (h : Retains X w V g v Q) (hc : 2 ≤ Fintype.card I)
    (hd : deviation (Vᴴ * V) < 1/4) :
    |optimum (weighted w) (error X) - pairSum X w| ≤
      17*deviation (Vᴴ * V) * gramSum (Vᴴ * V) v +
      ((Fintype.card I : ℝ)-1) * discarded Q := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hn : 0 ≤ discarded Q := by
    unfold discarded
    apply Finset.sum_nonneg
    intro i _
    rw [Matrix.trace,Complex.re_sum]
    exact Finset.sum_nonneg fun a _ => (Complex.nonneg_iff.mp (h.rest i).diag_nonneg).1
  have hu : discarded Q ≤ ((Fintype.card I : ℝ)-1) * discarded Q := by
    have hc' : (2 : ℝ) ≤ Fintype.card I := by exact_mod_cast hc
    exact le_mul_of_one_le_left hn (by linarith)
  obtain ⟨h1,h2⟩ := kept_bounds h hd
  obtain ⟨h3,h4⟩ := pair_mass_bounds h hd
  rw [abs_le]
  constructor <;> linarith

end MultipleDecisions
