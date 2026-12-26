import TiltedCells
import HarmonicFloor
noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real Filter Topology
open scoped MatrixOrder ComplexOrder
variable {H : Type} [Fintype H] [DecidableEq H] {A B : Mat H}

theorem least_interior (ha : IsFaithfulState A) (hb : IsFaithfulState B) (d : A ≠ B) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∀ t ∈ Set.Icc (0:ℝ) 1,
      quantumMoment ha.1.isHermitian hb.1.isHermitian s ≤
      quantumMoment ha.1.isHermitian hb.1.isHermitian t := by
  obtain ⟨s,hs,_,lt,g⟩ := attained_moment ha hb d
  refine ⟨s,lt_of_le_of_ne hs.1 ?_,lt_of_le_of_ne hs.2 ?_,g⟩
  · intro e
    subst s
    simp [quantumMoment,pow_zero_matrix,pow_one_matrix,hb.2] at lt
  · intro e
    subst s
    simp [quantumMoment,pow_zero_matrix,pow_one_matrix,ha.2] at lt

variable {I : Type} [LinearOrder I] [Fintype I] {X : I → Mat H}

theorem weighted_floor (hf : ∀ i, IsFaithfulState (X i)) (e : Edge I) {m : ℝ}
    (hm : 0 ≤ m) {w : I → ℝ} (hw : ∀ i, m ≤ w i) (n : ℕ) :
    m * wordCells (hf e.val.1).1 (hf e.val.2).1 n harmonic ≤
      optimum (weighted w) (edgeError (copies X n) e) := by
  have : Nonempty (Test Bool (Fin n → H)) := test_exists
  apply le_ciInf
  intro M
  rw [edgeError,Function.comp_apply,weight_place,weighted,Fintype.sum_bool]
  have good (k) : IsQuantumState (binary (copies X n) e k) := by
    unfold binary copies
    split <;> exact (tensorPowerMat_isFaithfulState (hf _) n).isQuantumState
  refine (mul_le_mul_of_nonneg_left (word_floor (hf _) (hf _) n M) hm).trans ?_
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (hw e.val.2) (error_nonneg good M true))
    (mul_le_mul_of_nonneg_right (hw e.val.1) (error_nonneg good M false))

theorem edge_below_sum (hf : ∀ i, IsFaithfulState (X i)) (e : Edge I)
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (n : ℕ) :
    optimum (weighted w) (edgeError (copies X n) e) ≤ pairSum (copies X n) w := by
  unfold pairSum
  apply Finset.single_le_sum _ (Finset.mem_univ e)
  intro g _
  simpa only [zero_mul] using weighted_floor hf g le_rfl hw n

variable {C ε : ℝ}

omit [Fintype I] in
theorem least_harmonic (hf : ∀ i, IsFaithfulState (X i)) (hd : Function.Injective X)
    (hc : leastQuantum hf C) :
    ∃ e : Edge I, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      exp (-(C+ε)*n)/4 ≤ wordCells (hf e.val.1).1 (hf e.val.2).1 n harmonic := by
  have ex : ∃ e : Edge I, ∀ t ∈ Set.Icc (0:ℝ) 1,
      exp (-C) ≤ quantumMoment (hf e.val.1).1.isHermitian (hf e.val.2).1.isHermitian t := by
    obtain ⟨i,j,d,h⟩ := hc.2
    rcases lt_or_gt_of_ne d with q|q
    · exact ⟨⟨(i,j),q⟩,h⟩
    refine ⟨⟨(j,i),q⟩,fun t ht => ?_⟩
    refine (h (1-t) ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩).trans_eq ?_
    simp only [quantumMoment,sub_sub_cancel]
    rw [trace_mul_comm]
  obtain ⟨e,h⟩ := ex
  obtain ⟨s,l,r,t⟩ := least_interior (hf e.val.1) (hf e.val.2) (hd.ne e.property.ne)
  exact ⟨e,fun _ he => harmonic_exponent (hf _) (hf _) l r he t (h s ⟨l.le,r.le⟩)⟩

theorem varying_pair_lower (hf : ∀ i, IsFaithfulState (X i)) (hd : Function.Injective X)
    (hc : leastQuantum hf C) (he : 0 < ε)
    {w : ℕ → I → ℝ} (hw : ∀ d : ℝ, 0 < d → ∀ᶠ n : ℕ in atTop, ∀ i, exp (-d*n) ≤ w n i) :
    ∃ e : Edge I, ∀ᶠ n : ℕ in atTop,
      exp (-(C+ε)*n) ≤ optimum (weighted (w n)) (edgeError (copies X n) e) := by
  obtain ⟨e,h⟩ := least_harmonic hf hd hc
  have g := absorb (a := C + ε) (b := C + 2*(ε/3)) (c := 1) (m := 1/4)
    (by linarith) (by norm_num)
  refine ⟨e,?_⟩
  filter_upwards [g,h (ε/3) (by positivity),hw (ε/3) (by positivity)] with n a t u
  refine le_trans ?_ (weighted_floor hf e (exp_pos _).le u n)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left t (exp_pos _).le)
  rw [← mul_div_assoc,← exp_add,
    show -(ε/3)*(n:ℝ) + -(C+ε/3)*n = -(C+2*(ε/3))*n by ring]
  linarith

theorem least_pair_lower (hf : ∀ i, IsFaithfulState (X i)) (hd : Function.Injective X)
    (hc : leastQuantum hf C) (he : 0 < ε) {w : I → ℝ} (hw : ∀ i, 0 < w i) :
    ∃ e : Edge I, ∀ᶠ n : ℕ in atTop,
      exp (-(C+ε)*n) ≤ optimum (weighted w) (edgeError (copies X n) e) := by
  apply varying_pair_lower hf hd hc he (w := fun _ => w)
  intro d h
  rw [eventually_all]
  intro i
  simpa using absorb (a := d) (b := 0) (c := 1) (m := w i) h (hw i)

theorem least_sum_lower (hf : ∀ i, IsFaithfulState (X i)) (hd : Function.Injective X)
    (hc : leastQuantum hf C) (he : 0 < ε) {w : I → ℝ} (hw : ∀ i, 0 < w i) :
    ∀ᶠ n : ℕ in atTop, exp (-(C+ε)*n) ≤ pairSum (copies X n) w := by
  obtain ⟨e,h⟩ := least_pair_lower hf hd hc he hw
  exact h.mono fun n hn => hn.trans (edge_below_sum hf e (fun i => (hw i).le) n)

end MultipleDecisions
