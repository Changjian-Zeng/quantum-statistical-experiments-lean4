import SharedRange
import FoldedCommutation

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder
variable {I H : Type} [Fintype I] [LinearOrder I] [Fintype H] [DecidableEq H]
    {d n : ℕ} {X : I → Mat (Fin d)} {C g r t : ℝ}

omit [DecidableEq H] in
theorem shared_product (A : Fin 3 → Mat H) (ha : ∀ i, A i * A i = A i)
    (hc : ∀ i j, Commute (A i) (A j)) (i : Fin 3) :
    A i * (A 0 * A 1 * A 2) = A 0 * A 1 * A 2 := by
  fin_cases i
  · change A 0 * _ = _
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,ha]
  · change A 1 * _ = _
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,(hc 1 0).eq,Matrix.mul_assoc (A 0) (A 1) (A 1),ha]
  · change A 2 * _ = _
    rw [← Matrix.mul_assoc,((hc 2 0).mul_right (hc 2 1)).eq,Matrix.mul_assoc,ha]

theorem shared_vanish (hf : ∀ i, IsFaithfulState (X i)) {F : WordFold d n}
    (cover : CoversIntersections F) {w : I → ℝ} (hw : prior w)
    (s : Fin 3 → I) (hs : compatible X s)
    (h : ∀ Z : Mat (Fin F.size), (∀ i, (foldedRows F X (s i) - Z).PosSemidef) →
      Z.trace.re ≤ exp (-r*n)) (ht : exp (-r*n) < t) :
    let T := retainedProjector (folded_states F (fun i => (hf i).isQuantumState)) w t
    T (s 0) * T (s 1) * T (s 2) = 0 := by
  let hx := fun i => (hf i).isQuantumState
  let T := retainedProjector (folded_states F hx) w t
  apply shared_zero hf F hw s h ht
  exact shared_product (T ∘ s) (fun i => retained_idem (folded_states F hx) w t (s i))
    (fun i j => (cover I X hx w t (s i) (s j) (hs.2 i j)).2.1)

theorem shared_pair (hf : ∀ i, IsFaithfulState (X i)) (hgap : GapAt X C g)
    {F : WordFold d n} (hF : HasSquare F) {w : I → ℝ} (hw : prior w)
    {i j : I} (nc : ¬ Commute (X i) (X j)) (ht : exp (-(C+g)*n) ≤ t) :
    let T := retainedProjector (folded_states F (fun i => (hf i).isQuantumState)) w t
    (T i * T j).trace.re ^ 2 ≤ (F.size:ℝ) * exp (-g*n) := by
  obtain ⟨s,hs,p,l⟩ := hgap i j nc
  have u := retained_pair_bound (folded_states F (fun i => (hf i).isQuantumState)) w
    (exp_pos (-(C+g)*(n:ℝ))) zero_lt_one ((one_mul _).le.trans ht) hs.1 hs.2 i j
    (prior_at_most_one hw i) (prior_at_most_one hw j)
  unfold foldedRows copies at u
  rw [hF _ _ (hf i).1 (hf j).1 s hs.1 hs.2] at u
  refine decay_quotient (u.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
  rw [mul_comm (-(C+2*g)),exp_nat_mul]
  exact pow_le_pow_left₀ p.le l n

theorem shared_trace_mono {A B D : Mat H} (hp : A.PosSemidef) (hd : D.PosSemidef)
    (hle : A ≤ B) : (A*D).trace.re ^ 2 ≤ (B*D).trace.re ^ 2 := by
  have hz := (Complex.nonneg_iff.mp (positive_trace_product hp hd).1).1
  have he : (B-A).PosSemidef := hle
  have hm := (Complex.nonneg_iff.mp (positive_trace_product he hd).1).1
  rw [Matrix.sub_mul,trace_sub,Complex.sub_re] at hm
  exact pow_le_pow_left₀ hz (sub_nonneg.mp hm) 2

end MultipleDecisions
