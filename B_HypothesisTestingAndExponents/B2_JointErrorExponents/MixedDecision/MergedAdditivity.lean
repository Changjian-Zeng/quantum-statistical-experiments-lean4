import MergedPairs

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder

variable {I H A B : Type} [Fintype I] [LinearOrder I] [Fintype H] [DecidableEq H]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

variable {X Y : I → Mat H} {w : I → ℝ} {E : ℝ}

def RowApproximation (X : I → Mat H) (w : I → ℝ) (Y : I → Mat H) (E : ℝ) : Prop :=
  ∀ M : I → Mat H, (∀ i, BinaryEffect (M i)) →
    ∑ i, |(M i * ((w i : ℂ) • X i - Y i)).trace.re| ≤ E

omit [LinearOrder I] in
theorem measured_approximation (hx : ∀ i, IsQuantumState (X i))
    (h : RowApproximation X w Y E) (M : Test I H) :
    |weighted w (error X M) - measuredLoss Y M| ≤ E := by
  let P := fun i => 1 - M.op i
  have hp (i) : BinaryEffect (P i) := ⟨(M.effect i).2,by
    rw [show 1 - P i = M.op i by unfold P; abel]; exact M.pos i⟩
  have he (i) : (P i * ((w i : ℂ) • X i - Y i)).trace.re =
      w i * (1 - (M.op i * X i).trace.re) - ((1-M.op i)*Y i).trace.re := by
    unfold P
    rw [Matrix.mul_sub,trace_sub,Complex.sub_re,Matrix.mul_smul,trace_smul,
      Matrix.sub_mul,Matrix.one_mul,trace_sub,(hx i).2,smul_eq_mul,
      Complex.re_ofReal_mul,Complex.sub_re,Complex.one_re]
  have ht := h P hp
  simp only [he] at ht
  unfold weighted error measuredLoss
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ht

theorem transfer_interval [Nonempty I] {l r : ℝ} (hx : ∀ i, IsQuantumState (X i))
    (hw : ∀ i, 0 ≤ w i) (h : RowApproximation X w Y E) (hi : LossInterval Y l r) :
    l-E ≤ optimum (weighted w) (error X) ∧ optimum (weighted w) (error X) ≤ r+E := by
  have : Nonempty (Test I H) := test_exists
  constructor
  · refine le_ciInf fun N => ?_
    linarith [(abs_le.mp (measured_approximation hx h N)).1,hi.lower N]
  obtain ⟨M,hm⟩ := hi.upper
  exact (opt_le (weighted_agg hw) (error_nonneg hx) M).trans (by
    linarith [(abs_le.mp (measured_approximation hx h M)).2])

theorem binary_approximation (h : RowApproximation X w Y E) (z : Edge I) :
    RowApproximation (binary X z) (w ∘ endpoint z) (binary Y z) E := by
  intro M hm
  let P := fun i => if i = z.val.1 then M false else M true
  have hp (i) : BinaryEffect (P i) := by unfold P; split <;> apply hm
  let f := fun i => |(P i * ((w i : ℂ) • X i - Y i)).trace.re|
  have hs : ∑ i ∈ ({z.val.1,z.val.2} : Finset I), f i ≤ ∑ i, f i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _)
  have ht := hs.trans (h P hp)
  rw [Finset.sum_pair z.property.ne] at ht
  rw [Fintype.sum_bool,add_comm]
  simpa only [f,P,binary,Function.comp_apply,endpoint,z.property.ne',Bool.false_eq_true,↓reduceIte] using ht

variable {V : Matrix H A ℂ} {U : Matrix H B ℂ} {g : A → I} {v : A → ℝ}
  {e : B → Edge I} {a b : B → ℝ} {R : ℝ}

theorem merged_additivity [Nonempty I] (hx : ∀ i, IsQuantumState (X i))
    (hw : ∀ i, 0 ≤ w i) (hg : grouped (Vᴴ * V) g)
    (hv : ∀ x, 0 < v x) (hu : ∀ k, ((Uᴴ * U) k k).re = 1)
    (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k)
    (hr : 0 ≤ R) (hr' : ∀ k, max (a k) (b k) ≤ R)
    (hd : joinedDeviation V U < 1/4)
    (he : RowApproximation X w (combinedRows V g v U e a b) E) :
    let d := joinedDeviation V U
    let m := (Fintype.card (Edge I) : ℝ)
    |optimum (weighted w) (error X) - pairSum X w| ≤
      17*d*gramSum (Vᴴ * V) v + (1+16*d)*(m+1)*R*d^2/2 + (m+1)*E := by
  let d := joinedDeviation V U
  let m := (Fintype.card (Edge I) : ℝ)
  let t := gramSum (Vᴴ * V) v
  let p := commonFloor a b
  let q := fun z : Edge I => commonFloor (incident e a b z.val.1) (incident e a b z.val.2)
  have hi := merged_interval e hg hv hu (fun k => (ha k).le) (fun k => (hb k).le)
    (fun k => (ha k).trans_le (le_max_left (a k) (b k))) (fun _ => le_rfl)
    hr hr' le_rfl hd
  obtain ⟨hl,hh⟩ := transfer_interval hx hw he hi
  have hz (z : Edge I) :
      q z + (1-d)*edgeValue V v g z - E ≤ optimum (weighted w) (edgeError X z) ∧
      optimum (weighted w) (edgeError X z) ≤
        q z + (1+16*d)*(edgeValue V v g z + R*d^2/2) + E := by
    rw [binary_identity]
    exact transfer_interval (fun i => by cases i <;> apply hx)
      (fun i => hw (endpoint z i)) (binary_approximation he z)
      (merged_binary_interval e z hg hv hu ha hb hr hr' hd)
  have hq : ∑ z, q z = p := floor_recovery e (fun k => (ha k).le) (fun k => (hb k).le)
  have ht : ∑ z : Edge I, edgeValue V v g z = t := edge_recovery v hg
  have hp := Finset.sum_le_sum (s := Finset.univ) fun z _ => (hz z).1
  have hs := Finset.sum_le_sum (s := Finset.univ) fun z _ => (hz z).2
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    hq,ht,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hp hs
  change p + (1-d)*t - m*E ≤ pairSum X w at hp
  change pairSum X w ≤ p + (1+16*d)*(t + m*(R*d^2/2)) + m*E at hs
  change p + (1-d)*t - E ≤ optimum (weighted w) (error X) at hl
  change optimum (weighted w) (error X) ≤ p + (1+16*d)*(t+R*d^2/2) + E at hh
  change |optimum (weighted w) (error X) - pairSum X w| ≤
    17*d*t + (1+16*d)*(m+1)*R*d^2/2 + (m+1)*E
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hm : 0 ≤ m := by unfold m; positivity
  rw [abs_le]
  constructor
  · linarith [show 0 ≤ (1+16*d)*R*d^2 by positivity]
  · linarith [show 0 ≤ (1+16*d)*m*R*d^2 by positivity]

end MultipleDecisions
