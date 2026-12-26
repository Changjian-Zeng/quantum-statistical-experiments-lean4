import SpliceTable

noncomputable section
namespace FlagSplice
open Real Matrix QuantumFlags FlagSlopes
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 2000000

variable {I J O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype J] [DecidableEq J]
  {X Y E F : Matrix I I ℂ} {U V B C : Matrix O O ℂ}


variable {n : ℕ} {h : ℝ} {a : ℕ → ℝ} {m : J → ℕ}
  {D : Column J I} {A W : Column J O}

omit [DecidableEq O] in
theorem center_add (V U B : Matrix O O ℂ) :
    center V (U+B) = center V U + center V B := by
  rw [center,center,center,trace_add,add_smul]
  abel

omit [DecidableEq O] in
theorem center_mul (V U : Matrix O O ℂ) (c : ℝ) : center V (c • U) = c • center V U := by
  rw [center,center,trace_smul,Complex.real_smul,mul_smul,real_cast,smul_sub]

omit [DecidableEq O] [DecidableEq J] in
theorem center_sum (V : Matrix O O ℂ) (P : J → Matrix O O ℂ) :
    center V (∑ i, P i) = ∑ i, center V (P i) := by
  simp only [center,trace_sum,Finset.sum_smul,Finset.sum_sub_distrib]

def Delivery (n : ℕ) (m : J → ℕ) (A : Column J O) (U V : Matrix O O ℂ) :=
  ∀ k ≤ n, (∑ i, (center V (A.up i k) + center V (A.down i k))) = center V U ∧
    (∀ i, k < m i → center V (A.up i k) = 0) ∧
    (∀ i, n < k + m i → center V (A.down i k) = 0)

omit [DecidableEq O] [DecidableEq J] in
theorem Delivery.exact (h : Delivery n m A U V) (ha : ∀ j, 0 < a j)
    (k : Fin (n+1)) :
    center V (incoming (fun j => a j.val) (draw m a A) k) = a k • center V U := by
  obtain ⟨u,l,r⟩ := h k (Nat.le_of_lt_succ k.isLt)
  have e : incoming (fun j => a j.val) (draw m a A) k =
      ∑ i, incoming (fun j => a j.val) (transport a (m i) (A.up i) (A.down i)) k := by
    simp only [incoming,draw,Finset.smul_sum]
    rw [Finset.sum_comm]
  rw [e,center_sum,← u,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [transport_in _ ha,center_mul,center_add]
  have z : center V 0 = 0 := by simp [center]
  split_ifs with j k' k'
  · rfl
  · rw [z,r i (lt_of_not_ge k')]
  · rw [z,l i (lt_of_not_ge j)]
  rw [z,r i (lt_of_not_ge k'),l i (lt_of_not_ge j)]

def flow (n : ℕ) (m : J → ℕ) (w : ℕ → ℝ) (A : Column J O) (t : ℕ) :=
  ∑ i, ∑ r ∈ Finset.range (m i),
    if r ≤ t then drift n (m i) w (A.up i) (A.down i) (t-r) else 0

omit [DecidableEq I] [DecidableEq O] [DecidableEq J] in
theorem Table.flows (t : Table X Y h m D A W) (ha : ∀ j, 0 < a j)
    (k : Fin (n+1)) :
    flux X (fun j => a j.val) (draw m a D) k = flow n m a A k ∧
    flux Y (fun j => tilt a h j.val) (draw m a D) k = flow n m (tilt a h) W k := by
  unfold draw flow
  rw [flux_sum,flux_sum]
  constructor
  · exact Finset.sum_congr rfl fun i _ => drift_flux ha
      (fun j k => (t.cell ha i j k).mass.1.symm) k
  exact Finset.sum_congr rfl fun i _ => drift_flux (tilt_pos ha h)
    (fun j k => (t.cell ha i j k).mass.2.symm) k

end FlagSplice
