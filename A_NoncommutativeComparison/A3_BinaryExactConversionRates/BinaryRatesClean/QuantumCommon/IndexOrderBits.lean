import QuantumCommon.Pairs

/-! Two parity classes of sign vectors, using the last sign as the parity
check. The other signs are indexed by an arbitrary finite alphabet. -/

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 400000

variable {σ : Type} {t : ℝ}

def indexBitSign (x : σ → Bool) (i : σ) : ℝ := if x i then -1 else 1

variable [Fintype σ]

def indexParitySign (x : σ → Bool) : ℝ := ∏ i, indexBitSign x i

theorem indexParitySign_values (x : σ → Bool) :
    indexParitySign x = 1 ∨ indexParitySign x = -1 := by
  classical
  have he (S : Finset σ) : (∏ i ∈ S, indexBitSign x i) = 1 ∨
      (∏ i ∈ S, indexBitSign x i) = -1 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [Finset.prod_insert hi]
      rcases ih with h | h <;> rw [h] <;> unfold indexBitSign <;> split <;> simp
  exact he Finset.univ

variable [DecidableEq σ]

def indexBitP (t : ℝ) (i : Option σ) (x : σ → Bool) : ℝ :=
  (1 + t * (match i with | some j => indexBitSign x j | none => indexParitySign x)) /
    (Fintype.card (σ → Bool) : ℝ)

def indexBitQ (t : ℝ) (i : Option σ) (x : σ → Bool) : ℝ :=
  (1 + t * (match i with | some j => indexBitSign x j | none => -indexParitySign x)) /
    (Fintype.card (σ → Bool) : ℝ)

def indexBitX (t : ℝ) (i : Option σ) := diagLaw (indexBitP t i)
def indexBitY (t : ℝ) (i : Option σ) := diagLaw (indexBitQ t i)

theorem indexBitP_high (t : ℝ) (i : Option σ) :
    indexBitP t i (fun _ => false) = (1+t)/(Fintype.card (σ → Bool) : ℝ) := by
  cases i <;> simp [indexBitP,indexBitSign,indexParitySign]

theorem indexBitQ_low (t : ℝ) (x : σ → Bool) :
    ∃ i, indexBitQ t i x = (1-t)/(Fintype.card (σ → Bool) : ℝ) := by
  by_cases h : ∃ j, x j = true
  · obtain ⟨j,hj⟩ := h
    exact ⟨some j,by simp [indexBitQ,indexBitSign,hj,sub_eq_add_neg]⟩
  · have hx : ∀ j, x j = false := fun j => Bool.eq_false_iff.mpr fun hj => h ⟨j,hj⟩
    exact ⟨none,by simp [indexBitQ,indexParitySign,indexBitSign,hx,sub_eq_add_neg]⟩

private theorem indexBit_bounds {u : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) (hu : u = 1 ∨ u = -1) :
    (1+t*u)/(Fintype.card (σ → Bool) : ℝ) ∈
      Set.Ioc (0:ℝ) ((1+t)/(Fintype.card (σ → Bool) : ℝ)) := by
  have hc : 0 < (Fintype.card (σ → Bool) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · apply div_pos _ hc
    rcases hu with rfl | rfl <;> linarith [ht.1,ht.2]
  · apply div_le_div_of_nonneg_right _ hc.le
    rcases hu with rfl | rfl <;> linarith [ht.1]

theorem indexBitP_bounds (ht : t ∈ Set.Ioo (0:ℝ) 1) (i : Option σ) (x : σ → Bool) :
    indexBitP t i x ∈ Set.Ioc (0:ℝ) ((1+t)/(Fintype.card (σ → Bool) : ℝ)) := by
  cases i with
  | none => exact indexBit_bounds (σ := σ) ht (indexParitySign_values x)
  | some j =>
    exact indexBit_bounds (σ := σ) (u := indexBitSign x j) ht
      (by unfold indexBitSign; split <;> simp)

theorem indexBitQ_bounds (ht : t ∈ Set.Ioo (0:ℝ) 1) (i : Option σ) (x : σ → Bool) :
    indexBitQ t i x ∈ Set.Ioc (0:ℝ) ((1+t)/(Fintype.card (σ → Bool) : ℝ)) := by
  cases i with
  | none =>
    apply indexBit_bounds (σ := σ) (u := -indexParitySign x) ht
    rcases indexParitySign_values x with h | h <;> simp [h]
  | some j => exact indexBitP_bounds ht (some j) x

theorem indexBitP_pos (ht : t ∈ Set.Ioo (0:ℝ) 1) (i : Option σ) (x : σ → Bool) :
    0 < indexBitP t i x := (indexBitP_bounds ht i x).1

theorem indexBitQ_pos (ht : t ∈ Set.Ioo (0:ℝ) 1) (i : Option σ) (x : σ → Bool) :
    0 < indexBitQ t i x := (indexBitQ_bounds ht i x).1

theorem indexBitP_le (ht : t ∈ Set.Ioo (0:ℝ) 1) (i : Option σ) (x : σ → Bool) :
    indexBitP t i x ≤ (1+t)/(Fintype.card (σ → Bool) : ℝ) := (indexBitP_bounds ht i x).2

theorem indexBitQ_le (ht : t ∈ Set.Ioo (0:ℝ) 1) (i : Option σ) (x : σ → Bool) :
    indexBitQ t i x ≤ (1+t)/(Fintype.card (σ → Bool) : ℝ) := (indexBitQ_bounds ht i x).2

end QuantumCommon
