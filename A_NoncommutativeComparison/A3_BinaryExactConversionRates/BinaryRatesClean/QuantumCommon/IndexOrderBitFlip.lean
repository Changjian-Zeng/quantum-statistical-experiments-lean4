import QuantumCommon.IndexOrderBits

/-! A coordinate flip reverses the parity check. Sign cancellation proves
normalization when there is at least one independent coordinate. -/

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 500000

variable {σ : Type} [DecidableEq σ] {t : ℝ}

private def indexToggle (i : σ) (x : σ → Bool) : σ → Bool :=
  fun j => if j = i then !(x j) else x j

private theorem indexToggle_twice (i : σ) : Function.Involutive (indexToggle i) := by
  intro x
  funext j
  by_cases h : j = i <;> simp [indexToggle,h]

def indexBitFlip (i : σ) : Equiv.Perm (σ → Bool) :=
  ⟨indexToggle i,indexToggle i,indexToggle_twice i,indexToggle_twice i⟩

theorem indexBitFlip_inv (i : σ) : Function.Involutive (indexBitFlip i) := indexToggle_twice i

theorem indexBitFlip_sign (i : σ) (x : σ → Bool) :
    indexBitSign (indexBitFlip i x) i = -indexBitSign x i := by
  change indexBitSign (indexToggle i x) i = _
  cases h : x i <;> simp [indexBitSign,indexToggle,h]

theorem indexBitFlip_other {j i : σ} (h : j ≠ i) (x : σ → Bool) :
    indexBitSign (indexBitFlip i x) j = indexBitSign x j := by
  change indexBitSign (indexToggle i x) j = _
  simp [indexBitSign,indexToggle,h]

variable [Fintype σ]

theorem indexBitFlip_check (i : σ) (x : σ → Bool) :
    indexParitySign (indexBitFlip i x) = -indexParitySign x := by
  unfold indexParitySign
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (indexBitSign x) (Finset.mem_univ i),
    indexBitFlip_sign,neg_mul]
  have h : (∏ j ∈ Finset.univ.erase i, indexBitSign (indexBitFlip i x) j) =
      ∏ j ∈ Finset.univ.erase i, indexBitSign x j :=
    Finset.prod_congr rfl fun _ hj => indexBitFlip_other (Finset.mem_erase.mp hj).1 x
  rw [h]

private theorem indexBit_total (f : (σ → Bool) → ℝ) (i : σ)
    (h : ∀ x, f (indexBitFlip i x) = -f x) (t : ℝ) :
    (∑ x, (1 + t * f x) / (Fintype.card (σ → Bool) : ℝ)) = 1 := by
  have he := Equiv.sum_comp (indexBitFlip i) f
  simp only [h,Finset.sum_neg_distrib] at he
  have hz : ∑ x, f x = 0 := by linarith only [he]
  rw [← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum,hz,mul_zero,add_zero,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,div_self]
  exact (Nat.cast_pos.mpr Fintype.card_pos).ne'

theorem indexBitX_pos (ht : t ∈ Set.Ioo (0:ℝ) 1) (i : Option σ) : (indexBitX t i).PosDef :=
  PosDef.diagonal fun x => Complex.real_lt_real.mpr (indexBitP_pos ht i x)

theorem indexBitY_pos (ht : t ∈ Set.Ioo (0:ℝ) 1) (i : Option σ) : (indexBitY t i).PosDef :=
  PosDef.diagonal fun x => Complex.real_lt_real.mpr (indexBitQ_pos ht i x)

variable [Nonempty σ]

theorem indexBitP_sum (t : ℝ) (i : Option σ) : ∑ x, indexBitP t i x = 1 := by
  cases i with
  | none =>
    obtain ⟨j⟩ := ‹Nonempty σ›
    exact indexBit_total indexParitySign j (indexBitFlip_check j) t
  | some i => exact indexBit_total (fun x => indexBitSign x i) i (indexBitFlip_sign i) t

theorem indexBitQ_sum (t : ℝ) (i : Option σ) : ∑ x, indexBitQ t i x = 1 := by
  cases i with
  | none =>
    obtain ⟨j⟩ := ‹Nonempty σ›
    exact indexBit_total (fun x => -indexParitySign x) j (fun x => by rw [indexBitFlip_check]) t
  | some i => exact indexBitP_sum t (some i)

theorem indexBitX_state (ht : t ∈ Set.Ioo (0:ℝ) 1) (i : Option σ) :
    IsQuantumState (indexBitX t i) := by
  refine ⟨(indexBitX_pos ht i).posSemidef,?_⟩
  rw [indexBitX,diagLaw,trace_diagonal,← Complex.ofReal_sum,indexBitP_sum,Complex.ofReal_one]

theorem indexBitY_state (ht : t ∈ Set.Ioo (0:ℝ) 1) (i : Option σ) :
    IsQuantumState (indexBitY t i) := by
  refine ⟨(indexBitY_pos ht i).posSemidef,?_⟩
  rw [indexBitY,diagLaw,trace_diagonal,← Complex.ofReal_sum,indexBitQ_sum,Complex.ofReal_one]

end QuantumCommon
