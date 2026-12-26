import QuantumCommon.WeightList
import QuantumCommon.WeightWord

/-! A matrix unit in the first factor yields a product list of output
ratios. Distinctness of these ratios is not required here. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped Kronecker

variable {α β ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
  {f : α → ℝ} {g : β → ℝ} {p : ι → ℝ} {d : τ → ℝ}
  {Q : Matrix ι ι ℂ} {B T : Matrix τ τ ℂ}

/-- The first register is supported on a single row. -/
theorem weight_list_product {a b : ι} {c : ℂ}
    (hp : ∀ i, 0 < p i) (x : α → ι)
    (hq : ∀ i, Q (x i) a ≠ 0) (hx : ∀ i, p (x i) = p a / f i)
    (ih : weightList g d B T) :
    weightList (fun z : α × β => f z.1 * g z.2)
      (fun u : ι × τ => p u.1 * d u.2) (Q ⊗ₖ B) (single a b c ⊗ₖ T) := by
  rintro v ⟨u,hu⟩ hn s hs ⟨k,l⟩
  let w := T *ᵥ (fun j => c * u (b,j))
  have ha (j) : v (a,j) = w j := by
    rw [← hu]
    simp only [mulVecLin_apply,mulVec,dotProduct,Fintype.sum_prod_type,kronecker_apply]
    rw [Finset.sum_eq_single b]
    · simp only [single_apply, and_self, ite_true, w, mulVec, dotProduct]
      exact Finset.sum_congr rfl fun i _ => by ring
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
  have hz (i) (hi : i ≠ a) (j) : v (i,j) = 0 := by
    rw [← hu]
    simp [mulVec,dotProduct,Ne.symm hi]
  have hw : w ≠ 0 := by
    intro h
    apply hn
    funext z
    obtain ⟨i,j⟩ := z
    by_cases hi : i = a
    · subst i
      rw [ha,h,Pi.zero_apply,Pi.zero_apply]
    · exact hz i hi j
  have hs' (j) (hj : w j ≠ 0) : d j = s / p a := by
    rw [eq_div_iff (hp a).ne',mul_comm]
    exact hs (a,j) (by rwa [ha])
  obtain ⟨j,hj,hbj⟩ := ih w ⟨_,rfl⟩ hw (s / p a) hs' l
  refine ⟨(x k,j),?_,?_⟩
  · change p (x k) * d j = s / (f k * g l)
    rw [hx,hj,← mul_div_mul_comm,mul_div_cancel₀ _ (hp a).ne']
  · have he : ((Q ⊗ₖ B) *ᵥ v) (x k,j) = Q (x k) a * (B *ᵥ w) j := by
      simp only [mulVec,dotProduct,Fintype.sum_prod_type,kronecker_apply]
      rw [Finset.sum_eq_single a]
      · simp only [ha,Finset.mul_sum,mul_assoc]
      · intro i _ hi
        simp [hz i hi]
      · simp
    rw [he]
    exact mul_ne_zero (hq k) hbj

section
variable {p : Fin 2 → ℝ} {Q : Matrix (Fin 2) (Fin 2) ℂ}

private theorem weight_qubit_row (hp : 0 < p 1) (hlt : p 1 < p 0)
    (n k : ℕ) (hk : k ≤ n) :
    ∃ x : Fin n → Fin 2, (∏ i, p (x i)) = (p 0)^n / (p 0 / p 1)^k := by
  induction k generalizing n with
  | zero =>
    refine ⟨fun _ => 0,?_⟩
    simp
  | succ k ih =>
    cases n with
    | zero => exact (Nat.not_succ_le_zero _ hk).elim
    | succ n =>
      obtain ⟨x,hx⟩ := ih n (Nat.le_of_succ_le_succ hk)
      refine ⟨Fin.cons (α := fun _ => Fin 2) 1 x,?_⟩
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ,hx,pow_succ]
      have h0 := (hp.trans hlt).ne'
      have h1 := hp.ne'
      field_simp

theorem weight_qubit_max (hp : 0 < p 1) (hlt : p 1 < p 0)
    (h01 : Q 0 1 ≠ 0) (n : ℕ) :
    maximalRatio (fun x : Fin n → Fin 2 => ∏ i, p (x i))
      (tensorPowerMat Q n) ((p 0 / p 1)^n) := by
  constructor
  · refine ⟨fun _ => 0,fun _ => 1,?_,?_⟩
    · rw [tensorPowerMat_apply]
      exact Finset.prod_ne_zero_iff.mpr fun _ _ => h01
    · rw [← Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  · intro x y _
    rw [← Finset.prod_div_distrib]
    exact (orbit_ratio_max hp hlt x y).1

theorem weight_mask_qubit (hp : 0 < p 1) (hlt : p 1 < p 0)
    (Q : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) :
    weightMask (fun x => ∏ i, p (x i)) (tensorPowerMat Q n) ((p 0 / p 1)^n) =
      single (fun _ => 0) (fun _ => 1) ((Q 0 1)^n) := by
  ext x y
  simp only [weightMask,Matrix.of_apply,← Finset.prod_div_distrib,
    (orbit_ratio_max hp hlt x y).2, single_apply]
  by_cases h : x = (fun _ => 0) ∧ y = (fun _ => 1)
  · obtain ⟨rfl,rfl⟩ := h
    simp [tensorPowerMat_apply]
  · have h' : ¬ ((fun _ => 0) = x ∧ (fun _ => 1) = y) :=
      fun he => h ⟨he.1.symm,he.2.symm⟩
    simp [h,h']

theorem weight_list_qubit (hp : 0 < p 1) (hlt : p 1 < p 0)
    (_h01 : Q 0 1 ≠ 0) (hc : ∀ i, Q i 0 ≠ 0) (n : ℕ)
    (ih : weightList g d B T) :
    weightList (fun z : Fin (n+1) × β => (p 0 / p 1)^z.1.val * g z.2)
      (letterWeights p d n) (tensorPowerMat Q n ⊗ₖ B)
      (weightMask (fun x => ∏ i, p (x i)) (tensorPowerMat Q n) ((p 0 / p 1)^n) ⊗ₖ T) := by
  have hpos : ∀ i, 0 < p i := Fin.forall_fin_two.mpr ⟨hp.trans hlt,hp⟩
  choose x hx using fun k : Fin (n+1) => weight_qubit_row hp hlt n k.val
    (Nat.le_of_lt_succ k.isLt)
  rw [weight_mask_qubit hp hlt]
  refine weight_list_product (p := fun x => ∏ i, p (x i))
    (f := fun k : Fin (n+1) => (p 0 / p 1)^k.val)
    (fun u => Finset.prod_pos (fun _ _ => hpos _)) x ?_ ?_ ih
  · intro k
    rw [tensorPowerMat_apply]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => hc _
  · intro k
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using hx k

end
end QuantumCommon
