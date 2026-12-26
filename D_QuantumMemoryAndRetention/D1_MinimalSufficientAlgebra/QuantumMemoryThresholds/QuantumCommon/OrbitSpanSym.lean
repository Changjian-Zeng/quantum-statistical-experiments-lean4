import QuantumCommon.TensorRange

/-! The permutation sum on binary words has rank at most n+1. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory

variable {n : ℕ}

/-- Pullback by a permutation of the tensor factors. -/
def orbitPerm (σ : Equiv.Perm (Fin n)) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun x y => if x ∘ σ = y then 1 else 0

theorem orbitPerm_mulVec (σ : Equiv.Perm (Fin n))
    (x : (Fin n → Fin 2) → ℂ) (w : Fin n → Fin 2) :
    (orbitPerm σ *ᵥ x) w = x (w ∘ σ) := by
  simp [mulVec, dotProduct, orbitPerm]

theorem orbitPerm_commute (σ : Equiv.Perm (Fin n)) (Q : Matrix (Fin 2) (Fin 2) ℂ) :
    orbitPerm σ * tensorPowerMat Q n = tensorPowerMat Q n * orbitPerm σ := by
  ext x y
  have h (w : Fin n → Fin 2) : w ∘ σ = y ↔ w = y ∘ σ.symm := by
    constructor
    · rintro rfl
      ext i
      simp
    · rintro rfl
      ext i
      simp
  simp [Matrix.mul_apply, orbitPerm, h]
  rw [tensorPowerMat_apply,tensorPowerMat_apply]
  simpa using Equiv.prod_comp σ (fun i => Q (x i) (y (σ.symm i)))

/-- Unnormalized symmetrization on binary words. -/
def orbitSym (n : ℕ) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  ∑ σ : Equiv.Perm (Fin n), orbitPerm σ

theorem orbitSym_commute (n : ℕ) (Q : Matrix (Fin 2) (Fin 2) ℂ) :
    orbitSym n * tensorPowerMat Q n = tensorPowerMat Q n * orbitSym n := by
  simp only [orbitSym, Matrix.sum_mul, Matrix.mul_sum, orbitPerm_commute]

theorem orbitSym_mulVec (x : (Fin n → Fin 2) → ℂ) (w : Fin n → Fin 2) :
    (orbitSym n *ᵥ x) w = ∑ σ : Equiv.Perm (Fin n), x (w ∘ σ) := by
  simp only [orbitSym, Matrix.sum_mulVec, Finset.sum_apply, orbitPerm_mulVec]

theorem orbitSym_ne_zero {x : (Fin n → Fin 2) → ℂ} (hx : x ≠ 0)
    (hi : ∀ (σ : Equiv.Perm (Fin n)) (w : Fin n → Fin 2), x (w ∘ σ) = x w) :
    orbitSym n *ᵥ x ≠ 0 := by
  intro hz
  apply hx
  funext w
  have h := congrFun hz w
  rw [orbitSym_mulVec, Pi.zero_apply] at h
  simp only [hi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')

private def zeroCount (x : Fin n → Fin 2) : Fin (n + 1) :=
  ⟨Fintype.card {i // x i = 0}, Nat.lt_succ_of_le
    ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n))⟩

private theorem perm_of_zeroCount {x y : Fin n → Fin 2} (h : zeroCount x = zeroCount y) :
    ∃ σ : Equiv.Perm (Fin n), x ∘ σ = y := by
  have h0 : Fintype.card {i // y i = 0} = Fintype.card {i // x i = 0} :=
    congrArg Fin.val h.symm
  have h1 : Fintype.card {i // ¬y i = 0} = Fintype.card {i // ¬x i = 0} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, h0]
  let a := Fintype.equivOfCardEq h0
  let b := Fintype.equivOfCardEq h1
  let p := (Equiv.sumCompl fun i => y i = 0).symm
  let q := Equiv.sumCompl fun i => x i = 0
  refine ⟨p.trans ((Equiv.sumCongr a b).trans q), ?_⟩
  funext i
  by_cases hi : y i = 0
  · simp only [Function.comp_apply, Equiv.trans_apply, p, q,
      Equiv.sumCompl_symm_apply_of_pos (p := fun j => y j = 0) hi, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.sumCompl_apply_inl]
    exact (a ⟨i,hi⟩).property.trans hi.symm
  · simp only [Function.comp_apply, Equiv.trans_apply, p, q,
      Equiv.sumCompl_symm_apply_of_neg (p := fun j => y j = 0) hi, Equiv.sumCongr_apply, Sum.map_inr,
      Equiv.sumCompl_apply_inr]
    have hn := (b ⟨i,hi⟩).property
    have uniq : ∀ i : Fin 2, i ≠ 0 → i = 1 := by simp [Fin.forall_fin_two]
    exact (uniq _ hn).trans (uniq _ hi).symm

private theorem orbitSym_row {x y : Fin n → Fin 2} (h : zeroCount x = zeroCount y)
    (z : Fin n → Fin 2) : orbitSym n x z = orbitSym n y z := by
  obtain ⟨σ,rfl⟩ := perm_of_zeroCount h
  simp only [orbitSym,Matrix.sum_apply,orbitPerm,Matrix.of_apply]
  exact (Equiv.sum_comp (Equiv.mulLeft σ) (fun τ : Equiv.Perm (Fin n) =>
    if x ∘ τ = z then (1 : ℂ) else 0)).symm

/-- Rows of the symmetrizer factor through the number of zero letters. -/
theorem orbitSym_rank (n : ℕ) : (orbitSym n).rank ≤ n + 1 := by
  classical
  let rep (k : Fin (n + 1)) : Fin n → Fin 2 :=
    if h : ∃ x, zeroCount x = k then Classical.choose h else fun _ => 0
  have hr (x : Fin n → Fin 2) : zeroCount (rep (zeroCount x)) = zeroCount x := by
    have h : ∃ y, zeroCount y = zeroCount x := ⟨x,rfl⟩
    simp only [rep, dite_eq_left h, Classical.choose_spec h]
  let A : Matrix (Fin n → Fin 2) (Fin (n + 1)) ℂ :=
    Matrix.of fun x k => if zeroCount x = k then 1 else 0
  let B : Matrix (Fin (n + 1)) (Fin n → Fin 2) ℂ :=
    Matrix.of fun k y => orbitSym n (rep k) y
  have hab : orbitSym n = A * B := by
    ext x y
    simpa [A,B,Matrix.mul_apply] using orbitSym_row (hr x).symm y
  rw [hab]
  exact (rank_mul_le_left A B).trans ((rank_le_card_width A).trans_eq (Fintype.card_fin _))

end QuantumCommon
