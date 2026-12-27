import NcCostRebase

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert

variable {m : ℕ} {D I O U : Type} [Fintype U] [DecidableEq U] [Fintype D] [DecidableEq D]
    [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] {M : ℝ}

omit [Fintype D] [DecidableEq D] in
theorem letter_weight_mono {N : ℝ} (h : M ≤ N) (a : Letter D) :
    LetterWeight M a ≤ LetterWeight N a := by
  cases a <;> simp [h]

omit [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] in
theorem atom_weight_mono {N : ℝ} (h : 1 ≤ M) (hm : M ≤ N) (a : Atom m D I O) :
    AtomWeight M a ≤ AtomWeight N a :=
  prod_le_prod₀ (fun _ _ => zero_le_one.trans (letter_weight_ge h _))
    (fun _ _ => letter_weight_mono hm _)

theorem nu_mono {N : ℝ} (h : 1 ≤ M) (hm : M ≤ N) (A : Super m D I O) :
    Nu M A ≤ Nu N A := by
  apply le_nu
  rintro s ⟨ι,_,c,a,ha,rfl⟩
  rw [← ha]
  exact (nu_le_decomp h c a).trans (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (atom_weight_mono h hm _) (norm_nonneg _))

theorem dim_cd_mono {d n : ℕ} (h : d ≤ n) : DimCd d ≤ DimCd n :=
  mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_le_add_left (Nat.cast_le.mpr h) 1) 8)
    (by norm_num)

theorem dim_cd_one (d : ℕ) : 1 ≤ DimCd d :=
  one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)))

theorem dim_cd_weight (d : ℕ) (h : 1 ≤ M) : 1 ≤ DimCd d * M :=
  one_le_mul_of_one_le_of_one_le (dim_cd_one d) h

omit [DecidableEq D] in
theorem iso_card (V : Matrix D U ℂ) (hv : Vᴴ * V = 1) : Fintype.card U ≤ Fintype.card D := by
  have hh := Matrix.rank_mul_le_right Vᴴ V
  rw [hv,Matrix.rank_one] at hh
  exact hh.trans V.rank_le_card_height

theorem nu_rebase_dim (V : Matrix D U ℂ) (hv : Vᴴ * V = 1) (h : 1 ≤ M)
    (A : Super m D I O) :
    Nu M (ExtendSlots (RebaseSlot V) A) ≤ Nu (DimCd (Fintype.card D)*M) A :=
  (nu_rebase V hv h A).trans (nu_mono (dim_cd_weight _ h)
    (mul_le_mul_of_nonneg_right (dim_cd_mono (iso_card V hv)) (zero_le_one.trans h)) _)

theorem nu_rebase_lift (Q : Type) [Fintype Q] [DecidableEq Q] (u : U)
    (V : Matrix D U ℂ) (hv : Vᴴ * V = 1) (h : 1 ≤ M) (A : Super m D I O) :
    Nu M (ExtendSlots (LiftSlot Q u) (ExtendSlots (RebaseSlot V) A)) ≤
      Nu (DimCd (Fintype.card D) * (DimCd (Fintype.card (U ⊕ Q)) * M)) A :=
  (nu_lift Q u h _).trans (nu_rebase_dim V hv (dim_cd_weight _ h) A)

end NoncommutingTargetRates
