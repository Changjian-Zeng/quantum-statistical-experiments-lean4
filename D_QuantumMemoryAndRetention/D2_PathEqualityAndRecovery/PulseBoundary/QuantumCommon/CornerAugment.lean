import QuantumCommon.CornerFamily

/-! A faithful element in the complex linear span of the Hermitian
inputs suffices as a reference. Neither the channel nor the branch
representation changes when the reference is adjoined. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {N : ℕ} {σ : Type} {k : ℕ}
    (X : σ → Matrix (Fin N) (Fin N) ℂ)

def cornerAdjoin (P : Matrix (Fin N) (Fin N) ℂ) : Option σ → Matrix (Fin N) (Fin N) ℂ
  | none => P
  | some i => X i

variable {P : Matrix (Fin N) (Fin N) ℂ}

theorem cornerAdjoin_rankExact_iff (hp : P ∈ Submodule.span ℂ (Set.range X)) :
    RankExact k (cornerAdjoin X P) (cornerAdjoin X P) ↔ RankExact k X X := by
  constructor
  · rintro ⟨Φ,hr,hx⟩
    exact ⟨Φ,hr,fun i => hx (some i)⟩
  · rintro ⟨Φ,hr,hx⟩
    refine ⟨Φ,hr,?_⟩
    rintro (_|i)
    · change Φ.toLinearMap P = P
      induction hp using Submodule.span_induction with
      | mem A h => obtain ⟨i,rfl⟩ := h; exact hx i
      | zero => exact map_zero _
      | add A B _ _ ha hb => rw [map_add, ha, hb]
      | smul c A _ ha => rw [map_smul, ha]
    · exact hx i

theorem cornerAdjoin_rowComm (hp : P ∈ Submodule.span ℂ (Set.range X)) :
    rowComm (cornerAdjoin X P) = rowComm X := by
  ext A
  constructor
  · exact fun h i => h (some i)
  · intro h
    rintro (_|i)
    · change A * P = P * A
      induction hp using Submodule.span_induction with
      | mem B hb => obtain ⟨i,rfl⟩ := hb; exact h i
      | zero => rw [Matrix.mul_zero,Matrix.zero_mul]
      | add B C _ _ hb hc => rw [Matrix.mul_add, Matrix.add_mul, hb, hc]
      | smul c B _ hb => rw [Matrix.mul_smul, Matrix.smul_mul, hb]
    · exact h i

theorem cornerAdjoin_hermitian (hp : P.IsHermitian) (hx : ∀ i, (X i).IsHermitian) :
    ∀ j, (cornerAdjoin X P j).IsHermitian
  | none => hp
  | some i => hx i

variable [Fintype σ]

def cornerWeighted (c : σ → ℝ) : Option σ → Matrix (Fin N) (Fin N) ℂ :=
  cornerAdjoin X (∑ i, (c i : ℂ) • X i)

private theorem corner_weighted_mem (c : σ → ℝ) :
    (∑ i, (c i : ℂ) • X i) ∈ Submodule.span ℂ (Set.range X) :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
    (Set.mem_range_self i))

theorem cornerWeighted_rankExact_iff (c : σ → ℝ) :
    RankExact k (cornerWeighted X c) (cornerWeighted X c) ↔ RankExact k X X :=
  cornerAdjoin_rankExact_iff X (corner_weighted_mem X c)

theorem cornerWeighted_rowComm (c : σ → ℝ) :
    rowComm (cornerWeighted X c) = rowComm X :=
  cornerAdjoin_rowComm X (corner_weighted_mem X c)

theorem cornerWeighted_hermitian (c : σ → ℝ) (hx : ∀ i, (X i).IsHermitian) :
    ∀ j, (cornerWeighted X c j).IsHermitian := by
  apply cornerAdjoin_hermitian X _ hx
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [conjTranspose_smul, (hx i).eq, Complex.star_def, Complex.conj_ofReal]

def cornerAugment : Option σ → Matrix (Fin N) (Fin N) ℂ :=
  cornerAdjoin X (∑ i, X i)

private theorem corner_sum_mem :
    (∑ i, X i) ∈ Submodule.span ℂ (Set.range X) :=
  Submodule.sum_mem _ fun i _ => Submodule.subset_span (Set.mem_range_self i)

theorem cornerAugment_rankExact_iff :
    RankExact k (cornerAugment X) (cornerAugment X) ↔ RankExact k X X :=
  cornerAdjoin_rankExact_iff X (corner_sum_mem X)

theorem cornerAugment_rowComm : rowComm (cornerAugment X) = rowComm X :=
  cornerAdjoin_rowComm X (corner_sum_mem X)

theorem cornerAugment_hermitian (hx : ∀ i, (X i).IsHermitian) :
    ∀ j, (cornerAugment X j).IsHermitian := by
  apply cornerAdjoin_hermitian X _ hx
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => (hx i).eq

end QuantumCommon
