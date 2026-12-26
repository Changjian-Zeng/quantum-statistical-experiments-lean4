import QuantumCommon.PolarBoundCore
import QuantumCommon.PolarTensor
import Mathlib.Data.Sym.Card

/-! Polynomial quantum register dimension for an arbitrary Hermitian family. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory

variable {ι σ : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

private def polarColumns (x : Fin n → ι) : Submodule ℂ ((Fin n → ι) → ℂ) :=
  Submodule.span ℂ (Set.range (fun A : Matrix ι ι ℂ =>
    tensorPowerMat A n *ᵥ Pi.single x (1:ℂ)))

private theorem polarColumns_stable (x : Fin n → ι) (A : Matrix ι ι ℂ)
    (v : (Fin n → ι) → ℂ) (hv : v ∈ polarColumns x) :
    tensorPowerMat A n *ᵥ v ∈ polarColumns x := by
  unfold polarColumns at hv ⊢
  induction hv using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨B, rfl⟩ := hy
    exact Submodule.subset_span ⟨A * B, by rw [mulVec_mulVec, tensorPowerMat_mul]⟩
  | zero => rw [mulVec_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [mulVec_add]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy => rw [mulVec_smul]; exact Submodule.smul_mem _ c hy

private def polarPairs (x y : Fin n → ι) : Sym (ι × ι) n :=
  ⟨(Finset.univ : Finset (Fin n)).val.map (fun i => (y i, x i)), by simp⟩

private theorem polarColumns_bound (x : Fin n → ι) :
    Module.finrank ℂ (polarColumns x) ≤ (Fintype.card ι ^ 2 + n - 1).choose n := by
  let L : (Sym (ι × ι) n → ℂ) →ₗ[ℂ] ((Fin n → ι) → ℂ) :=
    { toFun := fun f y => f (polarPairs x y)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he : polarColumns x ≤ LinearMap.range L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨A, rfl⟩
    refine ⟨fun s => (s.val.map fun p => A p.1 p.2).prod, ?_⟩
    funext y
    simp only [mulVec_single_one]
    change (((Finset.univ : Finset (Fin n)).val.map fun i => (y i, x i)).map
      fun p => A p.1 p.2).prod = tensorPowerMat A n y x
    rw [Multiset.map_map, tensorPowerMat_apply]
    rfl
  refine (Submodule.finrank_mono he).trans (L.finrank_range_le.trans ?_)
  rw [Module.finrank_pi, Sym.card_sym_eq_choose, Fintype.card_prod, sq]

/-- For each fixed alphabet, the size of a common quantum register is
bounded by a polynomial in the number of copies. -/
theorem viaMemory_power_bound (X : σ → Matrix ι ι ℂ)
    (hx : ∀ i, (X i).IsHermitian) (n : ℕ) :
    ViaMemory ((Fintype.card ι ^ 2 + n - 1).choose n)
      (fun i => tensorPowerMat (X i) n) (fun i => tensorPowerMat (X i) n) := by
  apply (viaMemory_self_rank _ _).mpr
  refine polar_coordinate_bound _ (fun i => tensorPowerMat_isHermitian (hx i) n)
    polarColumns ?_ (fun x i => polarColumns_stable x (X i)) polarColumns_bound
  intro x
  exact Submodule.subset_span ⟨1, by simp only [tensorPowerMat_one, one_mulVec]⟩

end QuantumCommon
