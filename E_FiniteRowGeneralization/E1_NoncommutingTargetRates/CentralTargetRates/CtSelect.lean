import CtResetTensor
import CtMartKernel
import CtPositive
import CtTrimSupply

namespace CentralTargetRates
open Matrix QuantumCommon QCert BlockDiagMemory Finset Filter Topology CatalystCenterPetz
open scoped MatrixOrder ComplexOrder ENNReal Kronecker
variable {T I J D : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : T → Sq I} {Y : T → Sq J}


variable {k m : ℕ}

theorem select_exact (f : Fin k ↪ Fin m) (R : T → Fin m → Sq J)
    (hR : ∀ i j, (R i j).trace = 1) :
    Exact (fun i => SlotTensor (R i)) (fun i => SlotTensor (R i ∘ f)) := by
  classical
  let S := {j : Fin m // j ∉ Set.range f}
  let e : Fin k ⊕ S ≃ Fin m :=
    ((Equiv.ofInjective f f.injective).sumCongr (Equiv.refl S)).trans
      (Equiv.sumCompl (· ∈ Set.range f))
  let g := fun j : S => e (.inr j)
  let q := (e.symm.arrowCongr (Equiv.refl J)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  let C := fun i => Matrix.of fun x y : S → J => ∏ j, R i (g j) (x j) (y j)
  have hC (i : T) : (C i).trace = 1 := by
    simp only [C,trace,Matrix.diag,Matrix.of_apply]
    rw [← Fintype.prod_sum (fun j : S => fun x => R i (g j) x x)]
    change ∏ j : S, (R i (g j)).trace = _
    simp [hR]
  let A := fun i => SlotTensor (R i ∘ f)
  have h := (common_relabel_iff q (Equiv.refl _) _ _).mp (exact_drop A C hC)
  have eq : (fun i => ((A i) ⊗ₖ C i).submatrix q q) = fun i => SlotTensor (R i) := by
    funext i
    ext x y
    simp only [submatrix_apply,kroneckerMap_apply,C,A,Matrix.of_apply,Function.comp_apply]
    rw [← e.prod_comp (fun j => R i j (x j) (y j)),Fintype.prod_sum_type]
    rfl
  rw [← eq]
  exact h

theorem select_cut (f : Fin (k+1) ↪o Fin m) (a : Unit ⊕ Fin k) :
    ∃ g : Fin k ↪ Fin m, ∀ w : Fin m → D,
      w ∘ g = CutWord (fun j => w (f j.castSucc)) (w (f (Fin.last k))) a := by
  cases a with
  | inl u => exact ⟨⟨fun j => f j.castSucc,f.injective.comp (Fin.castSucc_injective _)⟩,fun _ => rfl⟩
  | inr r =>
    let g := Function.update (fun j : Fin k => f j.castSucc) r (f (Fin.last k))
    have hg : Function.Injective g := by
      intro x y
      by_cases hx : x = r <;> by_cases hy : y = r <;>
        simp [g,hx,hy,f.injective.eq_iff,Ne.symm] 
    refine ⟨⟨g,hg⟩,fun w => ?_⟩
    funext j
    by_cases h : j = r <;> simp [g,h]

end CentralTargetRates
