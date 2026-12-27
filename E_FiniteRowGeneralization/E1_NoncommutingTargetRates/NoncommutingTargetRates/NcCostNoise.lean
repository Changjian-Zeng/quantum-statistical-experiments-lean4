import NcCostFloor

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert

variable (U Q : Type) [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    {γ M : ℝ}

theorem super_trace_sum {D R : Type} [Fintype R] [DecidableEq R] {m : ℕ}
    (F : Fin m → Sq (D × D)) :
    SuperTensor F (Matrix.of fun _ : Unit × Unit => fun y : R × R => (1 : Sq R) y.1 y.2) =
      ∑ i : R, SuperTensor F (Matrix.single ((),()) (i,i) 1) := by
  ext x y
  have hx : ((),()) = x.2 := Subsingleton.elim _ _
  simp only [Matrix.sum_apply,of_apply,Matrix.one_apply,Matrix.single_apply,hx,true_and,
    ← Finset.sum_mul]
  obtain ⟨f,a,b⟩ := y
  simp only [Prod.mk.injEq]
  have he : (∑ i : R, if i = a ∧ i = b then (1:ℂ) else 0) = ite (a = b) 1 0 := by
    simp [ite_and]
  rw [he]

theorem nu_floor_trace (m : ℕ) (U Q R : Type) [Fintype U] [DecidableEq U]
    [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R]
    (h : 1 ≤ M) (hg : 0 ≤ γ) (hg' : γ ≤ 1) :
    Nu M (FloorSuper m U Q R γ) ≤
      Fintype.card R * (1 + DimCd (Fintype.card (U ⊕ Q)) * M * γ)^m := by
  let F (_ : Fin m) := FloorSlot (FloorMap U Q γ)
  have he : FloorSuper m U Q R γ = ∑ i : R, SuperTensor F (Matrix.single ((),()) (i,i) 1) :=
    super_trace_sum F
  rw [he]
  refine (nu_sum_le h _ _).trans ?_
  refine le_trans (sum_le_sum fun i _ =>
    nu_tensor h F (fun _ => _) (fun _ => floor_letter_cost U Q h hg hg') ((),()) (i,i)) ?_
  rw [prod_const,card_univ,Fintype.card_fin,sum_const,card_univ,nsmul_eq_mul]

theorem nu_floor (m : ℕ) (U Q : Type) [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    (h : 1 ≤ M) (hg : 0 ≤ γ) (hg' : γ ≤ 1) :
    Nu M (FloorSuper m U Q Unit γ) ≤ (1 + DimCd (Fintype.card (U ⊕ Q)) * M * γ)^m := by
  simpa only [Fintype.card_unit,Nat.cast_one,one_mul] using nu_floor_trace m U Q Unit h hg hg'

end NoncommutingTargetRates
