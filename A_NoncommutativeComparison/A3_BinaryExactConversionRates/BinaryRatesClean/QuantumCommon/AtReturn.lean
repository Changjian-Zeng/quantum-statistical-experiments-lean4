import QuantumCommon.AtReturnVec

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1800000

variable {I O D : Type} [Fintype I] [Fintype O] [Fintype D] [DecidableEq D]
    [DecidableEq O] [DecidableEq I] [Nonempty I]

omit [DecidableEq O] [DecidableEq I] [Nonempty I] in
theorem atReturn_cross (A : Fin 2 → Matrix O (Option D) ℂ)
    (W : Fin 2 → D → Sq I) (r σ : D → ℝ)
    (hc : (A 0)ᴴ * A 1 = diagonal (fun g => ((g.elim 0 σ : ℝ):ℂ)))
    (hr : ∀ g, 0 < r g)
    (ht : ∀ g, ((W 0 g)ᴴ * W 1 g).trace = (r g:ℂ)*(σ g:ℂ)) :
    let L := jdRepairColumn (δ := fun _ => Option D) (atReturnEnd D I) (atReturnVec W r)
    let M := assemble (δ := fun _ => Option D) A
    ∀ x y : Σ _ : Fin 2, Option D, x.1 ≠ y.1 → (Mᴴ*M - ∑ e, (L e)ᴴ * L e) x y = 0 := by
  intro L M
  let H := Mᴴ*M - ∑ e, (L e)ᴴ * L e
  have hh : Hᴴ = H := by simp [H,conjTranspose_sub,conjTranspose_sum]
  have hv (s t : Option D) : H ⟨0,s⟩ ⟨1,t⟩ = 0 := by
    unfold H L
    rw [Matrix.sub_apply,Matrix.sum_apply,Fintype.sum_prod_type]
    change ((A 0)ᴴ*A 1) s t - _ = 0
    rw [hc]
    simp only [jdRepair_colGram,atReturnEnd]
    cases s with
    | none =>
      cases t <;> simp [Option.elim]
    | some g =>
      rw [Finset.sum_eq_single g]
      · by_cases h : t = some g
        · subst t
          simp only [Matrix.diagonal_apply_eq,ite_true,Option.elim_some]
          rw [atReturn_dot W r hr,ht,inv_mul_cancel_left₀
            (show (r g:ℂ) ≠ 0 by exact_mod_cast (hr g).ne'),sub_self]
        · simp [h,Matrix.diagonal_apply_ne _ (Ne.symm h)]
      · intro k _ hk
        simp [Ne.symm hk]
      · simp
  rintro ⟨i,s⟩ ⟨j,t⟩ hij
  change H ⟨i,s⟩ ⟨j,t⟩ = 0
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact hv _ _
  · rw [← hh,conjTranspose_apply]
    exact (congrArg star (hv t s)).trans (star_zero ℂ)
  · exact (hij rfl).elim

/-- A common recovery from the entire tag family. The private probabilities
    need not be positive. Equal words at different tags are charged separately. -/
theorem atReturn_exact (A : Fin 2 → Matrix O (Option D) ℂ) (p : Fin 2 → Option D → ℝ)
    (Y : Fin 2 → Sq I) (W : Fin 2 → D → Sq I) (r σ : D → ℝ)
    (ha : ∀ i, (A i)ᴴ * A i = 1)
    (hc : (A 0)ᴴ * A 1 = diagonal (fun g => ((g.elim 0 σ : ℝ):ℂ)))
    (hp : ∀ i, ∑ g, p i g = 1) (hy : ∀ i, IsQuantumState (Y i))
    (hr : ∀ g, 0 < r g)
    (hw : ∀ i g, ((W i g)ᴴ * W i g).trace = (r g:ℂ))
    (ht : ∀ g, ((W 0 g)ᴴ * W 1 g).trace = (r g:ℂ)*(σ g:ℂ))
    (hz : ∀ i, (∑ g, (((p i (some g)/r g:ℝ):ℂ) • (W i g * (W i g)ᴴ))) ≤ Y i) :
    Exact (fun i => A i * diagonal (fun g => (p i g:ℂ)) * (A i)ᴴ) Y := by
  let M := assemble (δ := fun _ => Option D) A
  let L := jdRepairColumn (δ := fun _ => Option D) (atReturnEnd D I) (atReturnVec W r)
  refine jdDiag_exact M (fun i => diagonal (fun g => (p i g:ℂ))) Y L ?_ hy
    (atReturn_cross A W r σ hc hr ht)
    (fun i => jdRepair_colPos _ _ M i (ha i) (atReturn_mass W r hr hw i)) ?_
  · intro i
    change (A i * diagonal (fun g => (p i g:ℂ)) * (A i)ᴴ).trace = 1
    rw [trace_mul_cycle,ha,Matrix.one_mul,trace_diagonal,← Complex.ofReal_sum,hp,Complex.ofReal_one]
  · intro i
    simp only [L,jdRepair_colOut,atReturnEnd,Fintype.sum_prod_type,atReturn_out W r hr]
    exact (sub_nonneg.mpr (hz i)).posSemidef

end QuantumCommon
