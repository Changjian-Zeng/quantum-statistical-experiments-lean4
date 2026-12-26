import QuantumCommon.PulseProject
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable (G : StarSubalgebra ℂ (Matrix ι ι ℂ × Matrix κ κ ℂ))
  {ρ : Matrix ι ι ℂ} {σ : Matrix κ κ ℂ}


theorem pulse_recover_unique (hσ : σ.PosDef)
    {U V : Matrix ι ι ℂ × Matrix κ κ ℂ} (hu : U ∈ G) (hv : V ∈ G)
    (h : ∀ R ∈ G, trace (U.2 * R.2 * σ) = trace (V.2 * R.2 * σ)) :
    U.2 = V.2 := by
  apply sub_eq_zero.mp
  apply pulse_faithful hσ
  rw [Matrix.sub_mul,Matrix.sub_mul,trace_sub,sub_eq_zero]
  exact h (star (U-V)) (star_mem (G.sub_mem hu hv))

theorem pulse_recover_map (hρ : ρ.PosDef) (hσ : σ.PosDef)
    (he : ∀ V ∈ G, trace (ρ*V.1) = trace (σ*V.2)) :
    ∃ T : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ,
      (∀ X, ∃ V ∈ G, V.2 = T X) ∧
      ∀ X, ∀ V ∈ G, trace (T X * V.2 * σ) = trace (X * V.1) := by
  choose U hu hu' using pulse_project G hρ hσ he
  have h (X : Matrix ι ι ℂ) (V) (hv : V ∈ G) :
      trace ((U X).2 * V.2 * σ) = trace (X * V.1) := by
    rw [← hu' X V hv,trace_mul_comm,trace_mul_comm ((U X).1 * V.1)]
    exact (he (U X * V) (G.mul_mem (hu X) hv)).symm
  let T : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ :=
    { toFun := fun X => (U X).2
      map_add' := by
        intro X Y
        apply pulse_recover_unique G hσ (hu (X+Y)) (G.add_mem (hu X) (hu Y))
        intro V hv
        change _ = trace (((U X).2+(U Y).2)*V.2*σ)
        rw [h _ _ hv,Matrix.add_mul,trace_add,Matrix.add_mul,Matrix.add_mul,trace_add,h _ _ hv,h _ _ hv]
      map_smul' := by
        intro c X
        apply pulse_recover_unique G hσ (hu (c • X)) (G.smul_mem (hu X) c)
        intro V hv
        change _ = trace ((c • (U X).2)*V.2*σ)
        rw [h _ _ hv,Matrix.smul_mul,trace_smul,Matrix.smul_mul,Matrix.smul_mul,trace_smul,h _ _ hv] }
  exact ⟨T,fun X => ⟨U X,hu X,rfl⟩,h⟩

end QuantumCommon
