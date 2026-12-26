import QuantumCommon.QubitWindowBound

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable (G : StarSubalgebra ℂ (Matrix ι ι ℂ × Matrix κ κ ℂ))
  {ρ : Matrix ι ι ℂ} {σ : Matrix κ κ ℂ}


theorem pulse_faithful (hρ : ρ.PosDef) (U : Matrix ι ι ℂ)
    (h : trace (U*Uᴴ*ρ) = 0) : U = 0 := by
  have he : Uᴴ*ρ*U = 0 :=
    (hρ.posSemidef.conjTranspose_mul_mul_same U).trace_eq_zero_iff.mp
      (by rw [trace_mul_cycle]; exact h)
  ext i j
  have hz : U.col j = 0 := by
    by_contra hne
    have hp := hρ.dotProduct_mulVec_pos hne
    have ht : star (U.col j) ⬝ᵥ (ρ *ᵥ U.col j) = 0 := by
      rw [← mulVec_single_one, star_mulVec, dotProduct_mulVec,
        vecMul_vecMul, dotProduct_mulVec, vecMul_vecMul, he]
      simp
    exact hp.ne' ht
  exact congrFun hz i

set_option maxHeartbeats 1200000 in
theorem pulse_project_unique (hρ : ρ.PosDef) (hσ : σ.PosDef)
    (he : ∀ V ∈ G, trace (ρ*V.1) = trace (σ*V.2))
    (U : Matrix ι ι ℂ × Matrix κ κ ℂ) (hU : U ∈ G)
    (h : ∀ V ∈ G, trace (U.1*V.1*ρ) = 0) : U.1 = 0 ∧ U.2 = 0 := by
  have h₁ := h (star U) (star_mem hU)
  change trace (U.1 * U.1ᴴ * ρ) = 0 at h₁
  refine ⟨pulse_faithful hρ _ h₁,pulse_faithful hσ _ ?_⟩
  have hhU : star U ∈ G := star_mem hU
  have hh := he (U*star U) (G.mul_mem hU hhU)
  change trace (ρ*(U.1*U.1ᴴ)) = trace (σ*(U.2*U.2ᴴ)) at hh
  rw [trace_mul_comm,← hh,trace_mul_comm,h₁]

def pulsePairing (ρ : Matrix ι ι ℂ) : G →ₗ[ℂ] G →ₗ[ℂ] ℂ where
  toFun U :=
    { toFun := fun V => trace (U.val.1*V.val.1*ρ)
      map_add' := by
        intro A B
        change trace (_ * (A.val.1+B.val.1) * _) = _
        rw [Matrix.mul_add,Matrix.add_mul,trace_add]
      map_smul' := by
        intro c A
        change trace (_ * (c • A.val.1) * _) = _
        rw [Matrix.mul_smul,Matrix.smul_mul,trace_smul]; rfl }
  map_add' := by
    intro A B
    apply LinearMap.ext
    intro V
    change trace ((A.val.1+B.val.1)*V.val.1*ρ) = _ + _
    rw [Matrix.add_mul,Matrix.add_mul,trace_add]; rfl
  map_smul' := by
    intro c A
    apply LinearMap.ext
    intro V
    change trace ((c • A.val.1)*V.val.1*ρ) = _
    rw [Matrix.smul_mul,Matrix.smul_mul,trace_smul]; rfl

set_option maxHeartbeats 1000000 in
theorem pulse_project (hρ : ρ.PosDef) (hσ : σ.PosDef)
    (he : ∀ V ∈ G, trace (ρ*V.1) = trace (σ*V.2))
    (T : Matrix ι ι ℂ) :
    ∃ U ∈ G, ∀ V ∈ G, trace (U.1*V.1*ρ) = trace (T*V.1) := by
  let : FiniteDimensional ℂ G := inferInstanceAs (FiniteDimensional ℂ G.toSubalgebra.toSubmodule)
  have hinj : Function.Injective (pulsePairing G ρ) := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro U hU
    have hz := pulse_project_unique G hρ hσ he U.val U.property
      (fun V hV => DFunLike.congr_fun hU (⟨V,hV⟩ : G))
    exact Subtype.ext (Prod.ext hz.1 hz.2)
  have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Module.finrank_linearMap]; simp)).mp hinj
  let l : G →ₗ[ℂ] ℂ :=
    { toFun := fun V => trace (T*V.val.1)
      map_add' := by
        intro A B
        change trace (T * (A.val.1+B.val.1)) = _
        rw [Matrix.mul_add,trace_add]
      map_smul' := by
        intro c A
        change trace (T * (c • A.val.1)) = _
        rw [Matrix.mul_smul,trace_smul]; rfl }
  obtain ⟨U,hU⟩ := hsur l
  exact ⟨U.val,U.property,fun V hV => DFunLike.congr_fun hU (⟨V,hV⟩ : G)⟩

end QuantumCommon
