import QuantumCommon.PulseProject
import QuantumCommon.PulseReturnPair

noncomputable section
namespace QuantumCommon
open Matrix
open scoped ComplexOrder MatrixOrder

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable (G : StarSubalgebra ℂ (PulseSpace ι κ))

def pulseSumTrace : PulseSpace ι κ →ₗ[ℂ] ℂ where
  toFun T := trace T.1 + trace T.2
  map_add' := by
    intro S T
    simp only [Prod.fst_add, Prod.snd_add, trace_add]
    abel
  map_smul' := by
    intro a T
    change trace (a • T.1) + trace (a • T.2) = a • (trace T.1 + trace T.2)
    rw [trace_smul, trace_smul, smul_add]

omit [DecidableEq ι] [DecidableEq κ] in
theorem pulse_sum_cycle (U V : PulseSpace ι κ) :
    pulseSumTrace (U*V) = pulseSumTrace (V*U) := by
  change trace (U.1 * V.1) + trace (U.2 * V.2) =
    trace (V.1 * U.1) + trace (V.2 * U.2)
  rw [trace_mul_comm U.1, trace_mul_comm U.2]

omit [DecidableEq ι] [DecidableEq κ] in
theorem pulse_sum_star (U : PulseSpace ι κ) :
    pulseSumTrace (star U) = star (pulseSumTrace U) := by
  change trace U.1ᴴ + trace U.2ᴴ = star (trace U.1 + trace U.2)
  rw [trace_conjTranspose, trace_conjTranspose, star_add]

theorem pulse_sum_unique (U : PulseSpace ι κ) (hU : U ∈ G)
    (h : ∀ V ∈ G, pulseSumTrace (U * V) = 0) : U = 0 := by
  have hz := h (star U) (star_mem hU)
  change trace (U.1 * U.1ᴴ) + trace (U.2 * U.2ᴴ) = 0 at hz
  have h₁ : 0 ≤ trace (U.1 * U.1ᴴ) := (Matrix.posSemidef_self_mul_conjTranspose U.1).trace_nonneg
  have h₂ : 0 ≤ trace (U.2 * U.2ᴴ) := (Matrix.posSemidef_self_mul_conjTranspose U.2).trace_nonneg
  have he := (add_eq_zero_iff_of_nonneg h₁ h₂).mp hz
  apply Prod.ext
  · exact pulse_faithful Matrix.PosDef.one _ (by rw [Matrix.mul_one]; exact he.1)
  · exact pulse_faithful Matrix.PosDef.one _ (by rw [Matrix.mul_one]; exact he.2)

def pulseSumForm (T : PulseSpace ι κ) : G →ₗ[ℂ] ℂ where
  toFun V := pulseSumTrace (T*V.val)
  map_add' := by
    intro V W
    change pulseSumTrace (T*(V.val+W.val)) = _
    rw [mul_add, map_add]
  map_smul' := by
    intro a V
    change pulseSumTrace (T*(a • V.val)) = _
    rw [mul_smul_comm, map_smul]; rfl

def pulseSumDual : G →ₗ[ℂ] G →ₗ[ℂ] ℂ where
  toFun T := pulseSumForm G T.val
  map_add' := by
    intro T S
    apply LinearMap.ext
    intro V
    change pulseSumTrace ((T.val + S.val)*V.val) =
      pulseSumTrace (T.val*V.val) + pulseSumTrace (S.val*V.val)
    rw [add_mul, map_add]
  map_smul' := by
    intro a T
    apply LinearMap.ext
    intro V
    change pulseSumTrace ((a • T.val)*V.val) = a • pulseSumTrace (T.val*V.val)
    rw [smul_mul_assoc, map_smul]

theorem pulse_sum_project (H : PulseSpace ι κ) :
    ∃ U ∈ G, ∀ V ∈ G, pulseSumTrace (U*V) = pulseSumTrace (H*V) := by
  let : FiniteDimensional ℂ G := inferInstanceAs (FiniteDimensional ℂ G.toSubalgebra.toSubmodule)
  have hinj : Function.Injective (pulseSumDual G) := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro U hU
    exact Subtype.ext (pulse_sum_unique G U.val U.property
      (fun V hV => DFunLike.congr_fun hU (⟨V,hV⟩ : G)))
  have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Module.finrank_linearMap]; simp)).mp hinj
  obtain ⟨U,hU⟩ := hsur (pulseSumForm G H)
  exact ⟨U.val,U.property,fun V hV => DFunLike.congr_fun hU (⟨V,hV⟩ : G)⟩

end QuantumCommon
