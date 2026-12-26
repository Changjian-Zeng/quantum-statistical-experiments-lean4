import QuantumCommon.TapWord
import QuantumCommon.OrbitProduct
import QuantumCommon.ArcWord
import QuantumCommon.PolarSpan

/-! One fixed auxiliary slice of the range carries every system word.
The auxiliary scalar is required to be nonzero only at the origin. -/
noncomputable section
namespace QuantumCommon
open Matrix CatalystCenterPetz Filter Topology
open scoped Kronecker
variable {σ : Type} {d a : ℕ} {X : σ → Matrix (Fin d) (Fin d) ℂ}
    {E : Matrix (Fin d) (Fin d) ℂ}
    {K : Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ}
    {u : Fin d → ℂ} {w : Fin a → ℂ}

private def tap_restrict (K : Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ) (w : Fin a → ℂ) :
    LinearMap.range K.mulVecLin →ₗ[ℂ] (Fin d → ℂ) where
  toFun y i := ∑ j, star (w j) * y.val (i,j)
  map_add' y z := by
    funext i
    simp only [Submodule.coe_add,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c y := by
    funext i
    simp only [Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

private theorem tap_pairing (H : ℂ → Matrix (Fin a) (Fin a) ℂ)
    (hh : arcEntire H) (w : Fin a → ℂ) :
    Differentiable ℂ (fun z => star w ⬝ᵥ (H z *ᵥ w)) := by
  simp only [mulVec,dotProduct]
  apply Differentiable.fun_sum
  intro i _
  apply Differentiable.const_mul
  exact Differentiable.fun_sum fun j _ => (hh i j).mul_const _

theorem tap_pair_nonzero {Q A : Matrix (Fin a) (Fin a) ℂ} {b : ℂ}
    (hq : Q.IsHermitian) (hw : w ≠ 0) (hf : Q *ᵥ w = w) (hb : b ≠ 0)
    (ha : Q * A * Q = b • Q) : star w ⬝ᵥ (A *ᵥ w) ≠ 0 := by
  have h : star w ᵥ* Q = star w := by
    simpa only [Matrix.star_mulVec,hq.eq] using congrArg star hf
  have h' : star w ⬝ᵥ ((Q * A * Q) *ᵥ w) ≠ 0 := by
    rw [ha,Matrix.smul_mulVec,hf,dotProduct_smul,smul_eq_mul]
    exact mul_ne_zero hb ((BlockDiagMemory.star_dotProduct_self_eq_zero_iff w).not.mpr hw)
  rwa [← mulVec_mulVec,hf,← mulVec_mulVec,dotProduct_mulVec,h] at h'

theorem tap_slice (hx : ∀ i, (X i).IsHermitian)
    (he : IsMinProjIn (rowComm X) E) (hu : u ≠ 0) (heu : E *ᵥ u = u)
    (hf : (fun z => u z.1 * w z.2) ∈ LinearMap.range K.mulVecLin)
    (h : ∀ l : List σ, ∃ (G : ℂ → Matrix (Fin d) (Fin d) ℂ)
      (H : ℂ → Matrix (Fin a) (Fin a) ℂ), arcEntire G ∧ arcEntire H ∧
      G 1 = (l.map X).prod ∧ (∀ z, K * (G z ⊗ₖ H z) = (G z ⊗ₖ H z) * K) ∧
      star w ⬝ᵥ (H 0 *ᵥ w) ≠ 0) : E.rank ≤ K.rank := by
  let M := LinearMap.range (tap_restrict K w)
  have hword (l : List σ) : tapWord X l u ∈ M := by
    obtain ⟨G,H,hg,hh,h1,hk,hn⟩ := h l
    rw [tapWord_prod,← h1]
    apply polar_span_mulVec M G u hg
    filter_upwards [((tap_pairing H hh w).continuous.continuousAt).eventually_ne hn] with z hz
    apply (M.smul_mem_iff hz).mp
    have hmem : (fun i => (G z *ᵥ u) i.1 * (H z *ᵥ w) i.2) ∈ LinearMap.range K.mulVecLin := by
      obtain ⟨x,hx'⟩ := hf
      rw [mulVecLin_apply] at hx'
      refine ⟨(G z ⊗ₖ H z) *ᵥ x,?_⟩
      rw [mulVecLin_apply,mulVec_mulVec,hk,← mulVec_mulVec,hx',orbit_product_vector]
    refine ⟨⟨_,hmem⟩,?_⟩
    funext i
    change (∑ j, star (w j) * ((G z *ᵥ u) i * (H z *ᵥ w) j)) =
      (star w ⬝ᵥ (H z *ᵥ w)) * (G z *ᵥ u) i
    rw [dotProduct,Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by simp only [Pi.star_apply]; ring
  have hle : LinearMap.range E.mulVecLin ≤ M := by
    rw [tap_range_eq hx he hu heu]
    apply Submodule.span_le.mpr
    rintro _ ⟨l,rfl⟩
    exact hword l
  exact (Submodule.finrank_mono hle).trans (LinearMap.finrank_range_le (tap_restrict K w))

end QuantumCommon
