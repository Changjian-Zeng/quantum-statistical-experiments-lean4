import QuantumCommon.CenterReach
import QuantumCommon.WalkSupport

/-! Orthonormal coordinates on a nonzero intersection of matrix ranges. -/
namespace QuantumCommon
open Matrix
open scoped ComplexOrder MatrixOrder

variable {d r : ℕ} {σ : Type} {Y : σ → Matrix (Fin d) (Fin d) ℂ}

/-- The columns span the entire common range, with no restriction on its multiplicity.
Each column has a preimage under every row. -/
theorem common_support_basis (common : ∃ x, x ≠ 0 ∧ ∀ i, ∃ z, Y i *ᵥ z = x) :
    ∃ r : ℕ, 0 < r ∧ ∃ (V : Matrix (Fin d) (Fin r) ℂ) (F : σ → Matrix (Fin d) (Fin r) ℂ),
      Vᴴ * V = 1 ∧ (∀ i, Y i * F i = V) ∧
      ∀ x, (∀ i, ∃ z, Y i *ᵥ z = x) → V *ᵥ (Vᴴ *ᵥ x) = x := by
  let W : Submodule ℂ (Fin d → ℂ) := ⨅ i, LinearMap.range (Y i).mulVecLin
  have hw (x) : x ∈ W ↔ ∀ i, ∃ z, Y i *ᵥ z = x := by
    simp only [W, Submodule.mem_iInf, LinearMap.mem_range, Matrix.mulVecLin_apply]
  obtain ⟨Q, hq, hm, hf⟩ := center_projection W
  obtain ⟨x, hx, hxy⟩ := common
  have hn : Q ≠ 0 := by
    intro hz
    have he := hf x ((hw x).mpr hxy)
    rw [hz, Matrix.zero_mulVec] at he
    exact hx he.symm
  obtain ⟨r, hr, V, hv, _, hp, D, hd⟩ := walk_initial hn
  have he : Q * (Q * D * V) = V := by
    rw [hq] at hd
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hd, Matrix.mul_assoc, hv, Matrix.mul_one]
  have hc (i : σ) (j : Fin r) : ∃ z, Y i *ᵥ z = Vᵀ j := by
    have ht := hm ((Q * D * V) *ᵥ Pi.single j 1)
    rw [Matrix.mulVec_mulVec, he, Matrix.mulVec_single_one] at ht
    exact (hw _).mp ht i
  choose Z hZ using hc
  refine ⟨r, hr, V, fun i => Matrix.of fun a j => Z i j a, hv, ?_, ?_⟩
  · intro i
    ext a j
    exact congrFun (hZ i j) a
  · intro y hy
    have hy' := hf y ((hw y).mpr hy)
    have hi := congrArg (fun T => T *ᵥ y) hp
    simpa only [hq, ← Matrix.mulVec_mulVec, hy'] using hi

/-- The coordinates contain precisely the vectors with a preimage in each row. -/
theorem common_support_range_iff {V : Matrix (Fin d) (Fin r) ℂ}
    {F : σ → Matrix (Fin d) (Fin r) ℂ} (hf : ∀ i, Y i * F i = V)
    (hw : ∀ x, (∀ i, ∃ z, Y i *ᵥ z = x) → V *ᵥ (Vᴴ *ᵥ x) = x) (x : Fin d → ℂ) :
    (∃ w, V *ᵥ w = x) ↔ ∀ i, ∃ z, Y i *ᵥ z = x := by
  constructor
  · rintro ⟨w, rfl⟩ i
    exact ⟨F i *ᵥ w, by rw [Matrix.mulVec_mulVec, hf]⟩
  · exact fun hx => ⟨Vᴴ *ᵥ x, hw x hx⟩

end QuantumCommon
