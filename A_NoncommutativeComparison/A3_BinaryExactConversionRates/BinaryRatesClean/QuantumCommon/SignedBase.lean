import QuantumCommon.SynthesisCore

/-! Elementary operations on effects realized by row-compatible operators. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder
variable {ι ο τ : Type} [Fintype ι] [Fintype ο]
  {X : τ → Matrix ι ι ℂ} {Y : τ → Matrix ο ο ℂ}
  {K D : Matrix ο ι ℂ} {E F : Matrix ι ι ℂ}

theorem FitsRows.add (hk : FitsRows X Y K) (hd : FitsRows X Y D) :
    FitsRows X Y (K + D) := by
  intro i v hv
  rw [Matrix.add_mulVec]
  exact Submodule.add_mem _ (hk i v hv) (hd i v hv)

theorem FitsRows.smul (hk : FitsRows X Y K) (z : ℂ) : FitsRows X Y (z • K) := by
  intro i v hv
  rw [Matrix.smul_mulVec]
  exact Submodule.smul_mem _ z (hk i v hv)

theorem FitsRows.realized (hk : FitsRows X Y K) : Realized X Y (Kᴴ * K) := by
  exact ⟨1, fun _ => K, fun _ => hk, by simp⟩

theorem Realized.zero (X : τ → Matrix ι ι ℂ) (Y : τ → Matrix ο ο ℂ) :
    Realized X Y 0 := by
  exact ⟨0, Fin.elim0, fun i => Fin.elim0 i, by simp⟩

theorem Realized.add (he : Realized X Y E) (hf : Realized X Y F) :
    Realized X Y (E + F) := by
  obtain ⟨p,K,hk,rfl⟩ := he
  obtain ⟨q,D,hd,rfl⟩ := hf
  refine ⟨p+q, Fin.addCases K D, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.addCases_left] using hk j
    · simpa only [Fin.addCases_right] using hd j
  · rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]

theorem Realized.scale (he : Realized X Y E) {c : ℝ} (hc : 0 ≤ c) :
    Realized X Y ((c : ℂ) • E) := by
  obtain ⟨p,K,hk,rfl⟩ := he
  refine ⟨p, fun t => (Real.sqrt c : ℂ) • K t, fun t => (hk t).smul _, ?_⟩
  have hs : (Real.sqrt c : ℂ) * (Real.sqrt c : ℂ) = (c : ℂ) := by
    norm_cast
    exact Real.mul_self_sqrt hc
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    RCLike.star_def, Complex.conj_ofReal, hs, Finset.smul_sum]

theorem Realized.psd (he : Realized X Y E) : E.PosSemidef := by
  obtain ⟨p,K,_,rfl⟩ := he
  exact Matrix.posSemidef_sum _ fun i _ => Matrix.posSemidef_conjTranspose_mul_self (K i)

theorem Realized.channel [DecidableEq ι] [DecidableEq ο] (he : Realized X Y 1) :
    ∃ Φ : CPTPMap ι ο, ∀ i, LinearMap.range (Φ.apply (X i)).mulVecLin ≤
      LinearMap.range (Y i).mulVecLin := by
  obtain ⟨p,K,hk,he⟩ := he
  refine ⟨{ krausLen := p, kraus := K, trace_preserving := he }, ?_⟩
  rintro i _ ⟨v, rfl⟩
  change (∑ k, K k * X i * (K k)ᴴ) *ᵥ v ∈ _
  rw [Matrix.sum_mulVec]
  apply Submodule.sum_mem
  intro k _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact hk k i _ ⟨_,rfl⟩

end QuantumCommon
