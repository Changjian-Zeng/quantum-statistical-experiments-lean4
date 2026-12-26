import QuantumCommon.MemoryBound
import QuantumCommon.MemoryNormalize
import QuantumCommon.MemoryDual
import QuantumCommon.MemoryModular
import QuantumCommon.MemoryAlgebra

namespace QuantumCommon
open CatalystCenterPetz Matrix
open scoped ComplexOrder MatrixOrder
variable {d k n : ℕ} {σ : Type} {P : Matrix (Fin d) (Fin d) ℂ}

/-- Conjugating by the original faithful state preserves the entire fixed
space of the dual map. -/
theorem dual_modular (U : CPTPMap d d) (hp : IsPD P) (hf : U.apply P = P)
    {Z : Matrix (Fin d) (Fin d) ℂ} (hz : U.dualApply Z = Z) :
    U.dualApply (P * Z * P⁻¹) = P * Z * P⁻¹ := by
  let S : Module.End ℂ (Matrix (Fin d) (Fin d) ℂ) :=
    { toFun := U.dualApply
      map_add' := U.dualApply_add
      map_smul' := U.dualApply_smul }
  exact fixed_modular_of_dim U U.toLinearMap S (fun _ => rfl) (fun _ => rfl)
    (trace_fixed_dim U.toLinearMap S U.trace_apply_mul) hp hf hz

/-- The generators depend only on the input matrices. -/
noncomputable def modularFamily (P : Matrix (Fin d) (Fin d) ℂ)
    (X : σ → Matrix (Fin d) (Fin d) ℂ) (a : σ × ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  P ^ a.2 * ((CFC.sqrt P)⁻¹ * X a.1 * ((CFC.sqrt P)⁻¹)ᴴ) * (P⁻¹) ^ a.2

theorem modular_generators_fixed (V : CPTPMap d d)
    (hp : IsPD P) (hf : V.apply P = P) (X : σ → Matrix (Fin d) (Fin d) ℂ)
    (hx : ∀ i, V.dualApply ((CFC.sqrt P)⁻¹ * X i * ((CFC.sqrt P)⁻¹)ᴴ) =
        (CFC.sqrt P)⁻¹ * X i * ((CFC.sqrt P)⁻¹)ᴴ)
    (a : σ × ℕ) : V.dualApply (modularFamily P X a) = modularFamily P X a := by
  rcases a with ⟨i,m⟩
  induction m with
  | zero => simpa only [modularFamily,pow_zero,Matrix.one_mul,Matrix.mul_one] using hx i
  | succ m ih =>
    have h : modularFamily P X (i,m+1) =
        P * modularFamily P X (i,m) * P⁻¹ := by
      simp only [modularFamily,pow_succ' P,pow_succ P⁻¹,Matrix.mul_assoc]
    rw [h]
    exact dual_modular V hp hf ih

/-- A nilpotent element of index greater than n forces a branch of rank
at least n+1 in every realization fixing all rows. No channel occurs in
the algebra membership condition. -/
theorem modular_rank_lower (X : σ → Matrix (Fin d) (Fin d) ℂ)
    (hp : IsPD P) (U : CPTPMap d d)
    (hf : U.apply P = P) (hx : ∀ i, U.apply (X i) = X i)
    {E : Matrix (Fin d) (Fin d) ℂ} (he : E ∈ starGenSet (modularFamily P X))
    (hnil : IsNilpotent E) (hne : E^n ≠ 0) :
    ∃ t, n+1 ≤ (U.K t).rank := by
  obtain ⟨V,hv,hu,hr⟩ := normalize_memory U hp hf
  have hfix := dual_fixed_algebra V hp hv _ (modular_generators_fixed V hp hv X
    (fun i => hu (X i) (hx i))) he
  let L := fun t => (V.K t)ᴴ
  have hunit : ∑ t, L t * (L t)ᴴ = 1 := by simpa [L] using V.trace_preserving
  obtain ⟨t,ht⟩ := unital_hit L hunit hne
  have he' : V.dualApply Eᴴ = Eᴴ := (heisenberg_fixed_mul_and_star V hp hv hfix hfix).2
  have ht' := (heisenberg_fixed_iff_commutes_with_kraus V hp hv Eᴴ).mp he' t
  have hc : E * L t = L t * E := by
    simpa only [L,conjTranspose_mul,conjTranspose_conjTranspose] using
      congrArg Matrix.conjTranspose ht'.symm
  obtain ⟨s,hs⟩ := hr t
  exact ⟨s,((nilpotent_rank_chain hnil hc ht).trans_eq
    (Matrix.rank_conjTranspose (V.K t))).trans hs⟩

theorem modular_memory_lower [NeZero d] (X : σ → Matrix (Fin d) (Fin d) ℂ)
    (p : σ) (hp : IsPD (X p))
    {E : Matrix (Fin d) (Fin d) ℂ} (he : E ∈ starGenSet (modularFamily (X p) X))
    (hnil : IsNilpotent E) (hne : E^n ≠ 0) (hv : ViaMemory k X X) : n+1 ≤ k := by
  obtain ⟨Φ,hr,hΦ⟩ := (memory_rank_iff _ _ _).mp hv
  let U : CPTPMap d d := ⟨Φ.krausLen,Φ.kraus,Φ.trace_preserving⟩
  obtain ⟨t,ht⟩ := modular_rank_lower X hp U (hΦ p) hΦ he hnil hne
  exact ht.trans (hr t)

theorem modular_shift_lower [NeZero d] (X : σ → Matrix (Fin d) (Fin d) ℂ)
    (p : σ) (hp : IsPD (X p)) {H E : Matrix (Fin d) (Fin d) ℂ} {c : ℂ}
    (he : E ∈ starGenSet (modularFamily (X p) X)) (hd : c ≠ 0)
    (hc : H * E - E * H = c • E) (hne : E^n ≠ 0)
    (hv : ViaMemory k X X) : n+1 ≤ k :=
  modular_memory_lower X p hp he (shift_nilpotent hd hc) hne hv

end QuantumCommon
