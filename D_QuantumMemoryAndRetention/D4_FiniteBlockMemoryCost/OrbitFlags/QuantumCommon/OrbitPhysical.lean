import QuantumCommon.MemoryCriterion
import QuantumCommon.Transport

/-! A faithful fixed matrix turns a simultaneous fixed-input condition
into commutation relations for the original Kraus family. -/
namespace QuantumCommon
open Matrix CatalystCenterPetz
open scoped ComplexOrder MatrixOrder

variable {d : ℕ} {P Q : Matrix (Fin d) (Fin d) ℂ}

/-- Right multiplication by a faithful fixed matrix takes the dual fixed
space bijectively onto the fixed space. In particular a fixed input divided
on the right by that matrix is a fixed observable. -/
theorem dual_fixed_right_quotient (U : CPTPMap d d) (hp : IsPD P)
    (hf : U.apply P = P) (hq : U.apply Q = Q) :
    U.dualApply (Q * P⁻¹) = Q * P⁻¹ := by
  let T := U.toLinearMap
  let S : Module.End ℂ (Matrix (Fin d) (Fin d) ℂ) :=
    { toFun := U.dualApply
      map_add' := U.dualApply_add
      map_smul' := U.dualApply_smul }
  have hu : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp ((zero_pd_iff P).mp hp).isUnit
  let F : LinearMap.ker (S - LinearMap.id) →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
    { toFun := fun W => W.val * P
      map_add' := fun W V => Matrix.add_mul W.val V.val P
      map_smul' := fun c W => Matrix.smul_mul c W.val P }
  have hi : Function.Injective F := by
    intro W V h
    change W.val * P = V.val * P at h
    apply Subtype.ext
    simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv P hu, Matrix.mul_one] using
      congrArg (fun A => A * P⁻¹) h
  have hfix (W : LinearMap.ker (S - LinearMap.id)) : U.dualApply W.val = W.val := by
    have hw := W.property
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hw
    exact hw
  have he : LinearMap.range F = LinearMap.ker (T - LinearMap.id) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨W,rfl⟩
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
      change U.apply (W.val * P) = W.val * P
      have hc := (heisenberg_fixed_iff_commutes_with_kraus U hp hf W.val).mp (hfix W)
      calc
        _ = W.val * U.apply P := by
          unfold CPTPMap.apply
          rw [Matrix.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [← Matrix.mul_assoc (U.K j) W.val, ← hc j]
          simp only [Matrix.mul_assoc]
        _ = _ := by rw [hf]
    · rw [LinearMap.finrank_range_of_inj hi, trace_fixed_dim T S U.trace_apply_mul]
  have hm : Q ∈ LinearMap.range F := by
    rw [he, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    exact hq
  obtain ⟨W, hw⟩ := hm
  change W.val * P = Q at hw
  rw [← hw, Matrix.mul_assoc, Matrix.mul_nonsing_inv P hu, Matrix.mul_one]
  exact hfix W

/-- Every adjoint branch commutes with every nonnegative integer translate
of the right quotient under conjugation by the faithful matrix. -/
theorem orbit_commute_adjoint (U : CPTPMap d d) (hp : IsPD P)
    (hf : U.apply P = P) (hq : U.apply Q = Q) (j : Fin U.r) (t : ℕ) :
    (P^t * (Q * P⁻¹) * (P⁻¹)^t) * (U.K j)ᴴ =
      (U.K j)ᴴ * (P^t * (Q * P⁻¹) * (P⁻¹)^t) := by
  let Z (n : ℕ) := P^n * (Q * P⁻¹) * (P⁻¹)^n
  have hz : U.dualApply (Z t) = Z t := by
    induction t with
    | zero =>
      simpa only [Z, pow_zero, Matrix.one_mul, Matrix.mul_one] using
        dual_fixed_right_quotient U hp hf hq
    | succ n ih =>
      have h : Z (n+1) = P * Z n * P⁻¹ := by
        simp only [Z, pow_succ' P, pow_succ P⁻¹, Matrix.mul_assoc]
      rw [h]
      exact dual_modular U hp hf ih
  have hz' := (heisenberg_fixed_mul_and_star U hp hf hz hz).2
  have h := (heisenberg_fixed_iff_commutes_with_kraus U hp hf (Z t)ᴴ).mp hz' j
  simpa only [Z, conjTranspose_mul, conjTranspose_conjTranspose] using
    congrArg Matrix.conjTranspose h.symm

/-- The same family works for all rows and all translates, in any finite
coordinate system. It consists of the adjoints of the given Kraus matrices. -/
theorem rankExact_orbit {ι σ : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (X : σ → Matrix ι ι ℂ) (p : σ) (hp : (X p).PosDef) (h : RankExact k X X) :
    ∃ r : ℕ, ∃ L : Fin r → Matrix ι ι ℂ, (∑ j, L j * (L j)ᴴ) = 1 ∧
      (∀ j, (L j).rank ≤ k) ∧ ∀ j i (t : ℕ),
        ((X p)^t * (X i * (X p)⁻¹) * ((X p)⁻¹)^t) * L j =
          L j * ((X p)^t * (X i * (X p)⁻¹) * ((X p)⁻¹)^t) := by
  obtain ⟨Φ, hr, hx⟩ := h
  refine ⟨Φ.krausLen, fun j => (Φ.kraus j)ᴴ, ?_, ?_, ?_⟩
  · simpa only [conjTranspose_conjTranspose] using Φ.trace_preserving
  · intro j
    simpa only [Matrix.rank_conjTranspose] using hr j
  · intro j i t
    let e := Fintype.equivFin ι
    let f := Matrix.reindexRingEquiv ℂ e
    let Ψ := relabel e.symm e.symm Φ
    let U : CPTPMap (Fintype.card ι) (Fintype.card ι) :=
      ⟨Ψ.krausLen, Ψ.kraus, Ψ.trace_preserving⟩
    have hf (a : σ) : U.apply (f (X a)) = f (X a) := by
      change Ψ.apply ((X a).submatrix e.symm e.symm) = (X a).submatrix e.symm e.symm
      rw [relabel_apply, hx a]
    have hp' : IsPD (f (X p)) := (zero_pd_iff _).mpr (hp.submatrix e.symm.injective)
    have hi : f ((X p)⁻¹) = (f (X p))⁻¹ := (Matrix.inv_reindex e e (X p)).symm
    have hj : f ((Φ.kraus j)ᴴ) = (U.K j)ᴴ := rfl
    apply f.injective
    simp only [map_mul, map_pow, hi, hj]
    exact orbit_commute_adjoint U hp' (hf p) (hf i) j t

end QuantumCommon
