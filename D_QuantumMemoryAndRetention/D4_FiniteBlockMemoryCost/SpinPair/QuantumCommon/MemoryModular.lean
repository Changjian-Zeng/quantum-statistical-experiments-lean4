import QuantumCommon.Policies
import CatalystCenterPetz.FixedPointCommutant

/-! A faithful fixed state implements a modular action on the fixed
observables. The dimension equality is kept explicit at this interface. -/
namespace QuantumCommon
open Matrix CatalystCenterPetz
open scoped ComplexOrder

theorem fixed_modular_of_dim {d : ℕ} (U : CatalystCenterPetz.CPTPMap d d)
    (T S : Module.End ℂ (Matrix (Fin d) (Fin d) ℂ))
    (ht : ∀ Z, T Z = U.apply Z) (hs : ∀ Z, S Z = U.dualApply Z)
    (hd : Module.finrank ℂ (LinearMap.ker (T - LinearMap.id)) =
      Module.finrank ℂ (LinearMap.ker (S - LinearMap.id)))
    {P Z : Matrix (Fin d) (Fin d) ℂ} (hp : CatalystCenterPetz.IsPD P)
    (hf : U.apply P = P) (hz : U.dualApply Z = Z) :
    U.dualApply (P * Z * P⁻¹) = P * Z * P⁻¹ := by
  have hu : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp ((zero_pd_iff P).mp hp).isUnit
  have hright (W : Matrix (Fin d) (Fin d) ℂ) (hw : U.dualApply W = W) :
      U.apply (W * P) = W * P := by
    have hc := (heisenberg_fixed_iff_commutes_with_kraus U hp hf W).mp hw
    calc
      U.apply (W * P) = W * U.apply P := by
        unfold CatalystCenterPetz.CPTPMap.apply
        rw [Matrix.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Matrix.mul_assoc (U.K i) W,← hc i]
        simp only [Matrix.mul_assoc]
      _ = W * P := by rw [hf]
  have hleft : U.apply (P * Z) = P * Z := by
    have hz' := (heisenberg_fixed_mul_and_star U hp hf hz hz).2
    have hc (i : Fin U.r) : Z * (U.K i)ᴴ = (U.K i)ᴴ * Z := by
      have h := (heisenberg_fixed_iff_commutes_with_kraus U hp hf Zᴴ).mp hz' i
      simpa only [conjTranspose_mul,conjTranspose_conjTranspose] using
        congrArg Matrix.conjTranspose h.symm
    calc
      U.apply (P * Z) = U.apply P * Z := by
        unfold CatalystCenterPetz.CPTPMap.apply
        rw [Matrix.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        simp only [Matrix.mul_assoc,hc i]
      _ = P * Z := by rw [hf]
  let F : LinearMap.ker (S - LinearMap.id) →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
    { toFun := fun W => W.val * P
      map_add' := fun W V => Matrix.add_mul W.val V.val P
      map_smul' := fun c W => Matrix.smul_mul c W.val P }
  have hi : Function.Injective F := by
    intro W V h
    change W.val * P = V.val * P at h
    have e := congrArg (fun A => A * P⁻¹) h
    apply Subtype.ext
    simpa only [Matrix.mul_assoc,Matrix.mul_nonsing_inv P hu,Matrix.mul_one] using e
  have he : LinearMap.range F = LinearMap.ker (T - LinearMap.id) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨W,rfl⟩
      have hw := W.property
      rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero,hs] at hw
      rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero,ht]
      exact hright W.val hw
    · rw [LinearMap.finrank_range_of_inj hi,hd]
  have hm : P * Z ∈ LinearMap.range F := by
    rw [he,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero,ht,hleft]
  obtain ⟨W,hw⟩ := hm
  change W.val * P = P * Z at hw
  rw [← hw,Matrix.mul_assoc,Matrix.mul_nonsing_inv P hu,Matrix.mul_one]
  have h := W.property
  rwa [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero,hs] at h

end QuantumCommon
