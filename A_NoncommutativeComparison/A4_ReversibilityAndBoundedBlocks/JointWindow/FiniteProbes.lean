import MeasuredBound
noncomputable section
namespace LieMemory
open Matrix Module BlockDiagMemory
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius

variable {d : ℕ} {J : Type} [Fintype J]

def probePair (X : Space d) (s : Bool) : Space d :=
  let A := if s then 1 + X else 1 - X
  A * Aᴴ

theorem probe_positive (X : Space d) (s : Bool) : 0 ≤ probePair X s :=
  Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_self_mul_conjTranspose _)

theorem probe_difference {X : Space d} (h : X.IsHermitian) :
    probePair X true - probePair X false = X + X + X + X := by
  simp only [probePair,ite_true,Bool.false_eq_true,ite_false,conjTranspose_add,
    conjTranspose_sub,conjTranspose_one,h.eq]
  noncomm_ring

omit [Fintype J] in
theorem probe_separates (b : Basis J ℝ (hermitianPart d))
    {X : Space d} (hx : X.IsHermitian)
    (h : ∀ i s, evaluation X (probePair (b i).val s) = 0) : X = 0 := by
  have vanish (i : J) : traceDual (hermitianPart d) X (b i) = 0 := by
    have a : ((X * (probePair (b i).val true - probePair (b i).val false)).trace.re) = 0 := by
      rw [Matrix.mul_sub,trace_sub,Complex.sub_re]
      exact sub_eq_zero.mpr ((h i true).trans (h i false).symm)
    have herm : (b i).val.IsHermitian := (b i).property
    rw [probe_difference herm] at a
    simp only [Matrix.mul_add,trace_add,Complex.add_re] at a
    change (X * (b i).val).trace.re = 0
    linarith
  have v : traceDual (hermitianPart d) X = 0 := b.ext (fun i => vanish i)
  exact self_pair_zero hx (LinearMap.congr_fun v (⟨X,hx⟩ : hermitianPart d))

theorem finite_normalization {N : J → Space d} (hn : ∀ j, 0 ≤ N j) :
    ∃ c : ℝ, 0 < c ∧ ∃ M : Option J → Space d,
      (∀ j, 0 ≤ M j) ∧ (∑ j, M j = 1) ∧ ∀ j, M (some j) = c • N j := by
  classical
  let S := ∑ j, N j
  have h : 0 ≤ S := Finset.sum_nonneg fun j _ => hn j
  have ps := Matrix.nonneg_iff_posSemidef.mp h
  have a := posSemidef_trace_re_nonneg ps
  let c := (S.trace.re + 1)⁻¹
  have hc : 0 < c := by unfold c; positivity
  have b : S ≤ S.trace.re • (1 : Space d) := by
    simpa only [Complex.coe_smul] using
      (loewnerLE_iff_le _ _).mp (psd_le_trace_re_smul_one ps)
  have le : c • S ≤ 1 := by
    have h1 : (0:Space d) ≤ 1 := Matrix.nonneg_iff_posSemidef.mpr Matrix.PosSemidef.one
    have h2 : S ≤ (S.trace.re + 1) • (1:Space d) := b.trans
      (smul_le_smul_of_nonneg_right (by linarith) h1)
    exact (smul_le_smul_of_nonneg_left h2 hc.le).trans_eq (inv_smul_smul₀ (by positivity) _)
  let M : Option J → Space d := fun j => j.elim (1 - c • S) (fun i => c • N i)
  refine ⟨c,hc,M,?_,?_,fun _ => rfl⟩
  · rintro (_|j)
    · exact sub_nonneg.mpr le
    exact smul_nonneg hc.le (hn j)
  rw [Fintype.sum_option]
  change 1 - c • S + ∑ j, c • N j = 1
  rw [← Finset.smul_sum]
  exact sub_add_cancel _ _

theorem finite_readout (d : ℕ) :
    ∃ k : ℕ, ∃ N : Fin k → Space d,
      (∀ i, 0 ≤ N i) ∧ (∑ i, N i = 1) ∧ informative N := by
  classical
  let b := Module.finBasis ℝ (hermitianPart d)
  let J := Fin (finrank ℝ (hermitianPart d)) × Bool
  let P : J → Space d := fun i => probePair (b i.1).val i.2
  obtain ⟨c,hc,M,hm,h1,eq⟩ := finite_normalization (N := P)
    (fun i => probe_positive _ _)
  let E := Fintype.equivFin (Option J)
  let N := M ∘ E.symm
  refine ⟨_,N,fun _ => hm _,(Equiv.sum_comp E.symm M).trans h1,?_⟩
  unfold informative
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply Subtype.ext
  apply probe_separates b (X := x.val) x.property
  intro i s
  have z := congrFun hx (E (some (i,s)))
  change (x.val * M (E.symm (E (some (i,s))))).trace.re = 0 at z
  rw [E.symm_apply_apply,eq,Matrix.mul_smul,trace_smul,Complex.smul_re,smul_eq_mul] at z
  exact (mul_eq_zero.mp z).resolve_left hc.ne'

theorem finite_decoder (d : ℕ) :
    ∃ k : ℕ, ∃ N : Fin k → Space d, (∀ i, 0 ≤ N i) ∧ (∑ i, N i = 1) ∧
      ∃ F : (Fin k → ℝ) →L[ℝ] Space d, ∀ ρ : Space d, ρ.IsHermitian → F (readout N ρ) = ρ := by
  obtain ⟨k,N,h,t,full⟩ := finite_readout d
  exact ⟨k,N,h,t,decoder_exists full⟩

end LieMemory
