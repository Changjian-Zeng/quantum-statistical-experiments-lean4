import QuantumSpectral.Reading

noncomputable section
namespace QuantumSpectral
open Matrix Set
open scoped MatrixOrder ComplexOrder

variable {m : ℕ} {ρ X : Space m} {T : Set (Space m)} {r : ℝ}

theorem sq_le_of_gram {Y A : Space m} (h : Y*Yᴴ ≤ A) : sq Y ≤ A.trace.re := by
  have l := (Complex.nonneg_iff.mp (Matrix.le_iff.mp h).trace_nonneg).1
  rw [Matrix.trace_sub,Complex.sub_re] at l
  rw [sq,Matrix.trace_mul_comm]
  exact sub_nonneg.mp l

private theorem half_gram (Z : Space m) (a : ℝ) :
    (Real.exp (a/2) • Z) * (Real.exp (a/2) • Z)ᴴ = Real.exp a • (Z*Zᴴ) := by
  rw [conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    ← Real.exp_add,add_halves]

/-- The linear trace test on the amplified hull. At positive rate the
maximizer cannot come from the unit Hilbert–Schmidt ball. -/
theorem linear_peak (hx : X*Xᴴ = ρ) (hρ : ρ ∈ flatStates m)
    (ht : StateFamily T) (ct : IsCompact T) (he : 0 < strongRate {ρ} T r) :
    ∃ σ ∈ T, ∃ Y : Space m, Y*Yᴴ ≤ σ ∧
      Real.exp ((strongRate {ρ} T r - r)/2) ≤ ‖(Xᴴ*Y).trace‖ := by
  let E := strongRate {ρ} T r
  let p (Z : Space m) := (Xᴴ*Z).trace
  have hp : Poly p := by
    simp only [p,Matrix.trace,diag_apply,Matrix.mul_apply]
    apply poly_sum
    intro i
    apply poly_sum
    intro j
    exact (Poly.const _).mul (Poly.entry j i)
  have one : (Xᴴ*X).trace = 1 := by rw [trace_mul_comm,hx,hρ.2]
  have hh : Real.exp (E/2) • X ∈ hull (gramSet (augmentedTests T r)) := by
    apply (gram_hull ⟨ρ,Or.inl hρ⟩ (augmented_compact ht ct r)
      (fun A ha => augmented_pos ht r ⟨A,ha⟩)).mpr
    rw [half_gram,hx]
    exact (strong_power hρ ht ct r E).1.mp le_rfl
  have nc : (gramSet (augmentedTests T r)).Nonempty := ⟨X,ρ,Or.inl hρ,hx.le⟩
  obtain ⟨Z,hz,hmax⟩ := (compact_grams (augmented_compact ht ct r)
    (fun A ha => augmented_pos ht r ⟨A,ha⟩)).exists_isMaxOn nc hp.cont.norm.continuousOn
  have top : Real.exp (E/2) ≤ ‖(Xᴴ*Z).trace‖ := by
    have q := hh p hp _ (fun _ hA => hmax hA)
    unfold p at q
    rwa [Matrix.mul_smul,trace_smul,one,norm_smul,norm_one,mul_one,
      Real.norm_of_nonneg (Real.exp_pos _).le] at q
  obtain ⟨A,ha,hz⟩ := hz
  rcases ha with h | ⟨σ,hσ,rfl⟩
  · have hX : sq X = 1 := by rw [sq,one,Complex.one_re]
    have hZ : sq Z ≤ 1 := (sq_le_of_gram hz).trans_eq (by rw [h.2,Complex.one_re])
    have u := top.trans (sq_cauchy X Z)
    rw [hX,Real.sqrt_one,one_mul] at u
    have v := u.trans (Real.sqrt_le_sqrt hZ)
    rw [Real.sqrt_one,Real.exp_le_one_iff] at v
    exact False.elim ((half_pos he).not_ge v)
  refine ⟨σ,hσ,Real.exp (-r/2) • Z,?_,?_⟩
  · rw [half_gram]
    have h := (Matrix.le_iff.mp hz).smul (Real.exp_pos (-r)).le
    change (Real.exp (-r) • (Real.exp r • σ - Z*Zᴴ)).PosSemidef at h
    rw [smul_sub,smul_smul,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_smul] at h
    exact Matrix.le_iff.mpr h
  · rw [Matrix.mul_smul,trace_smul,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,
      sub_eq_add_neg,add_div,add_comm,Real.exp_add]
    exact mul_le_mul_of_nonneg_left top (Real.exp_pos _).le

end QuantumSpectral

#print axioms QuantumSpectral.sq_le_of_gram
#print axioms QuantumSpectral.linear_peak
