import QuantumSpectral.LinearPeak

/-! The unsquared fidelity as the exact maximum of the linear test, including singular inputs. -/
noncomputable section
namespace QuantumSpectral
open Matrix Set
open scoped MatrixOrder ComplexOrder

variable {m : ℕ} {ρ σ X Y : Space m} {T : Set (Space m)} {r : ℝ}

def rootFidelity (ρ σ : Space m) : ℝ :=
  (CFC.sqrt (CFC.sqrt ρ * σ * CFC.sqrt ρ)).trace.re

private theorem root_star (A : Space m) : (CFC.sqrt A)ᴴ = CFC.sqrt A :=
  (CFC.sqrt_nonneg A).posSemidef.isHermitian

private theorem root_gram {A : Space m} (h : A.PosSemidef) :
    CFC.sqrt A * (CFC.sqrt A)ᴴ = A := by
  rw [root_star,CFC.sqrt_mul_sqrt_self _ h.nonneg]

private theorem gram_left {A B : Space m} (h : A ≤ B) (R : Space m) :
    R * A * Rᴴ ≤ R * B * Rᴴ := by
  have t := (Matrix.le_iff.mp h).mul_mul_conjTranspose_same R
  rw [Matrix.mul_sub,Matrix.sub_mul] at t
  exact Matrix.le_iff.mpr t

open scoped Matrix.Norms.L2Operator in
private theorem product_contraction {C D : Space m} (hc : C*Cᴴ ≤ 1) (hd : D*Dᴴ ≤ 1) :
    C*Dᴴ * (C*Dᴴ)ᴴ ≤ 1 := by
  apply (gram_contraction _).mpr
  apply (norm_mul_le C Dᴴ).trans
  rw [← Matrix.star_eq_conjTranspose,norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _) ((gram_contraction C).mp hc)).trans
    ((gram_contraction D).mp hd)

private theorem trace_contraction {A C : Space m} (ha : A.PosSemidef) (hc : C*Cᴴ ≤ 1) :
    ‖(A*C).trace‖ ≤ A.trace.re := by
  let R := CFC.sqrt A
  have l := sq_le_of_gram ((gram_factor (R*C) R).mpr ⟨C,hc,rfl⟩)
  have h1 : R*Rᴴ = A := root_gram ha
  have h2 : Rᴴ*R = A := by rw [root_star,CFC.sqrt_mul_sqrt_self _ ha.nonneg]
  rw [h1] at l
  have b := sq_cauchy R (R*C)
  rw [← Matrix.mul_assoc,h2,show sq R = A.trace.re by rw [sq,h2]] at b
  exact (b.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt l) (Real.sqrt_nonneg _))).trans_eq
    (Real.mul_self_sqrt (Complex.nonneg_iff.mp ha.trace_nonneg).1)

theorem trace_le_rootFidelity (hx : X*Xᴴ = ρ) (hy : Y*Yᴴ ≤ σ) :
    ‖(Xᴴ*Y).trace‖ ≤ rootFidelity ρ σ := by
  have hr : ρ.PosSemidef := hx ▸ posSemidef_self_mul_conjTranspose X
  let R := CFC.sqrt ρ
  let B := R*σ*R
  have h : Rᴴ = R := root_star ρ
  have l : (R*Y)*(R*Y)ᴴ ≤ B := by
    have k := gram_left hy R
    rw [h] at k
    rw [conjTranspose_mul,h,← Matrix.mul_assoc,Matrix.mul_assoc R Y Yᴴ]
    exact k
  have hb : B.PosSemidef := (le_trans (posSemidef_self_mul_conjTranspose (R*Y)).nonneg l).posSemidef
  obtain ⟨C,hc,ec⟩ := (gram_factor (R*Y) (CFC.sqrt B)).mp (l.trans_eq (root_gram hb).symm)
  obtain ⟨D,hd,ed⟩ := (gram_factor X R).mp (hx.le.trans_eq (root_gram hr).symm)
  rw [ed,conjTranspose_mul,h,Matrix.mul_assoc,ec,trace_mul_comm,Matrix.mul_assoc]
  exact trace_contraction (CFC.sqrt_nonneg B).posSemidef (product_contraction hc hd)

theorem rootFidelity_max (hx : X*Xᴴ = ρ) (hσ : σ.PosSemidef) :
    IsGreatest {a : ℝ | ∃ Y : Space m, Y*Yᴴ ≤ σ ∧ ‖(Xᴴ*Y).trace‖ = a} (rootFidelity ρ σ) := by
  have hr : ρ.PosSemidef := hx ▸ posSemidef_self_mul_conjTranspose X
  let R := CFC.sqrt ρ
  let S := CFC.sqrt σ
  let B := R*σ*R
  have h : Rᴴ = R := root_star ρ
  have hs : S*Sᴴ = σ := root_gram hσ
  have l : (R*S)*(R*S)ᴴ = B := by
    rw [conjTranspose_mul,h,← Matrix.mul_assoc,Matrix.mul_assoc R S Sᴴ,hs]
  have hb : B.PosSemidef := l ▸ posSemidef_self_mul_conjTranspose (R*S)
  obtain ⟨C,hc,ec⟩ := (gram_factor (CFC.sqrt B) (R*S)).mp ((root_gram hb).le.trans_eq l.symm)
  obtain ⟨D,hd,ed⟩ := (gram_factor R X).mp ((root_gram hr).le.trans_eq hx.symm)
  let W := S * (C*Dᴴ)
  have hw : W*Wᴴ ≤ σ :=
    ((gram_factor W S).mpr ⟨_,product_contraction hc hd,rfl⟩).trans_eq hs
  have ew : (Xᴴ*W).trace = (CFC.sqrt B).trace := by
    have q : Dᴴ*Xᴴ = R := by rw [← conjTranspose_mul,← ed,h]
    rw [ec]
    unfold W
    rw [← Matrix.mul_assoc S C,← Matrix.mul_assoc,trace_mul_comm,
      ← Matrix.mul_assoc,q,← Matrix.mul_assoc]
  constructor
  · refine ⟨W,hw,le_antisymm (trace_le_rootFidelity hx hw) ?_⟩
    rw [ew]
    exact Complex.re_le_norm _
  · rintro _ ⟨Z,hz,rfl⟩
    exact trace_le_rootFidelity hx hz

/-- Maximize one linear form on a compact family of matrix balls.
The same label works against every competitor in the original family. -/
theorem rootFidelity_attained (hρ : ρ.PosSemidef) (ne : T.Nonempty)
    (pt : ∀ σ ∈ T, σ.PosSemidef) (ct : IsCompact T) :
    ∃ σ ∈ T, ∀ τ ∈ T, rootFidelity ρ τ ≤ rootFidelity ρ σ := by
  obtain ⟨X,hx⟩ := gram_root hρ
  have n : (gramSet T).Nonempty := by
    obtain ⟨τ,hτ⟩ := ne
    exact ⟨0,τ,hτ,by simpa using (pt τ hτ).nonneg⟩
  let p (Z : Space m) := (Xᴴ*Z).trace
  have hp : Poly p := by
    simp only [p,Matrix.trace,diag_apply,Matrix.mul_apply]
    apply poly_sum
    intro i
    apply poly_sum
    intro j
    exact (Poly.const _).mul (Poly.entry j i)
  obtain ⟨Y,⟨σ,hσ,hy⟩,hmax⟩ := (compact_grams ct pt).exists_isMaxOn n hp.cont.norm.continuousOn
  refine ⟨σ,hσ,?_⟩
  intro τ hτ
  obtain ⟨Z,hz,ez⟩ := (rootFidelity_max hx (pt τ hτ)).1
  exact ez.symm.le.trans ((hmax (show Z ∈ gramSet T from ⟨τ,hτ,hz⟩)).trans
    (trace_le_rootFidelity hx hy))

theorem fidelity_peak (hρ : ρ ∈ flatStates m) (ht : StateFamily T)
    (ct : IsCompact T) (he : 0 < strongRate {ρ} T r) :
    ∃ σ ∈ T, Real.exp ((strongRate {ρ} T r-r)/2) ≤ rootFidelity ρ σ := by
  obtain ⟨X,hx⟩ := gram_root hρ.1
  obtain ⟨σ,hσ,Y,hy,le⟩ := linear_peak hx hρ ht ct he
  exact ⟨σ,hσ,le.trans (trace_le_rootFidelity hx hy)⟩

end QuantumSpectral

#print axioms QuantumSpectral.rootFidelity
#print axioms QuantumSpectral.trace_le_rootFidelity
#print axioms QuantumSpectral.rootFidelity_max
#print axioms QuantumSpectral.rootFidelity_attained
#print axioms QuantumSpectral.fidelity_peak
