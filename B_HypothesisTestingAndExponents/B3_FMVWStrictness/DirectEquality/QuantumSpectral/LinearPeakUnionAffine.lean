import QuantumSpectral.LinearPeakUnion
import QuantumSpectral.MetricGapSectionHull
import QuantumSpectral.MetricGapFloor

/-! A common scalar center works for all points and all interpolation parameters. -/
noncomputable section
namespace QuantumSpectral
open Matrix Set
open scoped MatrixOrder ComplexOrder
variable {m : ℕ} {T : Set (Space m)} {r : ℝ}

theorem gram_interpolate {X Y A B : Space m} {t : ℝ}
    (hx : X*Xᴴ ≤ A) (hy : Y*Yᴴ ≤ B) (lo : 0 ≤ t) (hi : t ≤ 1) :
    ((1-t) • X + t • Y) * ((1-t) • X + t • Y)ᴴ ≤ (1-t) • A + t • B := by
  have k := (((Matrix.le_iff.mp hx).smul (sub_nonneg.mpr hi)).add
    ((Matrix.le_iff.mp hy).smul lo)).add
    ((posSemidef_self_mul_conjTranspose (X-Y)).smul (mul_nonneg (sub_nonneg.mpr hi) lo))
  apply Matrix.le_iff.mpr
  convert k using 1
  simp only [conjTranspose_add,conjTranspose_smul,conjTranspose_sub,star_trivial,
    Matrix.mul_add,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.sub_mul,Matrix.mul_sub]
  module

private theorem flat_interpolate {A B : Space m} {t : ℝ}
    (ha : A ∈ flatStates m) (hb : B ∈ flatStates m) (lo : 0 ≤ t) (hi : t ≤ 1) :
    (1-t) • A + t • B ∈ flatStates m := by
  refine ⟨(ha.1.smul (sub_nonneg.mpr hi)).add (hb.1.smul lo),?_⟩
  rw [trace_add,trace_smul,trace_smul,ha.2,hb.2,← add_smul,sub_add_cancel,one_smul]

theorem commonHull_interpolate {D : Space m}
    (hd : ∃ B ∈ flatStates m, D*Dᴴ ≤ B) (all : ∀ G ∈ T, D*Dᴴ ≤ Real.exp r • G)
    {X : Space m} (hx : X ∈ commonHull T r) {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) :
    (1-t) • X + t • D ∈ commonHull T r := by
  obtain ⟨B,hb,b⟩ := hd
  let F (Z : Space m) := (1-t) • Z + t • D
  have pf : MatrixPoly F := (MatrixPoly.id.smul _).add (MatrixPoly.const _)
  apply pf.hull_map _ hx
  rintro Z ⟨A,ha,z⟩
  rcases ha with k | ⟨G,hg,rfl⟩
  · exact ⟨_,Or.inl (flat_interpolate k hb lo hi),gram_interpolate z b lo hi⟩
  · refine ⟨_,Or.inr ⟨G,hg,rfl⟩,?_⟩
    have u := gram_interpolate z (all G hg) lo hi
    rwa [← add_smul,sub_add_cancel,one_smul] at u

theorem commonHull_affine_compact (ht : StateFamily T) (ct : IsCompact T)
    (full : ∀ G ∈ T, IsUnit G) (r : ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ X ∈ commonHull T r, ∀ t : ℝ, 0 < t → t < 1 →
      (1-t) • X + t • (d • (1:Space m)) ∈ commonHull T r := by
  obtain ⟨d,pos,b,all⟩ := compact_gram_floor ht ct full r
  exact ⟨d,pos,fun _ hx _ lo hi => commonHull_interpolate b all hx lo.le hi.le⟩

theorem commonHull_affine (ht : StateFamily T) (ft : T.Finite)
    (full : ∀ G ∈ T, IsUnit G) (r : ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ X ∈ commonHull T r, ∀ t : ℝ, 0 < t → t < 1 →
      (1-t) • X + t • (d • (1:Space m)) ∈ commonHull T r :=
  commonHull_affine_compact ht ft.isCompact full r

end QuantumSpectral

#print axioms QuantumSpectral.gram_interpolate
#print axioms QuantumSpectral.commonHull_interpolate
#print axioms QuantumSpectral.commonHull_affine_compact
#print axioms QuantumSpectral.commonHull_affine
