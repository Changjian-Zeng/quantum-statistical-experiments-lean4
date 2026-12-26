import QuantumSpectral.Reading

/-! A line to an invertible endpoint has only finitely many singular parameters. -/
noncomputable section
namespace QuantumSpectral
open Matrix Set Polynomial Topology
open scoped MatrixOrder ComplexOrder

variable {m : ℕ} {X Y : Space m} {E : Set (Space m)} {d : ℝ}

theorem unit_segment_to_unit (hy : IsUnit Y) (ce : IsClosed E)
    (h : ∀ t : ℝ, 0 < t → t < 1 → IsUnit ((1-t) • X + t • Y) →
      (1-t) • X + t • Y ∈ E) : X ∈ E := by
  let A (t : ℝ) := (1-t) • X + t • Y
  let P : Matrix (Fin m) (Fin m) ℂ[X] :=
    Matrix.of fun i j => (1-Polynomial.X) * C (X i j) + Polynomial.X * C (Y i j)
  have det (t : ℝ) : P.det.eval (t:ℂ) = (A t).det := by
    change (evalRingHom (t:ℂ)) P.det = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [P,A,Complex.real_smul]
    exact mul_comm _ _
  by_contra out
  have ca : Continuous A := by unfold A; fun_prop
  have nh : A ⁻¹' Eᶜ ∈ 𝓝 (0:ℝ) :=
    (ce.isOpen_compl.preimage ca).mem_nhds (by simpa [A] using out)
  obtain ⟨ε,he,sub⟩ := Metric.mem_nhds_iff.mp nh
  have inf : (Complex.ofReal '' Set.Ioo (0:ℝ) (min 1 ε)).Infinite :=
    (Set.Ioo_infinite (lt_min zero_lt_one he)).image Complex.ofReal_injective.injOn
  have k : P.det = 0 := by
    apply P.det.eq_zero_of_infinite_isRoot (inf.mono _)
    rintro _ ⟨t,ht,rfl⟩
    obtain ⟨lt,small⟩ := lt_min_iff.mp ht.2
    have bad : A t ∉ E := sub (by rwa [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht.1])
    change P.det.eval (t:ℂ) = 0
    rw [det]
    by_contra ne
    exact bad (h t ht.1 lt ((Matrix.isUnit_iff_isUnit_det (A t)).mpr (isUnit_iff_ne_zero.mpr ne)))
  have endval := det 1
  rw [k,eval_zero,show A 1 = Y by simp [A]] at endval
  exact ((Matrix.isUnit_iff_isUnit_det Y).mp hy).ne_zero endval.symm

theorem unit_segment_dense (hd : 0 < d) (ce : IsClosed E)
    (h : ∀ t : ℝ, 0 < t → t < 1 → IsUnit ((1-t) • X + t • (d • (1 : Space m))) →
      (1-t) • X + t • (d • (1 : Space m)) ∈ E) : X ∈ E := by
  have unit : IsUnit (d • (1 : Space m)) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    change IsUnit (((d:ℂ) • (1 : Space m)).det)
    rw [Matrix.det_smul,Matrix.det_one,mul_one]
    exact (isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hd.ne')).pow _
  exact unit_segment_to_unit unit ce h

end QuantumSpectral

#print axioms QuantumSpectral.unit_segment_to_unit
#print axioms QuantumSpectral.unit_segment_dense
