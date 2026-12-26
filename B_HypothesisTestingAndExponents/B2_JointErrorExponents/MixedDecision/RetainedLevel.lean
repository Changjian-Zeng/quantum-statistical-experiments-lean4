import CommonLevel

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real Filter Topology
open scoped ComplexOrder MatrixOrder
open ZeroInterDuality (matPosRpow isPSD_matPosRpow)

variable {d : ℕ} {P Q : Mat (Fin d)} {v : Fin d → ℂ} {a b s : ℝ}

variable {I : Type} [Fintype I] [LinearOrder I] {X : I → Mat (Fin d)}
    (hx : ∀ i, IsQuantumState (X i)) {w : I → ℝ} {t : ℝ}

theorem fixed_retained_level (i : I) (hv : v ≠ 0) (e : X i *ᵥ v = (a : ℂ) • v)
    (h : retainedProjector hx w t i *ᵥ v = v) : t ≤ w i * a := by
  let U := rowBasis hx i
  let D := diagonal fun k => if t ≤ rowLevels hx w i k then (1:ℂ) else 0
  have l : Uᴴ * U = 1 := basis_normal hx i
  have r : U * Uᴴ = 1 := mul_eq_one_comm.mp l
  have g : Uᴴ *ᵥ v ≠ 0 := by
    intro z
    apply hv
    simpa only [mulVec_mulVec,r,one_mulVec,mulVec_zero] using congrArg (fun x => U *ᵥ x) z
  obtain ⟨k,hk⟩ := Function.ne_iff.mp g
  have u := eigen_support (hx i).1.isHermitian e k hk
  rw [retained_form] at h
  change (U * D * Uᴴ) *ᵥ v = v at h
  have a := congrArg (fun x => Uᴴ *ᵥ x) h
  simp only [mulVec_mulVec,← Matrix.mul_assoc,l,Matrix.one_mul] at a
  rw [← mulVec_mulVec] at a
  have b := congrFun a k
  unfold D at b
  rw [mulVec_diagonal,rowLevels,u] at b
  by_contra! ht
  rw [ite_eq_right (not_le.mpr ht),zero_mul] at b
  exact hk b.symm

theorem retained_first_lower {i j : I} (hw : prior w) (ht : 0 < t)
    (hv : v ≠ 0) (fi : retainedProjector hx w t i *ᵥ v = v)
    (fj : retainedProjector hx w t j *ᵥ v = v) (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    t ≤ firstPower (X i) (X j) s := by
  let R := retainedProjector hx w t
  have p : (R i).PosSemidef := retained_positive hx w t i
  have q : (R j).PosSemidef := retained_positive hx w t j
  have id : R i * R i = R i := by
    unfold R
    rw [retained_form]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,
      Matrix.mul_assoc _ (rowBasis hx i)ᴴ (rowBasis hx i),basis_normal,Matrix.mul_one,
      Matrix.mul_assoc (rowBasis hx i),diagonal_mul_diagonal]
    congr 3
    funext k
    split <;> simp
  have u : 1 ≤ (R i * R j).trace.re := by
    have z := q.mul_mul_conjTranspose_same (R i)
    rw [p.isHermitian.eq] at z
    have e : (R i * R j * R i) *ᵥ v = ((1:ℝ):ℂ) • v := by
      change R i *ᵥ v = v at fi
      change R j *ᵥ v = v at fj
      rw [← mulVec_mulVec,← mulVec_mulVec,fi,fj,fi,Complex.ofReal_one,one_smul]
    have b := positive_eigen_le_trace z hv e
    rwa [trace_mul_cycle,id] at b
  have le := trace_sandwich_bound p q (raised_positive (hx j).1.isHermitian (1-s))
    (Real.rpow_nonneg ht.le s)
    (retained_dominated hx w ht zero_lt_one (one_mul t).le hs.1 i (prior_at_most_one hw i))
    (retained_dominated hx w ht zero_lt_one (one_mul t).le (sub_pos.mpr hs.2) j
      (prior_at_most_one hw j))
  rw [← Real.rpow_add ht,show s+(1-s)=1 by ring,Real.rpow_one] at le
  exact (le_mul_of_one_le_right ht.le u).trans le

end MultipleDecisions
