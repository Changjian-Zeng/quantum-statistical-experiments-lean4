import CatalystCenterPetz.CatalystCenterReduction
import MultiHypCatalysis.SynergyPhaseHierarchy
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! Every central block admits a nonzero word visiting all its active rows.
A failed extension would give a commuting projection separating two nonzero
operators within the same minimal central block. -/

namespace QuantumSynergy
open Matrix CatalystCenterPetz
open MultiHypCatalysis (matWordProd matWordProd_cons matWordProd_nil matWordProd_append
  matWordProd_singleton)

variable {h d : ℕ}

private theorem projection_for (W : Submodule ℂ (Fin d → ℂ)) :
    ∃ Q : Matrix (Fin d) (Fin d) ℂ, Qᴴ = Q ∧
      (∀ v, Q *ᵥ v ∈ W) ∧ ∀ v ∈ W, Q *ᵥ v = v := by
  let iso := WithLp.linearEquiv 2 ℂ (Fin d → ℂ)
  let V := W.comap iso.toLinearMap
  obtain ⟨Q,e⟩ := Matrix.toEuclideanLin.surjective V.starProjection.toLinearMap
  have applyQ (v : Fin d → ℂ) :
      Q *ᵥ v = WithLp.ofLp (V.starProjection (WithLp.toLp 2 v)) :=
    congrArg WithLp.ofLp (LinearMap.congr_fun e (WithLp.toLp 2 v))
  refine ⟨Q,?_,?_,?_⟩
  · apply Matrix.toEuclideanLin.injective
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint,e]
    exact V.starProjection_isSymmetric.adjoint_eq
  · intro v
    rw [applyQ]
    exact (V.orthogonalProjectionOnto (WithLp.toLp 2 v)).property
  · intro v hv
    have mem : WithLp.toLp 2 v ∈ V := hv
    rw [applyQ,V.starProjection_eq_self_iff.mpr mem]

private theorem word_algebra (K : Experiment h d) (w : List (Fin h)) :
    matWordProd K w ∈ starGenSet K := by
  induction w with
  | nil => exact StarGen.one
  | cons i w ih =>
    rw [matWordProd_cons]
    exact StarGen.mul (StarGen.gen i) ih

/-- Failure to append a given row after any intervening word produces
a reducing subspace containing that row and annihilated by the prefix. -/
private theorem separate_prefix (K : Experiment h d) (hk : IsValidExperiment K)
    (A : Matrix (Fin d) (Fin d) ℂ) (j : Fin h)
    (dead : ∀ w, A * matWordProd K w * K j = 0) :
    ∃ Q ∈ starCommutant (starGenSet K), Q * K j = K j ∧ A * Q = 0 := by
  let W : Submodule ℂ (Fin d → ℂ) :=
    { carrier := {v | ∀ w, (A * matWordProd K w) *ᵥ v = 0}
      zero_mem' := by intro w; rw [Matrix.mulVec_zero]
      add_mem' := by
        intro u v hu hv w
        rw [Matrix.mulVec_add,hu w,hv w,add_zero]
      smul_mem' := by
        intro c v hv w
        rw [Matrix.mulVec_smul,hv w,smul_zero] }
  obtain ⟨Q,hQ,inside,fixed⟩ := projection_for W
  have stable (i : Fin h) : Q * (K i * Q) = K i * Q := by
    apply Matrix.ext_of_mulVec_single
    intro k
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec _ (K i) Q]
    apply fixed
    intro w
    have e := inside (Pi.single k 1) (w ++ [i])
    rw [matWordProd_append,matWordProd_singleton,← Matrix.mul_assoc] at e
    rw [Matrix.mulVec_mulVec _ (A * matWordProd K w) (K i)]
    exact e
  refine ⟨Q,?_,?_,?_⟩
  · apply mem_starCommutant_starGen_of_hermitian K (fun i => (hk i).1.1)
    intro i
    have e := congrArg Matrix.conjTranspose (stable i)
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hQ,(hk i).1.1.eq,
      Matrix.mul_assoc,stable i] at e
    exact e.symm
  · apply Matrix.ext_of_mulVec_single
    intro k
    rw [← Matrix.mulVec_mulVec]
    apply fixed
    intro w
    rw [Matrix.mulVec_mulVec,dead,Matrix.zero_mulVec]
  · apply Matrix.ext_of_mulVec_single
    intro k
    have e := inside (Pi.single k 1) []
    rw [matWordProd_nil, Matrix.mul_one] at e
    rw [← Matrix.mulVec_mulVec,Matrix.zero_mulVec]
    exact e

private theorem append_active (K : Experiment h d) (hk : IsValidExperiment K)
    (D : MinimalCatalystCentralDecomp K) (t : Fin D.m)
    (w : List (Fin h)) (hw : D.toCentralDecomp.P t * matWordProd K w ≠ 0)
    (j : Fin h) (hj : j ∈ D.activeSet t) :
    ∃ u, D.toCentralDecomp.P t * matWordProd K (w ++ u ++ [j]) ≠ 0 := by
  let P := D.toCentralDecomp.P t
  let A := P * matWordProd K w
  have mem : A ∈ starGenSet K := StarGen.mul (D.P_mem_alg t) (word_algebra K w)
  have pa : P * A = A := by
    unfold A P
    rw [← Matrix.mul_assoc,(D.toCentralDecomp.P_orth t).2]
  by_contra hn
  have dead (u) : A * matWordProd K u * K j = 0 := by
    by_contra ne
    apply hn
    refine ⟨u,?_⟩
    rw [matWordProd_append,matWordProd_append,matWordProd_singleton,
      ← Matrix.mul_assoc,← Matrix.mul_assoc]
    exact ne
  obtain ⟨Q,comm,qj,aq⟩ := separate_prefix K hk A j dead
  have nz : (P * K j).trace ≠ 0 := (Finset.mem_filter.mp hj).2
  have first := D.trace_factor t (StarGen.gen j) comm
  rw [Matrix.mul_assoc,qj] at first
  have hp : P.trace ≠ 0 := by
    intro e
    change (D.toCentralDecomp.P t).trace = 0 at e
    rw [e,div_zero] at first
    exact nz first
  have hpq : (P * Q).trace ≠ 0 := by
    intro e
    change (D.toCentralDecomp.P t * Q).trace = 0 at e
    rw [e,mul_zero,zero_div] at first
    exact nz first
  have hnorm : (A * Aᴴ).trace ≠ 0 := by
    intro e
    apply hw
    apply eq_zero_of_isPD_trace_conjTranspose_mul_le_zero (isPD_one d)
    rw [Matrix.one_mul,Matrix.trace_mul_comm]
    change (A * Aᴴ).trace.re ≤ 0
    rw [e,Complex.zero_re]
  have second := D.trace_factor t (StarGen.mul mem (StarGen.star mem)) comm
  change (P * Q * (A * Aᴴ)).trace = (P * (A * Aᴴ)).trace * (P * Q).trace / P.trace at second
  rw [Matrix.mul_assoc P Q,← Matrix.mul_assoc Q A,comm A mem,aq,
    Matrix.zero_mul,Matrix.mul_zero,Matrix.trace_zero,← Matrix.mul_assoc P A,pa] at second
  exact div_ne_zero (mul_ne_zero hnorm hpq) hp second.symm

theorem block_walk (K : Experiment h d) (hk : IsValidExperiment K)
    (D : MinimalCatalystCentralDecomp K) (t : Fin D.m) (S : Finset (Fin h))
    (hs : S ⊆ D.activeSet t) :
    ∃ w, (∀ i ∈ S, i ∈ w) ∧ D.toCentralDecomp.P t * matWordProd K w ≠ 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨[],by simp,by simpa using D.P_ne_zero t⟩
  | @insert j S _ ih =>
    obtain ⟨w,seen,nz⟩ := ih (fun i hi => hs (Finset.mem_insert_of_mem hi))
    obtain ⟨u,hu⟩ := append_active K hk D t w nz j (hs (Finset.mem_insert_self _ _))
    refine ⟨w ++ u ++ [j],?_,hu⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with e | m
    · simp [e]
    · simp [seen i m]

theorem full_to_walk (K : Experiment h d) (hk : IsValidExperiment K)
    (D : MinimalCatalystCentralDecomp K) (t : Fin D.m) (ht : D.activeSet t = Finset.univ) :
    MultiHypCatalysis.HasSpanningWord K := by
  obtain ⟨w,seen,nz⟩ := block_walk K hk D t Finset.univ ht.ge
  exact ⟨w,fun i => seen i (Finset.mem_univ i),fun e => nz (by rw [e,Matrix.mul_zero])⟩

end QuantumSynergy
