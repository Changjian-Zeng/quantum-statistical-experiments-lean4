import FcbPSource
import QuantumCommon.MeanBlockOrthogonal

namespace FixedCatalystBridge
open Matrix QuantumCommon QCert BlockDiagMemory CatalyticStructure
open scoped Kronecker ComplexOrder MatrixOrder

variable {T I D : Type} [Fintype T] [Nonempty T] [Fintype I] [DecidableEq I]
    [Fintype D] [DecidableEq D] {x : T → I → ℂ} {Y : T → Sq D}

omit [Nonempty T] in
theorem zero_label_prepare {G : Type} [Fintype G] [DecidableEq G] [Nonempty G]
    (hx : ∀ i, star (x i) ⬝ᵥ x i = 1) (f : T → G)
    (hf : ∀ i j, star (x i) ⬝ᵥ x j ≠ 0 → f i = f j) :
    Exact (fun i => tensorPowerMat (vecProj (x i)) 1) (fun i => letterState (f i)) := by
  classical
  obtain ⟨z,he,hg⟩ := ray_tensor x 1
  simp_rw [he]
  let w (i : T) (k : Fin 1 → I) (a : G) := if f i = a then z i k else 0
  refine ray_columns w ?_ ?_
  · intro i j
    by_cases h : f i = f j
    · simp [dotProduct,w,h]
    have hz : star (z i) ⬝ᵥ z j = 0 := by
      rw [hg,pow_one]
      exact by_contra fun e => h (hf i j e)
    rw [hz]
    exact Finset.sum_eq_zero fun k _ => by simp [w,dotProduct,h]
  intro i
  have h : star (z i) ⬝ᵥ z i = 1 := by rw [hg,hx,pow_one]
  ext a b : 1
  rw [Matrix.sum_apply,letterState,diagonal_apply]
  by_cases ha : f i = a
  · subst a
    by_cases hb : f i = b
    · subst b
      simp [vecProj_apply,w,← h,dotProduct,mul_comm]
    simp [vecProj_apply,w,hb]
  · simp [vecProj_apply,w,ha]

theorem pure_source_zero (hx : ∀ i, star (x i) ⬝ᵥ x i = 1)
    (hy : ∀ i, IsQuantumState (Y i)) (m : ℕ) :
    preparedBlocks (fun i => vecProj (x i)) Y 0 m ↔
      ∀ i j, star (x i) ⬝ᵥ x j ≠ 0 → tensorPowerMat (Y i) m = tensorPowerMat (Y j) m := by
  classical
  constructor
  · intro h i j hij
    apply row_fidelity_equal (tensorPowerMat_isQuantumState (hy i) m)
      (tensorPowerMat_isQuantumState (hy j) m)
    rw [mean_fid_power (hy i).1 (hy j).1]
    simpa only [pow_zero] using prepared_fidelity (fun i => ray_state (hx i)) hy h i j
      (Or.inr (by rw [rootFidelity_vecProj]; exact norm_pos_iff.mpr hij))
  intro h
  let Z (i : T) := tensorPowerMat (Y i) m
  let G := Set.range Z
  let f : T → G := Set.rangeFactorization Z
  let _ : Fintype G := Fintype.ofFinite _
  let _ : Nonempty G := ⟨f (Classical.arbitrary T)⟩
  let K (i : T) := letterState (f i)
  refine ⟨G,_,_,K,fun i => letter_state _,⟨1,zero_lt_one,zero_label_prepare hx f
    (fun i j hij => Subtype.ext (h i j hij))⟩,?_⟩
  apply exact_trans (mean_drop_left (fun i => tensorPowerMat (vecProj (x i)) 0) K
    (fun i => (tensorPowerMat_isQuantumState (ray_state (hx i)) 0).2))
  apply (diagonal_exact_iff (fun i a => if f i = a then 1 else 0)
    (fun i => Z i ⊗ₖ K i)).mpr
  refine ⟨fun a : G => a.val ⊗ₖ letterState a,fun a => ?_,fun i => ?_⟩
  · have hz : IsQuantumState a.val := by
      obtain ⟨i,hi⟩ := a.property
      exact hi ▸ tensorPowerMat_isQuantumState (hy i) m
    exact ⟨hz.1.kronecker (letter_state a).1,by rw [trace_kronecker,hz.2,(letter_state a).2,one_mul]⟩
  · simp [ite_smul]
    rfl

theorem pure_source_zero_counterexample :
    let v (i : Fin 2) (j : Fin 2) : ℂ := if i = j then 1 else 0
    let X (i : Fin 2) := vecProj (v i)
    (∀ i, star (v i) ⬝ᵥ v i = 1) ∧ star (v 0) ⬝ᵥ v 1 = 0 ∧
    preparedBlocks X X 0 1 ∧
    ¬ ∀ i j, ‖star (v i) ⬝ᵥ v j‖ ^ (0:ℕ) ≤ rootFidelity (X i) (X j) ^ (1:ℕ) := by
  intro v X
  have hg (i j : Fin 2) : star (v i) ⬝ᵥ v j = if i = j then 1 else 0 := by
    simp [dotProduct,v]
  have hx (i : Fin 2) : star (v i) ⬝ᵥ v i = 1 := by simp [hg]
  refine ⟨hx,by simp [hg],(pure_source_zero hx (fun i => ray_state (hx i)) 1).mpr ?_,?_⟩
  · intro i j hij
    have h : i = j := by by_contra hn; exact hij (by simp [hg,hn])
    rw [h]
  · intro h
    have e := h 0 1
    norm_num [X,rootFidelity_vecProj,hg] at e

end FixedCatalystBridge
