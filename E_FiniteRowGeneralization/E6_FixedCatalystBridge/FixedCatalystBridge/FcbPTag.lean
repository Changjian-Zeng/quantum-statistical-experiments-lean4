import FcbPEdge

namespace FixedCatalystBridge
open Matrix QuantumCommon QCert BlockDiagMemory CatalyticStructure
open scoped Kronecker ComplexOrder MatrixOrder

variable {T I D : Type} [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I]
    [Fintype D] [DecidableEq D] {s : ℝ} {p : T → T × T → ℝ}

theorem tag_column [Nonempty T] {x : T → I → ℂ}
    (z : T → T × T → Fin 2 → ℂ)
    (hz : ∀ i e, star (z i e) ⬝ᵥ z i e = (p i e : ℂ))
    (hg : ∀ i j, ∑ e, star (z i e) ⬝ᵥ z j e = star (x i) ⬝ᵥ x j) :
    Exact (fun i => vecProj (x i)) (fun i => diagLaw (p i)) := by
  let w (i : T) (a : (T × T) × Fin 2) (b : T × T) :=
    if a.1 = b then z i a.1 a.2 else 0
  refine ray_columns w ?_ ?_
  · intro i j
    rw [Fintype.sum_prod_type,← hg]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp [w,dotProduct]
  intro i
  ext a b : 1
  rw [Fintype.sum_prod_type,Matrix.sum_apply,diagLaw,diagonal_apply]
  simp only [Matrix.sum_apply,vecProj_apply,w]
  by_cases h : a = b
  · subst b
    simp [← hz i a,dotProduct,mul_comm]
  simp [h]

theorem tag_prepare [Nonempty T] (hp : PairLaw p s) {x : T → I → ℂ}
    (hx : ∀ i, star (x i) ⬝ᵥ x i = 1) {c : ℕ}
    (hb : ∀ i j, i ≠ j → ‖star (x i) ⬝ᵥ x j‖ ^ c ≤ 2*s) :
    Exact (fun i => tensorPowerMat (vecProj (x i)) c) (fun i => diagLaw (p i)) := by
  obtain ⟨z,he,hg⟩ := ray_tensor x c
  have hd (i : T) : star (z i) ⬝ᵥ z i = 1 := by rw [hg,hx,one_pow]
  obtain ⟨w,hw,hw'⟩ := pair_vectors hp hd
    (fun i j => (star_dotProduct _ _).symm) (fun i j h => by rw [hg,norm_pow]; exact hb _ _ h)
  simp_rw [he]
  exact tag_column w hw hw'

omit [Fintype D] [DecidableEq D] in
theorem tag_expand (Y : Sq D) (p : T → ℝ) :
    ∑ e, (p e : ℂ) • (Y ⊗ₖ letterState e) = Y ⊗ₖ diagLaw p := by
  ext ⟨i,a⟩ ⟨j,b⟩ : 1
  by_cases h : a = b
  · subst b
    simp [Matrix.sum_apply,letterState,diagLaw,mul_comm]
  simp [Matrix.sum_apply,letterState,diagLaw,h]

theorem tag_control [Nonempty D] [Nonempty T] {x : T → I → ℂ} {Y : T → Sq D}
    (hp : PairLaw p s) (hx : ∀ i, star (x i) ⬝ᵥ x i = 1)
    (hy : ∀ i, IsQuantumState (Y i))
    (hf : ∀ i j, ‖star (x i) ⬝ᵥ x j‖ ≤ rootFidelity (Y i) (Y j)) :
    Exact (fun i => vecProj (x i) ⊗ₖ diagLaw (p i)) (fun i => Y i ⊗ₖ diagLaw (p i)) := by
  have ht (e : T × T) (i : T) : IsQuantumState (Y i ⊗ₖ letterState e) := by
    refine ⟨(hy i).1.kronecker (letter_state _).1,?_⟩
    rw [trace_kronecker,(hy i).2,(letter_state _).2,one_mul]
  have hh (e : T × T) : ∃ Φ : CPTPMap I (D × T × T),
      Φ.apply (vecProj (x e.1)) = Y e.1 ⊗ₖ letterState e ∧
      Φ.apply (vecProj (x e.2)) = Y e.2 ⊗ₖ letterState e := by
    apply ray_binary (hx _) (hx _) (ht e _) (ht e _)
    rw [mean_fid_kron (hy _).1 (hy _).1 (letter_state _).1 (letter_state _).1]
    exact (hf _ _).trans (le_mul_of_one_le_right (rootFidelity_nonneg _ _)
      (row_fidelity_self (letter_state _)))
  choose Φ h₁ h₂ using hh
  obtain ⟨Ψ,he⟩ := controlled_channel Φ
  refine ⟨Ψ,fun i => ?_⟩
  change Ψ.apply _ = Y i ⊗ₖ diagLaw (p i)
  rw [he,← tag_expand]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : i = e.1
  · rw [h,h₁]
  by_cases g : i = e.2
  · rw [g,h₂]
  simp [hp.2.2.2.1 i e h g]

end FixedCatalystBridge

