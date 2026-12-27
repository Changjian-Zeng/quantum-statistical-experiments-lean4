import FcbPTag

namespace FixedCatalystBridge
open Matrix QuantumCommon QCert BlockDiagMemory CatalyticStructure
open scoped Kronecker ComplexOrder MatrixOrder

variable {I D T G : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype G] [DecidableEq G] {X : T → Sq I} {Y : T → Sq D} {K : T → Sq G}
    {x : T → I → ℂ} {n m : ℕ}

theorem prepared_fidelity (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (h : preparedBlocks X Y n m) (i j : T) (ha : 0 < n ∨ 0 < rootFidelity (X i) (X j)) :
    rootFidelity (X i) (X j) ^ n ≤ rootFidelity (Y i) (Y j) ^ m := by
  obtain ⟨G,_,_,K,hk,⟨c,_,Φ,hΦ⟩,Ψ,hΨ⟩ := h
  by_cases hz : rootFidelity (X i) (X j) = 0
  · rw [hz,zero_pow (ha.resolve_right (by rw [hz]; exact lt_irrefl _)).ne']
    exact pow_nonneg (rootFidelity_nonneg _ _) _
  have hpos := lt_of_le_of_ne (rootFidelity_nonneg _ _) (Ne.symm hz)
  have h₀ (k : T) (t : ℕ) := tensorPowerMat_posSemidef (hx k).1 t
  have h₁ (k : T) (t : ℕ) := tensorPowerMat_posSemidef (hy k).1 t
  have hf := rootFidelity_cptp_mono Φ (h₀ i c) (h₀ j c)
  have hb := rootFidelity_cptp_mono Ψ ((h₀ i n).kronecker (hk i).1) ((h₀ j n).kronecker (hk j).1)
  dsimp only at hΦ hΨ
  rw [hΦ,hΦ,mean_fid_power (hx i).1 (hx j).1] at hf
  rw [hΨ,hΨ,mean_fid_kron (h₀ i n) (h₀ j n) (hk i).1 (hk j).1,
    mean_fid_kron (h₁ i m) (h₁ j m) (hk i).1 (hk j).1,
    mean_fid_power (hx i).1 (hx j).1,mean_fid_power (hy i).1 (hy j).1] at hb
  exact le_of_mul_le_mul_right hb ((pow_pos hpos c).trans_le hf)

theorem tag_fixed [Fintype T] [DecidableEq T] [Nonempty T] [Nonempty D]
    {p : T → T × T → ℝ} {s : ℝ} (hp : PairLaw p s)
    (hx : ∀ i, star (x i) ⬝ᵥ x i = 1) (hy : ∀ i, IsQuantumState (Y i))
    (h : ∀ i j, ‖star (x i) ⬝ᵥ x j‖ ^ n ≤ rootFidelity (Y i) (Y j) ^ m) :
    fixedBlocks (fun i => vecProj (x i)) Y (fun i => diagLaw (p i)) n m := by
  obtain ⟨z,he,hg⟩ := ray_tensor x n
  unfold fixedBlocks
  simp_rw [he]
  refine tag_control hp (fun i => ?_) (fun i => tensorPowerMat_isQuantumState (hy i) m)
    (fun i j => ?_)
  · rw [hg,hx,one_pow]
  rw [hg,norm_pow,mean_fid_power (hy i).1 (hy j).1]
  exact h i j

open Filter Topology in
theorem tag_length [Fintype T] (hx : ∀ i, star (x i) ⬝ᵥ x i = 1)
    (hi : Function.Injective (fun i => vecProj (x i))) {s : ℝ} (hs : 0 < s) :
    ∃ c : ℕ, 0 < c ∧ ∀ i j, i ≠ j → ‖star (x i) ⬝ᵥ x j‖ ^ c ≤ 2*s := by
    have h : ∀ᶠ c : ℕ in atTop, ∀ i j, i ≠ j → ‖star (x i) ⬝ᵥ x j‖ ^ c ≤ 2*s := by
      refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
      by_cases he : i = j
      · exact Filter.Eventually.of_forall (fun _ hn => (hn he).elim)
      have lt : ‖star (x i) ⬝ᵥ x j‖ < 1 := by
        by_contra! hb
        apply he
        apply hi
        exact row_fidelity_equal (ray_state (hx i)) (ray_state (hx j))
          (by rwa [rootFidelity_vecProj])
      exact ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) lt).eventually
        (ge_mem_nhds (show 0 < 2*s by positivity))).mono fun _ hg _ => hg
    exact ((eventually_gt_atTop (0 : ℕ)).and h).exists

end FixedCatalystBridge

