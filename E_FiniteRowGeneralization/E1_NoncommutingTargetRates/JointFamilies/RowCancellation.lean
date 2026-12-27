import QuantumCommon.MeanBlockFid

/-! Exact product return preserves repeated hypotheses whenever the two
corresponding auxiliary states have nonorthogonal supports. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped Kronecker ComplexOrder

variable {I J H τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype H] [DecidableEq H] {X : τ → Sq I} {Z : τ → Sq J} {K : τ → Sq H}
    {A B : Sq I}

theorem row_fidelity_self (ha : IsQuantumState A) : 1 ≤ rootFidelity A A := by
  obtain ⟨U, _, hu, _, _⟩ := uhlmann_exists_optimal_purification ha.1 ha.1
  have h := uhlmann_purification_le ha.1 ha.1 U U hu hu
  rwa [trace_mul_comm, hu, ha.2, norm_one] at h

theorem row_fidelity_equal (ha : IsQuantumState A) (hb : IsQuantumState B)
    (h : 1 ≤ rootFidelity A B) : A = B := by
  obtain ⟨U, V, hu, hv, he⟩ := uhlmann_exists_optimal_purification ha.1 hb.1
  have e : (Vᴴ * U).trace = (rootFidelity A B : ℂ) := by
    rw [← conjTranspose_conjTranspose U, ← conjTranspose_mul, trace_conjTranspose,
      he, Complex.star_def, Complex.conj_ofReal]
  have t : ((U - V)ᴴ * (U - V)).trace = (2 : ℂ) - 2 * (rootFidelity A B : ℂ) := by
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      trace_sub, trace_sub, trace_sub, he, e, trace_mul_comm Uᴴ U, trace_mul_comm Vᴴ V,
      hu, hv, ha.2, hb.2]
    ring
  have p := Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self (U-V)).trace_nonneg
  rw [t] at p
  have q := p.1
  simp at q
  have hvu : rootFidelity A B = 1 := by linarith
  have eq : U = V := sub_eq_zero.mp (trace_conjTranspose_mul_self_eq_zero_iff.mp (by
    rw [t, hvu, Complex.ofReal_one, mul_one, sub_self]))
  rw [← hu, ← hv, eq]

theorem row_overlap_cancel (hx : ∀ i, IsQuantumState (X i))
    (hz : ∀ i, IsQuantumState (Z i)) (hk : ∀ i, IsQuantumState (K i))
    (h : Exact (fun i => X i ⊗ₖ K i) (fun i => Z i ⊗ₖ K i))
    {i j : τ} (hn : K i * K j ≠ 0) (e : X i = X j) : Z i = Z j := by
  obtain ⟨Φ, hΦ⟩ := h
  have g := rootFidelity_cptp_mono Φ ((hx i).1.kronecker (hk i).1)
    ((hx j).1.kronecker (hk j).1)
  dsimp only at hΦ
  rw [hΦ i, hΦ j, mean_fid_kron (hx i).1 (hx j).1 (hk i).1 (hk j).1,
    mean_fid_kron (hz i).1 (hz j).1 (hk i).1 (hk j).1, e] at g
  exact row_fidelity_equal (hz i) (hz j) ((row_fidelity_self (hx j)).trans
    (le_of_mul_le_mul_right g (mean_fid_positive (hk i).1 (hk j).1 hn)))

theorem row_faithful_cancel (hx : ∀ i, IsQuantumState (X i))
    (hz : ∀ i, IsQuantumState (Z i)) (hk : ∀ i, IsFaithfulState (K i))
    (h : Exact (fun i => X i ⊗ₖ K i) (fun i => Z i ⊗ₖ K i))
    {i j : τ} (e : X i = X j) : Z i = Z j := by
  refine row_overlap_cancel hx hz (fun k => (hk k).isQuantumState) h ?_ e
  intro he
  have zero : K j = 0 := (hk i).1.isUnit.mul_left_cancel (he.trans (Matrix.mul_zero _).symm)
  have bad := (hk j).2
  rw [zero, trace_zero] at bad
  exact zero_ne_one bad

end QuantumCommon
