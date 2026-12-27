import FcbPSource

namespace FixedCatalystBridge
open Matrix QuantumCommon QCert BlockDiagMemory CatalyticStructure
open scoped Kronecker ComplexOrder MatrixOrder

variable {I D G T : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype G] [DecidableEq G] {X : T → Sq I} {y : T → D → ℂ} {K : T → Sq G}

theorem ray_dominated {u : D → ℂ} {R : Sq D} {c : ℝ}
    (hu : star u ⬝ᵥ u = 1) (hr : IsQuantumState R) (hc : 0 < c)
    (h : (vecProj u - (c : ℂ) • R).PosSemidef) : R = vecProj u := by
  let P := vecProj u
  have hp : (1 - P).PosSemidef := (state_effect (ray_state hu)).2
  have hz : (1 - P) * vecProj u = 0 := by
    unfold P vecProj
    rw [Matrix.sub_mul,Matrix.one_mul,vecMulVec_mul_vecMulVec,hu,one_smul,sub_self]
  have ht := (positive_trace_product hp h).1
  rw [Matrix.mul_sub,hz,Matrix.mul_smul,zero_sub,trace_neg,trace_smul,smul_eq_mul,
    neg_nonneg] at ht
  have hc' : (0 : ℂ) < c := Complex.pos_iff.mpr ⟨hc,rfl⟩
  obtain ⟨hm,he⟩ := positive_trace_product hp hr.1
  have ht' := he.mp ((mul_eq_zero.mp (le_antisymm ht (mul_nonneg hc'.le hm))).resolve_left hc'.ne')
  rw [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at ht'
  exact binStart_pure_fixed hr ht'.symm

theorem ray_cancel (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, star (y i) ⬝ᵥ y i = 1)
    (hk : ∀ i, IsQuantumState (K i)) {v : G → ℂ} (hv : star v ⬝ᵥ v = 1)
    (hr : ∀ i, v ∈ LinearMap.range (K i).mulVecLin)
    (h : Exact (fun i => X i ⊗ₖ K i) (fun i => vecProj (y i))) :
    Exact X (fun i => vecProj (y i)) := by
  obtain ⟨Φ,hΦ⟩ := h
  obtain ⟨M,hM⟩ := constant_state_channel Unit _ (ray_state hv)
  have ht : Exact (fun _ : T => (1 : Sq Unit)) (fun _ => vecProj v) :=
    ⟨M,fun _ => by rw [hM]; simp⟩
  apply exact_trans (exact_trans (binOne_attach X) (exact_kron (exact_id X) ht))
  refine ⟨Φ,fun i => ?_⟩
  have hn : v ≠ 0 := by intro e; simp [e] at hv
  obtain ⟨c,hc,hle⟩ := exists_pos_smul_vecProj_le_of_mem_range (hk i).1 (hr i) hn
  have hs : IsQuantumState (X i ⊗ₖ vecProj v) := by
    refine ⟨(hx i).1.kronecker (ray_state hv).1,?_⟩
    rw [trace_kronecker,(hx i).2,(ray_state hv).2,one_mul]
  apply ray_dominated (hy i) (Φ.apply_isQuantumState hs) hc
  have hh : X i ⊗ₖ (K i - (c : ℂ) • vecProj v) =
      X i ⊗ₖ K i - (c : ℂ) • (X i ⊗ₖ vecProj v) := by
    rw [← kronecker_smul]
    ext a b : 1
    simp [mul_sub]
  have hl := Φ.apply_posSemidef ((hx i).1.kronecker hle)
  dsimp only at hΦ
  rwa [hh,CPTPMap.apply_sub,CPTPMap.apply_smul,hΦ] at hl

theorem pure_target_vector (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, star (y i) ⬝ᵥ y i = 1) (hk : ∀ i, IsQuantumState (K i))
    {v : G → ℂ} (hv : star v ⬝ᵥ v = 1) (hr : ∀ i, v ∈ LinearMap.range (K i).mulVecLin)
    {n m : ℕ} (h : fixedBlocks X (fun i => vecProj (y i)) K n m) :
    plainBlocks X (fun i => vecProj (y i)) n m := by
  obtain ⟨z,he,hg⟩ := ray_tensor y m
  unfold plainBlocks
  unfold fixedBlocks at h
  simp_rw [he] at h ⊢
  exact ray_cancel (fun i => tensorPowerMat_isQuantumState (hx i) n)
    (fun i => by rw [hg,hy,one_pow]) hk hv hr
    (exact_trans h (exact_drop _ _ (fun i => (hk i).2)))

theorem pure_target_iff [Nonempty T] (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, star (y i) ⬝ᵥ y i = 1) (n m : ℕ) :
    commonCatalyticBlocks X (fun i => vecProj (y i)) n m ↔
      plainBlocks X (fun i => vecProj (y i)) n m := by
  refine ⟨fun h => ?_,ordinary_to_common⟩
  obtain ⟨G,_,_,K,hk,ht,he⟩ := common_compress h
  obtain ⟨t⟩ := ‹Nonempty T›
  have hg : Nonempty G := by
    by_contra! hz
    have h' := ht t
    simp [trace] at h'
  obtain ⟨a⟩ := hg
  let v : G → ℂ := Pi.single a 1
  have hv : star v ⬝ᵥ v = 1 := by simp [dotProduct,v,Pi.single_apply]
  exact pure_target_vector hx hy (fun i => ⟨(hk i).posSemidef,ht i⟩) hv
    (fun i => mulVec_surjective_iff_isUnit.mpr (hk i).isUnit v) he

theorem pure_source_prepared_iff [Fintype T] [Nonempty T] {x : T → I → ℂ}
    {Y : T → Sq D} {n m : ℕ} (hx : ∀ i, star (x i) ⬝ᵥ x i = 1)
    (hy : ∀ i, IsQuantumState (Y i)) (hn : 0 < n) :
    preparedBlocks (fun i => vecProj (x i)) Y n m ↔
      ∀ i j, ‖star (x i) ⬝ᵥ x j‖ ^ n ≤ rootFidelity (Y i) (Y j) ^ m := by
  have hd : Nonempty D := by
    by_contra! he
    obtain ⟨t⟩ := ‹Nonempty T›
    have h := (hy t).2
    simp [trace] at h
  exact pure_source_iff hx hy (Or.inl hn)

end FixedCatalystBridge

