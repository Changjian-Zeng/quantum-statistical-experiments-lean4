import FcbPBound

namespace FixedCatalystBridge
open Matrix QuantumCommon QCert BlockDiagMemory CatalyticStructure
open scoped Kronecker ComplexOrder MatrixOrder

variable {T I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {x : T → I → ℂ} {Y : T → Sq D} {n m : ℕ}

theorem ray_repeat (hx : ∀ i, star (x i) ⬝ᵥ x i = 1) (hy : ∀ i, IsQuantumState (Y i))
    (hf : ∀ i j, ‖star (x i) ⬝ᵥ x j‖ ^ n ≤ rootFidelity (Y i) (Y j) ^ m)
    (i j : T) (he : vecProj (x i) = vecProj (x j)) :
    tensorPowerMat (Y i) m = tensorPowerMat (Y j) m := by
  apply row_fidelity_equal (tensorPowerMat_isQuantumState (hy i) m)
    (tensorPowerMat_isQuantumState (hy j) m)
  rw [mean_fid_power (hy i).1 (hy j).1]
  refine le_trans ?_ (hf i j)
  rw [← rootFidelity_vecProj,he]
  exact one_le_pow₀ (row_fidelity_self (ray_state (hx j)))

theorem pure_source_uniform [Fintype T] [Nonempty T] (hx : ∀ i, star (x i) ⬝ᵥ x i = 1) :
    ∃ (G : Type) (_f : Fintype G) (_d : DecidableEq G) (p : T → G → ℝ),
      (∀ i, IsQuantumState (diagLaw (p i))) ∧
      Prepared (fun i => vecProj (x i)) (fun i => diagLaw (p i)) ∧
      ∀ {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] {Y : T → Sq D}
        {n m : ℕ}, (∀ i, IsQuantumState (Y i)) →
        (∀ i j, ‖star (x i) ⬝ᵥ x j‖ ^ n ≤ rootFidelity (Y i) (Y j) ^ m) →
        fixedBlocks (fun i => vecProj (x i)) Y (fun i => diagLaw (p i)) n m := by
  classical
  let X (i : T) := vecProj (x i)
  let R := Set.range X
  let b (i : T) : R := ⟨X i,Set.mem_range_self i⟩
  let a (r : R) := Classical.choose r.property
  have ea (r : R) : vecProj (x (a r)) = r.val := Classical.choose_spec r.property
  have ei (i : T) : vecProj (x (a (b i))) = vecProj (x i) := ea (b i)
  have hi : Function.Injective (fun r : R => vecProj (x (a r))) :=
    fun r t h => Subtype.ext ((ea r).symm.trans (h.trans (ea t)))
  let _ : Fintype R := Fintype.ofFinite _
  let _ : Nonempty R := ⟨b (Classical.arbitrary T)⟩
  obtain ⟨s,p,hp⟩ := pair_law (T := R)
  obtain ⟨c,hc,hb⟩ := tag_length (fun r => hx (a r)) hi hp.1
  refine ⟨R × R,inferInstance,inferInstance,fun i => p (b i),
    fun i => diagonal_state _ (hp.2.1 _) (hp.2.2.1 _),?_,?_⟩
  · obtain ⟨Φ,e⟩ := tag_prepare hp (fun r => hx (a r)) hb
    refine ⟨c,hc,Φ,fun i => ?_⟩
    have q := e (b i)
    dsimp only at q
    rw [ei] at q
    exact q
  intro D _ _ _ Y n m hy hf
  obtain ⟨Φ,e⟩ := tag_fixed hp (fun r => hx (a r)) (fun r => hy (a r))
    (fun r t => hf (a r) (a t))
  refine ⟨Φ,fun i => ?_⟩
  have q := e (b i)
  dsimp only at q
  rw [ei,ray_repeat hx hy hf _ _ (ei i)] at q
  exact q

theorem pure_source_iff [Fintype T] [Nonempty T] [Nonempty D]
    (hx : ∀ i, star (x i) ⬝ᵥ x i = 1) (hy : ∀ i, IsQuantumState (Y i))
    (ha : 0 < n ∨ ∀ i j, 0 < ‖star (x i) ⬝ᵥ x j‖) :
    preparedBlocks (fun i => vecProj (x i)) Y n m ↔
      ∀ i j, ‖star (x i) ⬝ᵥ x j‖ ^ n ≤ rootFidelity (Y i) (Y j) ^ m := by
  constructor
  · intro h i j
    rw [← rootFidelity_vecProj]
    exact prepared_fidelity (fun i => ray_state (hx i)) hy h i j
      (ha.imp_right (fun ht => by rw [rootFidelity_vecProj]; exact ht i j))
  intro hf
  obtain ⟨G,_,_,p,hp,hk,he⟩ := pure_source_uniform hx
  exact ⟨G,_,_,fun i => diagLaw (p i),hp,hk,he hy hf⟩

end FixedCatalystBridge

