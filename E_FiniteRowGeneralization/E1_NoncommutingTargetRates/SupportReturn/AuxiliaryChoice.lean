import ChannelCompression
import FaithfulReturn
import QuantumCommon.MeanAccuracy
import QuantumCommon.Parallel

/-! Choice of a finite product-return auxiliary and preparation of the cyclic construction. -/

namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped Kronecker

variable {ι I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : ι → Sq I} {Y : ι → Sq J} {n : ℕ}

def CoveredReturn (X : ι → Sq I) (Y : ι → Sq J) : Prop :=
  ∃ (G : Type) (_f : Fintype G) (_d : DecidableEq G) (K : ι → Sq G),
    (∀ i, IsQuantumState (K i)) ∧ CoversSource X K ∧
    Exact (fun i => X i ⊗ₖ K i) (fun i => Y i ⊗ₖ K i)

def PreparedReturn (X : ι → Sq I) (Y : ι → Sq J) : Prop :=
  ∃ (G : Type) (_f : Fintype G) (_d : DecidableEq G) (K : ι → Sq G),
    (∀ i, IsQuantumState (K i)) ∧ Prepared X K ∧
    Exact (fun i => X i ⊗ₖ K i) (fun i => Y i ⊗ₖ K i)

theorem covered_return_iff_prepared_return [Fintype ι] (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) : CoveredReturn X Y ↔ PreparedReturn X Y := by
  constructor
  · rintro ⟨G,f,d,K,hk,hc,h⟩
    obtain ⟨T,ht,hp,g⟩ := compressed_exact hx hy hk hc h
    exact ⟨G,f,d,T,ht,hp,g⟩
  · rintro ⟨G,f,d,K,hk,hp,h⟩
    exact ⟨G,f,d,K,hk,((prepared_iff_tests hx hk).mp hp).2.2,h⟩

private theorem return_average (hn : 0 < n) (Z : Fin n → ι → Sq J)
    (hz : ∀ j, Exact X (Z j)) :
    Exact X (fun i => ((1 / (n : ℝ) : ℝ) : ℂ) • ∑ j, Z j i) := by
  have cv : Convex ℝ {B : ι → Sq J | Exact X B} := by
    rintro U ⟨Φ,hΦ⟩ V ⟨Ψ,hΨ⟩ a b ha hb he
    refine ⟨CPTPMap.convexComb Φ Ψ b hb (by linarith), fun i => ?_⟩
    rw [CPTPMap.convexComb_apply, hΦ, hΨ, show 1 - b = a by linarith]
    rfl
  let w : Fin n → ℝ := fun _ => 1 / (n : ℝ)
  have nw : ∀ j ∈ Finset.univ, 0 ≤ w j := fun _ _ => by unfold w; positivity
  have sw : ∑ j, w j = 1 := by
    have ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp [w, ne]
  have h : Exact X (∑ j, w j • Z j) := cv.sum_mem nw sw (fun j _ => hz j)
  have e : (∑ j, w j • Z j) = (fun i => ((1 / (n : ℝ) : ℝ) : ℂ) • ∑ j, Z j i) := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, w, ← Finset.smul_sum]
    rfl
  rwa [e] at h

section Cyclic
variable {h a b : ℕ} {U : Fin h → Sq (Fin a)} {V : Fin h → Sq (Fin b)}

private theorem return_slot (hu : ∀ i, IsQuantumState (U i))
    (hv : ∀ i, IsQuantumState (V i)) (step : plainBlocks U V n n) (j : Fin n) :
    Exact (fun i => tensorPowerMat (U i) (n+n))
      (fun i => ZeroInterDuality.cyclicSlotState U V n i j) := by
  let k := n - 1 - j.val
  have first := discard_power U (fun i => (hu i).2) (show k ≤ n by unfold k; omega)
  have second := exact_trans step (discard_power V (fun i => (hv i).2) j.isLt.le)
  obtain ⟨Φ,e⟩ := exact_kron first second
  let p := ((wordIndex a k).prodCongr (wordIndex b j.val)).trans finProdFinEquiv
  apply (common_relabel_iff (Equiv.refl _) p
    (fun i => tensorPowerMat (U i) (n+n))
    (fun i => ZeroInterDuality.cyclicSlotState U V n i j)).mpr
  refine ⟨relabel (splitWord _ n n) (Equiv.refl _) Φ, fun i => ?_⟩
  dsimp only at e ⊢
  change (relabel (splitWord _ n n) (Equiv.refl _) Φ).apply (tensorPowerMat (U i) (n+n)) = _
  rw [tensor_split, relabel_apply, e]
  change tensorPowerMat (U i) k ⊗ₖ tensorPowerMat (V i) j.val =
    (ZeroInterDuality.matTensor (ZeroInterDuality.matTensorPow (U i) k)
      (ZeroInterDuality.matTensorPow (V i) j.val)).submatrix p p
  rw [← zero_power_word, ← zero_power_word]
  ext x y : 1
  simp only [p, kroneckerMap_apply, Matrix.submatrix_apply, Equiv.trans_apply,
    ZeroInterDuality.matTensor, Matrix.of_apply, Equiv.symm_apply_apply]
  rfl

/-- Two blocks suffice to prepare the full cyclic register. In slot j we keep
    n-1-j inputs from the first block and j outputs from the second. -/
theorem cyclic_preparation (hu : ∀ i, IsQuantumState (U i))
    (hv : ∀ i, IsQuantumState (V i)) (hn : 0 < n) (step : plainBlocks U V n n) :
    Exact (fun i => tensorPowerMat (U i) (n+n)) (ZeroInterDuality.cyclicShiftCatalyst U V n) := by
  let D := ZeroInterDuality.cyclicBlockDim a b n
  let W := ZeroInterDuality.blockIso D
  apply return_average hn (fun j i =>
    W j * ZeroInterDuality.cyclicSlotState U V n i j * (W j)ᴴ)
  intro j
  obtain ⟨Ψ,hΨ⟩ := mean_push_channel (W j)
    (ZeroInterDuality.blockIso_conjTranspose_mul_self D j)
  exact exact_trans (return_slot hu hv step j) ⟨Ψ,fun i => hΨ _⟩

end Cyclic

private theorem return_coordinates (hx : ∀ i, IsQuantumState (X i)) :
    ∃ U : ι → Sq (Fin (Fintype.card I)), (∀ i, IsQuantumState (U i)) ∧
      Exact X U ∧ Exact U X := by
  let e := (Fintype.equivFin I).symm
  let U := fun i => (X i).submatrix e e
  have f : Exact X U := (common_relabel_iff (Equiv.refl _) e X X).mp (exact_id X)
  have g : Exact U X := (common_relabel_iff e (Equiv.refl _) X X).mp (exact_id X)
  refine ⟨U,?_,f,g⟩
  obtain ⟨Φ,hΦ⟩ := f
  intro i
  rw [← hΦ]
  exact ⟨Φ.apply_posSemidef (hx i).1, (Φ.apply_trace _).trans (hx i).2⟩

variable [Fintype ι]

/-- Equal positive block lengths give a product return with an explicit
    preparation length, independently of the ranks of all input and output states. -/
theorem prepared_return_double (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hn : 0 < n) (step : plainBlocks X Y n n) :
    ∃ (G : Type) (_f : Fintype G) (_d : DecidableEq G) (K : ι → Sq G),
      (∀ i, IsQuantumState (K i)) ∧ Exact (fun i => tensorPowerMat (X i) (n+n)) K ∧
      Exact (fun i => X i ⊗ₖ K i) (fun i => Y i ⊗ₖ K i) := by
  obtain ⟨U,hu,xu,ux⟩ := return_coordinates hx
  obtain ⟨V,hv,yv,vy⟩ := return_coordinates hy
  let e := Fintype.equivFin ι
  let A := fun j => U (e.symm j)
  let B := fun j => V (e.symm j)
  have ha : ∀ i, IsQuantumState (A i) := fun _ => hu _
  have hb : ∀ i, IsQuantumState (B i) := fun _ => hv _
  have f : plainBlocks A B n n := by
    obtain ⟨Φ,hΦ⟩ := exact_trans (exact_power ux n) (exact_trans step (exact_power yv n))
    exact ⟨Φ, fun j => hΦ (e.symm j)⟩
  let C := ZeroInterDuality.cyclicShiftCatalyst A B n
  let K := fun i => C (e i)
  have hc : ∀ j, IsQuantumState (C j) := (zero_valid_iff C).mp
    (ZeroInterDuality.isValidExperiment_cyclicShiftCatalyst
      ((zero_valid_iff A).mpr ha) ((zero_valid_iff B).mpr hb) hn)
  refine ⟨_,inferInstance,inferInstance,K,fun i => hc (e i),?_,?_⟩
  · apply exact_trans (exact_power xu _)
    obtain ⟨Φ,hΦ⟩ := cyclic_preparation ha hb hn f
    exact ⟨Φ, fun i => by simpa only [A, Equiv.symm_apply_apply] using hΦ (e i)⟩
  · apply exact_trans (exact_kron xu (exact_id K))
    refine exact_trans ?_ (exact_kron vy (exact_id K))
    obtain ⟨Ψ,hΨ⟩ := cyclic_return hn f
    exact ⟨Ψ, fun i => by simpa only [A, B, Equiv.symm_apply_apply] using hΨ (e i)⟩

theorem prepared_return_of_equal (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hn : 0 < n) (step : plainBlocks X Y n n) :
    PreparedReturn X Y := by
  obtain ⟨G,f,d,K,hk,p,h⟩ := prepared_return_double hx hy hn step
  exact ⟨G,f,d,K,hk,⟨n+n,Nat.add_pos_left hn _,p⟩,h⟩

theorem prepared_return_of_block (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (step : ∃ n, 0 < n ∧ plainBlocks X Y n n) :
    PreparedReturn X Y := by
  obtain ⟨n,hn,h⟩ := step
  exact prepared_return_of_equal hx hy hn h

theorem prepared_return_of_exact (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (step : Exact X Y) : PreparedReturn X Y :=
  prepared_return_of_equal hx hy Nat.one_pos (exact_power step 1)

end QuantumCommon
