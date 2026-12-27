import QuantumCommon.Reuse
import QuantumCommon.Select
import Base

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert Filter
open scoped MatrixOrder ComplexOrder Kronecker

variable {I J L ι : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype L] [DecidableEq L] {X : ι → Sq I} {Y : ι → Sq J} {K : ι → Sq L}

theorem eventual_equal_of_gain (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) {n m : ℕ} (hn : 0 < n) (hm : n < m)
    (step : plainBlocks X Y n m) :
    ∀ᶠ j : ℕ in atTop, plainBlocks X Y j j := by
  have st := plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2)
  have gt : (1:ℝ) < (m:ℝ)/n := by
    rw [one_lt_div (by exact_mod_cast hn : (0:ℝ) < n)]
    exact_mod_cast hm
  obtain ⟨N,hN⟩ := eventual_of_better_block st hn step zero_le_one gt
  exact eventually_atTop.mpr ⟨N,fun j hj => by simpa using hN j hj⟩

def singleSlot (I : Type) : (Fin 1 → I) ≃ I :=
  ⟨fun f => f 0,fun i _ => i,fun f => funext fun j => congrArg f (Subsingleton.elim 0 j),
    fun _ => rfl⟩

omit [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L] in
theorem singleSlot_product (A : Sq I) (B : Sq L) :
    (A ⊗ₖ B).submatrix ((singleSlot I).prodCongr (Equiv.refl L))
      ((singleSlot I).prodCongr (Equiv.refl L)) = tensorPowerMat A 1 ⊗ₖ B := by
  ext i j : 1
  simp only [submatrix_apply,kroneckerMap_apply,tensorPowerMat_apply,Fin.prod_univ_one]
  rfl

theorem single_return_block
    (step : Exact (fun i => X i ⊗ₖ K i) (fun i => Y i ⊗ₖ K i)) :
    fixedBlocks X Y K 1 1 := by
  obtain ⟨Φ,e⟩ := step
  refine ⟨relabel ((singleSlot I).prodCongr (Equiv.refl L))
    ((singleSlot J).prodCongr (Equiv.refl L)) Φ,fun i => ?_⟩
  dsimp only at e ⊢
  rw [← singleSlot_product, relabel_apply, e, singleSlot_product]

/-- The same register can be reused without increasing the number of
copies needed for its preparation. -/
theorem prepared_return_blocks (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hk : ∀ i, IsQuantumState (K i))
    (prep : Prepared X K)
    (step : Exact (fun i => X i ⊗ₖ K i) (fun i => Y i ⊗ₖ K i)) :
    ∃ t : ℕ, 0 < t ∧ ∀ n : ℕ, plainBlocks X Y (n+t) n := by
  obtain ⟨t,ht,p⟩ := prep
  refine ⟨t,ht,fun n => ?_⟩
  have st := fixed_stable X Y K (fun i => (hx i).2) (fun i => (hy i).2)
  have g := repeat_block st (single_return_block step) n
  rw [one_mul] at g
  obtain ⟨Φ,e⟩ := exact_kron (exact_id (fun i => tensorPowerMat (X i) n)) p
  have h : Exact (fun i => tensorPowerMat (X i) (n+t))
      (fun i => tensorPowerMat (X i) n ⊗ₖ K i) := by
    refine ⟨relabel (splitWord I n t) (Equiv.refl _) Φ,fun i => ?_⟩
    dsimp only at e ⊢
    rw [tensor_split,relabel_apply,e]
    rfl
  exact exact_trans (exact_trans h g)
    (exact_drop (fun i => tensorPowerMat (Y i) n) K (fun i => (hk i).2))

theorem prepared_return_bound (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hk : ∀ i, IsQuantumState (K i))
    (prep : Prepared X K)
    (step : Exact (fun i => X i ⊗ₖ K i) (fun i => Y i ⊗ₖ K i))
    {u : ℝ} (hu : u ∈ upperBounds (blockSlopes (plainBlocks X Y))) : 1 ≤ u := by
  obtain ⟨t,ht,f⟩ := prepared_return_blocks hx hy hk prep step
  by_contra! lt
  obtain ⟨j,hj⟩ := exists_nat_gt (u*t/(1-u))
  have v := (div_lt_iff₀ (sub_pos.mpr lt)).mp hj
  have q : 0 < j+t := by omega
  have h : (j:ℝ)/(↑(j+t:ℕ):ℝ) ≤ u := hu ⟨j+t,j,q,f j,rfl⟩
  have w := (div_le_iff₀ (Nat.cast_pos.mpr q)).mp h
  rw [Nat.cast_add] at w
  linarith

end QuantumCommon
