import LocalOutput
import ReturnRepresentatives
import QuantumCommon.SignedBound

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1500000

variable {ι I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

variable {X : ι → Sq I} {Y Z : ι → Sq J}

def pairedWords (J I : Type) (t k c : ℕ) :
    ((Fin (t*k) → J) × (Fin (t*c) → I)) ≃ (Fin t → (Fin k → J) × (Fin c → I)) where
  toFun z j := (flatWord J t k z.1 j,flatWord I t c z.2 j)
  invFun z := ((flatWord J t k).symm (fun j => (z j).1),(flatWord I t c).symm (fun j => (z j).2))
  left_inv z := by simp
  right_inv z := by simp

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem paired_words_power (A : Sq J) (B : Sq I) (t k c : ℕ) :
    tensorPowerMat A (t*k) ⊗ₖ tensorPowerMat B (t*c) =
    (tensorPowerMat (tensorPowerMat A k ⊗ₖ tensorPowerMat B c) t).submatrix
      (pairedWords J I t k c) (pairedWords J I t k c) := by
  rw [tensor_flatten A t k,tensor_flatten B t c]
  ext x y : 1
  simp only [pairedWords,submatrix_apply,kroneckerMap_apply,Equiv.coe_fn_mk,
    tensorPowerMat_apply,Finset.prod_mul_distrib]

theorem repair_many {c k : ℕ}
    (repair : Exact (fun i => tensorPowerMat (Z i) k ⊗ₖ tensorPowerMat (X i) c)
      (fun i => tensorPowerMat (Y i) k)) (t : ℕ) :
    Exact (fun i => tensorPowerMat (Z i) (t*k) ⊗ₖ tensorPowerMat (X i) (t*c))
      (fun i => tensorPowerMat (Y i) (t*k)) := by
  obtain ⟨F,hF⟩ := exact_power repair t
  refine ⟨relabel (pairedWords J I t k c) (flatWord J t k) F,fun i => ?_⟩
  dsimp only at hF ⊢
  rw [paired_words_power,relabel_apply,hF,tensor_flatten]

theorem corrected_block {c k m : ℕ}
    (repair : Exact (fun i => tensorPowerMat (Z i) k ⊗ₖ tensorPowerMat (X i) c)
      (fun i => tensorPowerMat (Y i) k))
    (p : ∀ n, plainBlocks X Z (n+m) n) (t : ℕ) :
    plainBlocks X Y (t*k+m+t*c) (t*k) := by
  apply exact_trans _ (repair_many repair t)
  obtain ⟨F,hF⟩ := exact_kron (p (t*k)) (exact_id (fun i => tensorPowerMat (X i) (t*c)))
  refine ⟨relabel (splitWord I (t*k+m) (t*c)) (Equiv.refl _) F,fun i => ?_⟩
  dsimp only at hF ⊢
  rw [tensor_split,relabel_apply,hF]
  rfl

def AtLeastOne (X : ι → Sq I) (Y : ι → Sq J) : Prop :=
  ∀ u ∈ upperBounds (blockSlopes (plainBlocks X Y)), 1 ≤ u

def FixedOverhead (X : ι → Sq I) (Z : ι → Sq J) : Prop :=
  ∃ m : ℕ, ∀ n : ℕ, plainBlocks X Z (n+m) n

theorem corrected_threshold {c : ℕ}
    (p : ∀ k : ℕ, ∃ m : ℕ, ∀ t : ℕ, plainBlocks X Y (t*k+m+t*c) (t*k)) :
    AtLeastOne X Y := by
  intro u hu
  by_contra! h
  obtain ⟨k,hk⟩ := exists_nat_gt (max 0 (u*c/(1-u)))
  obtain ⟨pk,hk'⟩ := max_lt_iff.mp hk
  have h1 : u*((k:ℝ)+c) < k := by
    linarith [(div_lt_iff₀ (sub_pos.mpr h)).mp hk']
  obtain ⟨m,hm⟩ := p k
  obtain ⟨t,ht⟩ := exists_nat_gt (max 0 (u*m/((k:ℝ)-u*(k+c))))
  obtain ⟨pt,ht'⟩ := max_lt_iff.mp ht
  have hp : 0 < t*k+m+t*c := by
    have tk : 0 < t*k := by exact_mod_cast mul_pos pt pk
    omega
  have q := (div_le_iff₀ (Nat.cast_pos.mpr hp : (0:ℝ) < _)).mp
    (hu ⟨_,_,hp,hm t,rfl⟩)
  push_cast at q
  linarith [(div_lt_iff₀ (sub_pos.mpr h1)).mp ht']

theorem overhead_limit_injective [Fintype ι] [Nonempty ι] [Nonempty J]
    {α : Type} {l : Filter α} [l.NeBot] {Z : α → ι → Sq J}
    (hx : ∀ i, IsQuantumState (X i)) (hi : Function.Injective X)
    (hy : ∀ i, IsFaithfulState (Y i)) (hz : ∀ᶠ x in l, ∀ i, IsQuantumState (Z x i))
    (hc : ∀ i, Tendsto (fun x => Z x i) l (𝓝 (Y i)))
    (hp : ∀ᶠ x in l, FixedOverhead X (Z x)) : AtLeastOne X Y := by
  obtain ⟨c,h⟩ := fixed_extra hx hi hy hz hc
  apply corrected_threshold (c := c)
  intro k
  obtain ⟨x,hx',m,q⟩ := ((h k).and hp).exists
  exact ⟨m,corrected_block hx' q⟩

theorem overhead_limit [Fintype ι] [Nonempty ι] [Nonempty J]
    {α : Type} {l : Filter α} [l.NeBot] {Z : α → ι → Sq J}
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsFaithfulState (Y i))
    (hz : ∀ᶠ x in l, ∀ i, IsQuantumState (Z x i))
    (hc : ∀ i, Tendsto (fun x => Z x i) l (𝓝 (Y i)))
    (hp : ∀ᶠ x in l, FixedOverhead X (Z x)) : AtLeastOne X Y := by
  classical
  have eq (i j : ι) (h : X i = X j) : Y i = Y j := by
    have ha : (fun x => Z x i) =ᶠ[l] (fun x => Z x j) := by
      filter_upwards [hz,hp] with x hx' p
      obtain ⟨m,q⟩ := p
      exact plain_identical hx hx' one_pos (q 1) h
    exact tendsto_nhds_unique ((hc i).congr' ha) (hc j)
  let e : Set.range X → ι := fun t => Classical.choose t.property
  have he (t : Set.range X) : X (e t) = t.val := Classical.choose_spec t.property
  have hi : Function.Injective (fun t => X (e t)) := by
    intro a b h
    exact Subtype.ext ((he a).symm.trans (h.trans (he b)))
  have hp' : ∀ᶠ x in l, FixedOverhead (fun t => X (e t)) (fun t => Z x (e t)) := by
    filter_upwards [hp] with x p
    obtain ⟨m,q⟩ := p
    refine ⟨m,fun n => ?_⟩
    obtain ⟨F,hF⟩ := q n
    exact ⟨F,fun t => hF (e t)⟩
  have hr := overhead_limit_injective (fun i => hx (e i)) hi (fun i => hy (e i))
    (hz.mono (fun _ h t => h (e t))) (fun i => hc (e i)) hp'
  intro u hu
  apply hr u
  rintro v ⟨n,m,hn,⟨F,hF⟩,rfl⟩
  refine hu ⟨n,m,hn,⟨F,?_⟩,rfl⟩
  intro i
  let t : Set.range X := ⟨X i,i,rfl⟩
  have hxi : X (e t) = X i := he t
  have hh : F.apply (tensorPowerMat (X (e t)) n) = tensorPowerMat (Y (e t)) m := hF t
  rwa [eq _ _ hxi,hxi] at hh

theorem overhead_of_equal (hy : ∀ i, IsQuantumState (Y i))
    (h : ∀ᶠ n in atTop, plainBlocks X Y n n) : FixedOverhead X Y := by
  obtain ⟨m,q⟩ := eventually_atTop.mp h
  exact ⟨m,fun n => exact_trans (q (n+m) (by omega)) (discard_power Y (fun i => (hy i).2)
    (by omega))⟩

def StrictGain (X : ι → Sq I) (Y : ι → Sq J) : Prop :=
  ∃ n m : ℕ, 0 < n ∧ n < m ∧ plainBlocks X Y n m

theorem gain_compose (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hz : ∀ i, IsQuantumState (Z i)) (h : AtLeastOne X Y) (p : StrictGain Y Z) :
    StrictGain X Z := by
  obtain ⟨n,m,hn,hm,step⟩ := p
  have pm : 0 < m := hn.trans hm
  have hnm : (n:ℝ)/m < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hm)
  have q : ¬ ((n:ℝ)/m ∈ upperBounds (blockSlopes (plainBlocks X Y))) :=
    fun r => hnm.not_ge (h _ r)
  unfold upperBounds at q
  simp only [Set.mem_ofPred_eq,not_forall,not_le] at q
  obtain ⟨_,⟨a,d,ha,first,rfl⟩,lt⟩ := q
  have l : a*n < m*d := by
    rw [mul_comm a,mul_comm m]
    exact_mod_cast (div_lt_div_iff₀ (by positivity) (by positivity)).mp lt
  have f := repeat_block (plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2)) first n
  have g := repeat_block (plain_stable Y Z (fun i => (hy i).2) (fun i => (hz i).2)) step d
  rw [Nat.mul_comm n d] at g
  exact ⟨a*n,m*d,mul_pos ha hn,l,exact_trans f g⟩

end QuantumCommon
