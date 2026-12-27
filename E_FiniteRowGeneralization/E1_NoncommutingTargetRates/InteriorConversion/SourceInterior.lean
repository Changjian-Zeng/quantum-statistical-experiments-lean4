import LocalOutput
import RepeatedOutput
import NearbyLetters

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1300000

variable {ι I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : ι → Sq I} {Y : ι → Sq J}

theorem keep_suffix {n m c : ℕ} (h : plainBlocks X Y n m) :
    Exact (fun i => tensorPowerMat (X i) (n+c))
      (fun i => tensorPowerMat (Y i) m ⊗ₖ tensorPowerMat (X i) c) := by
  obtain ⟨Φ,f⟩ := exact_kron h (exact_id (fun i => tensorPowerMat (X i) c))
  refine ⟨relabel (splitWord I n c) (Equiv.refl _) Φ,fun i => ?_⟩
  dsimp only at f ⊢
  rw [tensor_split,relabel_apply,f]
  rfl

omit [Fintype I] [DecidableEq I] in
theorem power_limit {α : Type} {l : Filter α} {A : α → Sq I} {B : Sq I}
    (k : ℕ) (hc : Tendsto A l (𝓝 B)) :
    Tendsto (fun x => tensorPowerMat (A x) k) l (𝓝 (tensorPowerMat B k)) := by
  have h : Continuous (fun M : Sq I => tensorPowerMat M k) := by
    apply continuous_matrix
    intro i j
    simp only [tensorPowerMat_apply]
    fun_prop
  exact (h.tendsto _).comp hc

variable [Fintype ι] [Nonempty ι] [Nonempty J]
    {α : Type} {l : Filter α} {A : α → ι → Sq I}

/-- One overhead works for every block. Only the neighborhood depends on the lengths. -/
theorem stable_source_injective
    (hx : ∀ i, IsQuantumState (X i)) (hi : Function.Injective X)
    (hy : ∀ i, IsFaithfulState (Y i))
    (hs : ∀ᶠ x in l, ∀ i, IsQuantumState (A x i))
    (hc : ∀ i, Tendsto (fun x => A x i) l (𝓝 (X i))) :
    ∃ c : ℕ, ∀ n m : ℕ, plainBlocks X Y n m →
      ∀ᶠ x in l, plainBlocks (A x) Y (n+c) m := by
  classical
  let j := Classical.arbitrary ι
  obtain ⟨d,hd,T,⟨p,_,ht⟩,e⟩ := shifted_preparation hx hi hy (hy j).isQuantumState
  obtain ⟨q,_,hq⟩ := nearby_letters hx hi hs hc
  let c := max p q
  have ht' := prepared_pad hx ht (le_max_left p q)
  refine ⟨c,fun n m h => ?_⟩
  obtain ⟨a,ha,D,hD,f⟩ := interior_words (fun i => tensorPowerMat_isQuantumState (hx i) c)
    (fun i => (hy i).isQuantumState) (hy j).isQuantumState hd ht' e m
  apply recover_local ha (tensorPowerMat_posDef (hy j).1 m)
    (fun i => tensorPowerMat_isQuantumState (hy i).isQuantumState m)
    (exact_trans (keep_suffix h) hD) f
  · filter_upwards [hs] with x h' i
    exact tensorPowerMat_isQuantumState (h' i) _
  · filter_upwards [hs,hq] with x h' g
    exact prepared_pad h' g (le_trans (le_max_right p q) (Nat.le_add_left _ _))
  · exact fun i => power_limit _ (hc i)

/-- The source perturbation may retain repeated rows, with no condition on
other support relations. -/
theorem stable_source
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsFaithfulState (Y i))
    (hs : ∀ᶠ x in l, ∀ i, IsQuantumState (A x i))
    (hc : ∀ i, Tendsto (fun x => A x i) l (𝓝 (X i)))
    (he : ∀ᶠ x in l, ∀ i j, X i = X j → A x i = A x j) :
    ∃ c : ℕ, ∀ n m : ℕ, plainBlocks X Y n m →
      ∀ᶠ x in l, plainBlocks (A x) Y (n+c) m := by
  classical
  let e : Set.range X → ι := fun z => Classical.choose z.property
  have hE (z : Set.range X) : X (e z) = z.val := Classical.choose_spec z.property
  have hi : Function.Injective (fun z => X (e z)) := by
    intro i j h
    exact Subtype.ext ((hE i).symm.trans (h.trans (hE j)))
  obtain ⟨c,hc'⟩ := stable_source_injective (fun z => hx (e z)) hi (fun z => hy (e z))
    (A := fun x z => A x (e z)) (hs.mono fun _ h z => h (e z)) (fun z => hc (e z))
  refine ⟨c,fun n m h => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · filter_upwards [hs] with x h'
    exact exact_empty _ _ (fun i => (h' i).2) _
  have g : plainBlocks (fun z => X (e z)) (fun z => Y (e z)) n m := by
    obtain ⟨F,f⟩ := h
    exact ⟨F,fun z => f (e z)⟩
  filter_upwards [hc' n m g,he] with x r t
  obtain ⟨Φ,f⟩ := r
  refine ⟨Φ,fun i => ?_⟩
  let z : Set.range X := ⟨X i,i,rfl⟩
  have eq : X (e z) = X i := hE z
  have v : Φ.apply (tensorPowerMat (A x (e z)) (n+c)) = tensorPowerMat (Y (e z)) m := f z
  rwa [t _ _ eq,plain_identical hx (fun i => (hy i).isQuantumState) hm h eq] at v

theorem stable_source_slope
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsFaithfulState (Y i))
    (hs : ∀ᶠ x in l, ∀ i, IsQuantumState (A x i))
    (hc : ∀ i, Tendsto (fun x => A x i) l (𝓝 (X i)))
    (he : ∀ᶠ x in l, ∀ i j, X i = X j → A x i = A x j)
    (r : ℝ) (hr : 0 ≤ r) (hg : ∃ z ∈ blockSlopes (plainBlocks X Y), r < z) :
    ∃ a b : ℕ, 0 < a ∧ r < (b:ℝ)/a ∧ ∀ᶠ x in l, plainBlocks (A x) Y a b := by
  obtain ⟨c,f⟩ := stable_source hx hy hs hc he
  obtain ⟨_,⟨n,m,hn,g,rfl⟩,h⟩ := hg
  have t := (lt_div_iff₀ (Nat.cast_pos.mpr hn : (0:ℝ) < n)).mp h
  obtain ⟨k,hk⟩ := exists_nat_gt (r*c/((m:ℝ)-r*n))
  have dk := div_nonneg (mul_nonneg hr (Nat.cast_nonneg c)) (sub_pos.mpr t).le
  have pk : 0 < k := by exact_mod_cast dk.trans_lt hk
  have hv := (div_lt_iff₀ (sub_pos.mpr t)).mp hk
  have pa : 0 < k*n+c := Nat.add_pos_left (Nat.mul_pos pk hn) _
  have st := plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2)
  have b := repeat_block st g k
  simp only [Nat.mul_comm n k,Nat.mul_comm m k] at b
  refine ⟨k*n+c,k*m,pa,?_,f _ _ b⟩
  apply (lt_div_iff₀ (Nat.cast_pos.mpr pa : (0:ℝ) < _)).mpr
  push_cast
  linarith

end QuantumCommon
