import CommonReturn.Uniform

noncomputable section
namespace CommonReturn
open Real LatticeReturn AuxiliaryRadius QuantumCommon FlagCriteria.Radius Filter Topology
open Matrix BlockDiagMemory SymmetricReturn
open scoped Kronecker
variable {C D : Step} {J : ℝ}

/-- A bounded loss gives every strict rate. The exclusion of equal lengths
also excludes the rate endpoint. -/
theorem rates {F : ℕ → ℕ → Prop} (drop : ∀ n m, 0 < n → F n m → m < n)
    (lower : ∃ d : ℕ, ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m ≤ n-d → F n m) :
    eventualRates F = Set.Ico 0 1 := by
  ext r
  constructor
  · rintro ⟨hr,N,hN⟩
    refine ⟨hr,?_⟩
    by_contra! bad
    have le := Nat.le_floor (le_mul_of_one_le_left (Nat.cast_nonneg (N+1 : ℕ) : (0:ℝ) ≤ _)
      bad)
    exact (drop (N+1) _ (by omega) (hN _ (by omega))).not_ge le
  rintro ⟨hr,lt⟩
  obtain ⟨d,g⟩ := lower
  refine ⟨hr,eventually_atTop.mp ?_⟩
  have top : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [g,top.eventually (eventually_ge_atTop (d/(1-r) : ℝ))] with n hn le
  apply hn
  have e := (div_le_iff₀ (sub_pos.mpr lt)).mp le
  have p : (⌊r*(n:ℝ)⌋₊:ℝ) + d ≤ (n:ℝ) := by
    linarith [Nat.floor_le (mul_nonneg hr (Nat.cast_nonneg n))]
  have q : ⌊r*(n:ℝ)⌋₊ + d ≤ n := by exact_mod_cast p
  omega

theorem singleton : ∃ K : Register 1, PairwiseAux K := by
  have w : positiveRows (fun _ : Fin 2 => fun _ : Fin 1 => (1:ℝ)) :=
    ⟨by decide,fun _ _ => one_pos,fun _ => by simp⟩
  exact ⟨_,classical_pair w⟩

variable {U : Type} [Fintype U] [DecidableEq U] {T : Fin 2 → Matrix U U ℂ}

theorem parallel_plain (ht : ∀ i, IsQuantumState (T i)) {n m : ℕ} (le : m ≤ n)
    (e : plainBlocks C.diagonal D.diagonal n m) :
    plainBlocks (fun i => C.diagonal i ⊗ₖ T i) (fun i => D.diagonal i ⊗ₖ T i) n m := by
  obtain ⟨K,hk⟩ := singleton
  have k : fixedBlocks C.diagonal D.diagonal K n m := exact_kron e (exact_id K)
  have a := fixed_tensor T (fun i => (ht i).2) le k
  have eq : n-(n-m) = m := by omega
  have f := unit_plain (X:=fun i => C.diagonal i ⊗ₖ T i)
    (Y:=fun i => D.diagonal i ⊗ₖ T i) (n:=n) (d:=n-m) (K:=K) ⟨hk,by rwa [eq]⟩
  rwa [eq] at f

theorem joint_rates (h : Contact C D J) (hj : 0 < J) (ht : ∀ i, IsQuantumState (T i))
    (ho : ∀ i j, 0 < ((T i * T j).trace).re) :
    let X := fun i => C.diagonal i ⊗ₖ T i
    let Y := fun i => D.diagonal i ⊗ₖ T i
    eventualRates (plainBlocks X Y) = Set.Ico 0 1 ∧
    (∀ r : ℕ, ∀ K : Register r, PairwiseAux K →
      eventualRates (fixedBlocks X Y K) = Set.Ico 0 1) ∧
    eventualRates (fun n m => ∃ (r : ℕ) (K : Register r), PairwiseAux K ∧ fixedBlocks X Y K n m)
      = Set.Ico 0 1 := by
  intro X Y
  obtain ⟨d,g⟩ := ordinary_loss h hj
  have st := plain_stable C.diagonal D.diagonal (fun i => (C.diagonal_state i).2)
    (fun i => (D.diagonal_state i).2)
  have lo : ∀ᶠ n in atTop, ∀ m, m ≤ n-d → plainBlocks X Y n m := by
    filter_upwards [g] with n hn
    exact fun m le => parallel_plain ht (le.trans (Nat.sub_le _ _)) (st.down hn le)
  obtain ⟨L,hl⟩ := singleton
  refine ⟨rates (fun _ _ hn f => joint_drop h ht ho hn hl (exact_kron f (exact_id L))) ⟨d,lo⟩,
    fun r K hk => rates (fun _ _ hn => joint_drop h ht ho hn hk) ⟨d,?_⟩,
    rates (fun _ _ hn => (joint_iff h hj ht ho hn _).mp) ⟨d,?_⟩⟩
  · filter_upwards [lo] with n hn
    exact fun m le => exact_kron (hn m le) (exact_id K)
  filter_upwards [lo] with n hn
  exact fun m le => ⟨1,L,hl,exact_kron (hn m le) (exact_id L)⟩

end CommonReturn
