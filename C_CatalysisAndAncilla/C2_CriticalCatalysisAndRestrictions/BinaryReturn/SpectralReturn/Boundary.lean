import SpectralReturn.Operational

noncomputable section
namespace SpectralReturn
open Real Matrix LatticeReturn QuantumCommon FlagCriteria.Radius BlockDiagMemory
open Filter Topology AuxiliaryRadius
open scoped Kronecker MatrixOrder ComplexOrder

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
variable {X : Fin 2 → Matrix I I ℂ} {Y : Fin 2 → Matrix O O ℂ} {k : ℕ} {A : ℝ}
variable {C D : Step} {J q : ℝ}

theorem lift_upper {d : ℕ} (h : classicalUpper C.diagonal D.diagonal d A) (e : ℕ) (q : ℝ) :
    classicalUpper (attach C e q) (attach D e q) d A := by
  intro b hb
  obtain ⟨r,g⟩ := h b hb
  refine ⟨r,?_⟩
  filter_upwards [g] with n hn
  obtain ⟨m,hm,w,hw,ok,le⟩ := hn
  exact ⟨m,hm,w,hw,fixed_tensor (rows e q) (fun i => (row_state e q i).2)
    (Nat.sub_le _ _) ok,le⟩

def Boundaries (X : Fin 2 → Matrix I I ℂ) (Y : Fin 2 → Matrix O O ℂ) (k : ℕ) : Prop :=
  (∀ᶠ n : ℕ in atTop, ∀ m, plainBlocks X Y n m ↔ m ≤ n-k) ∧
  controlled X Y k ∧
  (∀ r : ℕ, ∀ K : Register r, PairwiseAux K →
    ∀ᶠ n : ℕ in atTop, ∀ m, fixedBlocks X Y K n m ↔ m ≤ n-k) ∧
  (∀ᶠ n : ℕ in atTop, IsLeast {r : ℕ | ∃ K : Register r, available X Y (k-1) n K} 2) ∧
  (∀ n : ℕ, 0 < n → ∀ m : ℕ,
    (∃ r : ℕ, ∃ K : Register r, PairwiseAux K ∧ fixedBlocks X Y K n m) ↔ m < n) ∧
  (∃ (b : ℕ) (B : ℝ), 0 < B ∧ ∀ n : ℕ, 0 < n → ∃ (r : ℕ) (K : Register r),
    r ≤ b ∧ PairwiseAux K ∧ information K ≤ B * √(n:ℝ) ∧
    ∀ m, fixedBlocks X Y K n m ↔ m < n) ∧
  eventualRates (plainBlocks X Y) = Set.Ico 0 1 ∧
  (∀ r : ℕ, ∀ K : Register r, PairwiseAux K →
    eventualRates (fixedBlocks X Y K) = Set.Ico 0 1) ∧
  eventualRates (fun n m => ∃ r : ℕ, ∃ K : Register r,
    PairwiseAux K ∧ fixedBlocks X Y K n m) = Set.Ico 0 1

theorem boundaries (h : Contact C D J) (hj : 0 < J) (hs : J ≤ 1/10) (hk : 2 ≤ k)
    (level : log (√(D.variance 0 / C.variance 0)) = J*((k:ℝ)-1/2)) (e : ℕ)
    (low : Necessary (attach C e q) (attach D e q) (k-1) A) :
    Boundaries (attach C e q) (attach D e q) k ∧
    PairUpper (attach C e q) (attach D e q) (k-1) (radius (C.variance 0) (D.variance 0) J) := by
  have plain : ∀ᶠ n : ℕ in atTop, plainBlocks (attach C e q) (attach D e q) n (n-k) := by
    filter_upwards [SymmetricReturn.ordinary_cut h hj k hk level] with n g
    exact CommonReturn.parallel_plain (row_state e q) (Nat.sub_le _ _) g.1
  have ctrl := controlled_of_lower (fun i => (full C e q i).isQuantumState)
    (fun i => (full D e q i).isQuantumState) low.2.2.1 (half_pos low.1) plain
  have p := joint_upper h hj hs k hk level (rows e q) (fun i => (row_state e q i).2)
  refine ⟨⟨ctrl.ordinary,ctrl,fun _ _ hk => ctrl.fixed hk,ctrl.least hk p,
    fun _ hn => CommonReturn.joint_iff h hj (row_state e q) (row_positive e q) hn,?_,
    CommonReturn.joint_rates h hj (row_state e q) (row_positive e q)⟩,p⟩
  obtain ⟨b,B,hB,g⟩ := CommonReturn.uniform_delivery h hj
  refine ⟨b,B,hB,fun n hn => ?_⟩
  obtain ⟨r,K,le,hk,sm,_,z⟩ := g n hn
  exact ⟨r,K,le,hk,sm,z (rows e q) (row_state e q) (row_positive e q)⟩

end SpectralReturn
