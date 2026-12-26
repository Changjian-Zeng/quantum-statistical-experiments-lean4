import DirectionalReturn.ClassicalBound
import DirectionalReturn.Direction

noncomputable section
namespace DirectionalReturn
open Real Matrix SpectralReturn QuantumCommon FlagCriteria.Radius LatticeReturn BlockDiagMemory
open Filter Topology
set_option maxHeartbeats 1600000

variable {C D : Step} {J q : ℝ}

def sharp (C D : Step) (k e : ℕ) (q : ℝ) :=
  let X := attach C e q
  let Y := attach D e q
  (∀ᶠ n : ℕ in atTop, ∀ m, plainBlocks X Y n m ↔ m ≤ n-k) ∧
    controlled X Y k ∧
    (∀ r : ℕ, ∀ K : Register r, PairwiseAux K →
      ∀ᶠ n : ℕ in atTop, ∀ m, fixedBlocks X Y K n m ↔ m ≤ n-k)

theorem sharp_one (h : Contact C D J) (hj : 0 < J)
    (level : log (√(D.variance 0 / C.variance 0)) = J*((1:ℝ)-1/2)) (e : ℕ) (q : ℝ) :
    sharp C D 1 e q := by
  have u : controlled (attach C e q) (attach D e q) 1 := by
    intro L
    filter_upwards [first_plain h hj level,eventually_gt_atTop 0] with n hn hp
    intro r K hk _ m
    constructor
    · intro g
      have le := CommonReturn.joint_drop h (row_state e q) (row_positive e q) hp hk g
      omega
    intro hm
    have st := plain_stable C.diagonal D.diagonal (fun i => (C.diagonal_state i).2)
      (fun i => (D.diagonal_state i).2)
    exact exact_kron (CommonReturn.parallel_plain (row_state e q) (by omega) (st.down hn hm))
      (exact_id K)
  exact ⟨u.ordinary,u,fun _ _ hk => u.fixed hk⟩

def exactFamily (C D : Step) (J : ℝ) (k e M : ℕ) :=
  let q := 1/(M:ℝ)
  let X := attach C e q
  let Y := attach D e q
  0 < M ∧
  (∀ i, IsFaithfulState (X i) ∧ IsFaithfulState (Y i)) ∧
  ¬Commute (X 0) (X 1) ∧ ¬Commute (Y 0) (Y 1) ∧
  eventualRates (plainBlocks X Y) = Set.Ico 0 1 ∧
  reverseBound X Y ∧ sharp C D k e q ∧
  (∀ n : ℕ, 0 < n → ∀ m : ℕ,
    (∃ r : ℕ, ∃ K : Register r, PairwiseAux K ∧ fixedBlocks X Y K n m) ↔ m < n) ∧
  (2 ≤ k → Conclusions C D J k e M)

def simultaneous (C D : Step) : Prop :=
  ∃ (b : ℕ) (A : ℝ), 0 < A ∧ ∀ n : ℕ, 0 < n →
    ∃ (r : ℕ) (w : Fin 2 → Fin r → ℝ), r ≤ b ∧ positiveRows w ∧
      information (classicalRegister w) ≤ A*√(n:ℝ) ∧
      ∀ (e : ℕ) (q : ℝ) (m : ℕ),
        fixedBlocks (attach C e q) (attach D e q) (classicalRegister w) n m ↔ m < n

theorem simultaneous_rows (h : Contact C D J) (hj : 0 < J) : simultaneous C D := by
  obtain ⟨b,A,ha,g⟩ := uniform_rows h hj
  refine ⟨b,A,ha,fun n hn => ?_⟩
  obtain ⟨r,w,le,hw,bd,ok⟩ := g n hn
  refine ⟨r,w,le,hw,bd,fun e q m =>
    ⟨CommonReturn.joint_drop h (row_state e q) (row_positive e q) hn (classical_pair hw),?_⟩⟩
  intro hm
  have st := fixed_stable C.diagonal D.diagonal (classicalRegister w)
    (fun i => (C.diagonal_state i).2) (fun i => (D.diagonal_state i).2)
  exact fixed_tensor (rows e q) (fun i => (row_state e q i).2) hm.le (st.down ok (by omega))

theorem full_family (h : Contact C D J) (hj : 0 < J) (hs : J ≤ 1/10)
    (k : ℕ) (hk : 1 ≤ k)
    (level : log (√(D.variance 0 / C.variance 0)) = J*((k:ℝ)-1/2)) (e : ℕ) :
    ∀ᶠ M : ℕ in atTop, exactFamily C D J k e M := by
  have aux : ∀ᶠ M : ℕ in atTop, 2 ≤ k → Conclusions C D J k e M := by
    by_cases g : 2 ≤ k
    · exact (conclusion h hj hs k g level e).mono (fun _ w _ => w)
    exact Eventually.of_forall fun _ z => False.elim (g z)
  filter_upwards [aux,eventually_gt_atTop 0] with M g hp
  let s := 1/(M:ℝ)
  have pos : 0 < s := by unfold s; positivity
  refine ⟨hp,fun i => ⟨full C e s i,full D e s i⟩,noncommuting C e pos,noncommuting D e pos,
    (CommonReturn.joint_rates h hj (row_state e s) (row_positive e s)).1,
    backward h e s,?_,fun _ hn => CommonReturn.joint_iff h hj (row_state e s)
      (row_positive e s) hn,g⟩
  rcases eq_or_lt_of_le hk with he|ht
  · subst k
    exact sharp_one h hj level e s
  obtain ⟨_,_,_,_,_,_,_,_,_,_,bd,_⟩ := g ht
  exact ⟨bd.1,bd.2.1,bd.2.2.1⟩

theorem all_integers (k : ℕ) (hk : 1 ≤ k) :
    ∃ (B : ℕ) (a : ℝ) (hb : 1 < (B:ℝ)) (ha : 0 < a) (ha' : a < 1),
      let C := Family.spread B a hb ha ha'
      Contact C Family.base Family.cost ∧ C.variance 0 = Family.target k ∧
      simultaneous C Family.base ∧
      ∀ E : ℕ, 0 < E → Fintype.card (Space (E-1)) = 2^E ∧
        ∀ᶠ M : ℕ in atTop, exactFamily C Family.base Family.cost k (E-1) M := by
  obtain ⟨B,a,hb,ha,ha',c,hu⟩ := positive_contact k hk
  let C := Family.spread B a hb ha ha'
  have level : log (√(Family.base.variance 0 / C.variance 0)) = Family.cost*((k:ℝ)-1/2) := by
    rw [Family.base_var,show C.variance 0 = Family.target k from hu,Family.target_eq]
  refine ⟨B,a,hb,ha,ha',c,hu,simultaneous_rows c Family.cost_pos,fun E he =>
    ⟨?_,full_family c Family.cost_pos Family.cost_small k hk level _⟩⟩
  rw [space_card,Nat.sub_add_cancel he]

end DirectionalReturn
