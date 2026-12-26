import CommonReturn.Delivery

noncomputable section
namespace CommonReturn
open Real LatticeReturn AuxiliaryRadius QuantumCommon FlagCriteria.Radius Filter Topology
open Matrix BlockDiagMemory SymmetricReturn
open scoped Kronecker
variable {C D : Step} {J : ℝ}

def capped (C D : Step) (b : ℕ) (A : ℝ) (n : ℕ) : Prop :=
  ∃ (r : ℕ) (K : Register r), r ≤ b ∧ information K ≤ A * √(n:ℝ) ∧
    available C.diagonal D.diagonal 1 n K

theorem capped.increase {b t n : ℕ} {A B : ℝ} (g : capped C D b A n)
    (ht : b ≤ t) (hb : A ≤ B) : capped C D t B n := by
  obtain ⟨r,K,le,bd,ok⟩ := g
  exact ⟨r,K,le.trans ht,bd.trans (mul_le_mul_of_nonneg_right hb (sqrt_nonneg _)),ok⟩

theorem initial (h : Contact C D J) (hj : 0 < J) (N : ℕ) :
    ∃ (b : ℕ) (A : ℝ), ∀ n : ℕ, 0 < n → n ≤ N → capped C D b A n := by
  induction N with
  | zero => exact ⟨0,0,fun _ p q => False.elim (p.not_ge q)⟩
  | succ N ih =>
    obtain ⟨b,A,old⟩ := ih
    obtain ⟨r,K,hk,ok⟩ := deliver h hj (show N < N+1 by omega)
    refine ⟨max b r,max A (information K),fun n hn hN => ?_⟩
    rcases Nat.eq_or_lt_of_le hN with rfl|lt
    · have w : 1 ≤ √((N+1:ℕ):ℝ) := by
        have u := sqrt_le_sqrt (show (1:ℝ) ≤ ((N+1:ℕ):ℝ) by norm_cast)
        rwa [sqrt_one] at u
      exact ⟨r,K,le_max_right _ _,(le_mul_of_one_le_right (information_nonneg hk) w).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sqrt_nonneg _)),hk,ok⟩
    exact (old n hn (by omega)).increase (le_max_left _ _) (le_max_left _ _)

theorem uniform_cap (h : Contact C D J) (hj : 0 < J) :
    ∃ (b : ℕ) (A : ℝ), 0 < A ∧ ∀ n : ℕ, 0 < n → capped C D b A n := by
  obtain ⟨m,R,P,hr,hp,hb,cmp,_,_,_⟩ := finite_return h hj 1 Nat.zero_lt_one
  have event := (P.implement h cmp).and
    (P.reading_lt (fun i _ => hb i) (R/2+1) (by linarith))
  obtain ⟨N,hN⟩ := eventually_atTop.mp event
  obtain ⟨b,A,g⟩ := initial h hj N
  refine ⟨max b m,max A (R/2+1),lt_of_lt_of_le (by positivity) (le_max_right _ _),?_⟩
  intro n hn
  rcases le_total n N with small|large
  · exact (g n hn small).increase (le_max_left _ _) (le_max_left _ _)
  obtain ⟨ok,bd⟩ := hN n large
  exact ⟨m,P.aux n,le_max_right _ _,bd.le.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sqrt_nonneg _)),ok⟩

theorem uniform_delivery (h : Contact C D J) (hj : 0 < J) :
    ∃ (b : ℕ) (A : ℝ), 0 < A ∧ ∀ n : ℕ, 0 < n → ∃ (r : ℕ) (K : Register r),
      r ≤ b ∧ PairwiseAux K ∧ information K ≤ A * √(n:ℝ) ∧
      (∀ m, fixedBlocks C.diagonal D.diagonal K n m ↔ m < n) ∧
      ∀ {U : Type} [Fintype U] [DecidableEq U] (T : Fin 2 → Matrix U U ℂ),
        (∀ i, IsQuantumState (T i)) → (∀ i j, 0 < ((T i * T j).trace).re) →
        ∀ m, fixedBlocks (fun i => C.diagonal i ⊗ₖ T i)
          (fun i => D.diagonal i ⊗ₖ T i) K n m ↔ m < n := by
  obtain ⟨b,A,ha,g⟩ := uniform_cap h hj
  refine ⟨b,A,ha,fun n hn => ?_⟩
  obtain ⟨r,K,hr,bd,hk,ok⟩ := g n hn
  have st := fixed_stable C.diagonal D.diagonal K (fun i => (C.diagonal_state i).2)
    (fun i => (D.diagonal_state i).2)
  have small (m : ℕ) (hm : m < n) : fixedBlocks C.diagonal D.diagonal K n m :=
    st.down ok (by omega)
  refine ⟨r,K,hr,hk,bd,fun m => ⟨fun f => (optional_iff h hj hn m).mp ⟨r,K,hk,f⟩,small m⟩,?_⟩
  intro U _ _ T ht ho m
  exact ⟨joint_drop h ht ho hn hk,fun hm => fixed_tensor T (fun i => (ht i).2) hm.le (small m hm)⟩

end CommonReturn
