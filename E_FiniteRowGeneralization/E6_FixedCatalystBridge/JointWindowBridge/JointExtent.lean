import JointParallel
import JointSeeds

noncomputable section
namespace LieMemory
open Matrix QuantumCommon BlockDiagMemory
open scoped Kronecker

variable {h d f b p q e : ℕ} {X : Fin h → Space d} {Y : Fin h → Space f}
    {A : Fin h → Space b} {P : ℕ → ℕ → ℕ → Prop}

/-- The rank includes the returned register. -/
def WithRegister (X : Fin h → Space d) (Y : Fin h → Space f)
    (A : Fin h → Space b) (n m k : ℕ) : Prop :=
  0 < k ∧ RankExact k (fun i => copies X n i ⊗ₖ A i) (fun i => copies Y m i ⊗ₖ A i)

def leastRank (P : ℕ → ℕ → ℕ → Prop) (n m : ℕ) : ℕ := sInf {k | P n m k}

def LineTail (P : ℕ → ℕ → ℕ → Prop) (p q : ℕ) : Prop :=
  ∀ t : ℕ, (∃ n m k, p*n = q*m+t ∧ P n m k) →
    ∃ n₀ m₀ k₀, p*n₀ = q*m₀+t ∧ P n₀ m₀ k₀ ∧
      (∀ L, ∃ j, P (n₀+q*L) (m₀+p*L) j) ∧
      ∀ n m, p*n = q*m+t → ((∃ k, P n m k) ↔ n₀ ≤ n)

def WindowOrder (P : ℕ → ℕ → ℕ → Prop) (p q e : ℕ) : Prop :=
  LineTail P p q ∧ ∀ D : ℕ, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ n m : ℕ, q*m ≤ p*n → p*n ≤ q*m+D → (∃ k, P n m k) →
      P n m (leastRank P n m) ∧
      c * ((n:ℝ)+1)^e ≤ (leastRank P n m : ℝ) ∧
      (leastRank P n m : ℝ) ≤ C * ((n:ℝ)+1)^e

def PlainBlocks (X : Fin h → Space d) (Y : Fin h → Space f) (p q e : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, ∃ k : ℕ, 0 < k ∧
    RankExact k (copies X (q*L)) (copies Y (p*L)) ∧ (k:ℝ) ≤ C * (((q*L:ℕ):ℝ)+1)^e

theorem compress_blocks (hx : ∀ i, IsFaithfulState (X i)) (u : Uniform X false e)
    (F : Exact (copies X q) (copies Y p)) : PlainBlocks X Y p q e := by
  obtain ⟨_,C,_,hc,hcst⟩ := u
  refine ⟨C,hc,fun L => ?_⟩
  obtain ⟨pos,H⟩ := optimal false hx (le_refl (q*L))
  rcases H with H|⟨bad,_⟩
  · exact ⟨_,pos,chain H (repeat_exact hx F L),(hcst _ _ le_rfl).2⟩
  contradiction

def Appendable (P : ℕ → ℕ → ℕ → Prop) (X : Fin h → Space d) (Y : Fin h → Space f) : Prop :=
  ∀ {n m k t u l}, P n m k → RankExact l (copies X t) (copies Y u) → 0 < l →
    P (n+t) (m+u) (k*l)

theorem cross_appendable (X : Fin h → Space d) (Y : Fin h → Space f) (aux : Bool) :
    Appendable (Cross aux X Y) X Y := fun F G hl => cross_append F G hl

theorem register_appendable (X : Fin h → Space d) (Y : Fin h → Space f) (A : Fin h → Space b) :
    Appendable (WithRegister X Y A) X Y :=
  fun F G hl => ⟨Nat.mul_pos F.1 hl,parallel_aux F.2 G⟩

theorem forward_order (hp : 0 < p) (hq : 0 < q) (hc : Nat.Coprime p q)
    (blocks : PlainBlocks X Y p q e) (par : Appendable P X Y) :
    LineTail P p q ∧ ∀ D : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ n m : ℕ, q*m ≤ p*n → p*n ≤ q*m+D → (∃ k, P n m k) →
        (leastRank P n m : ℝ) ≤ C * ((n:ℝ)+1)^e := by
  obtain ⟨B,hB,block⟩ := blocks
  constructor
  · intro t live
    apply line_reachable P hp hq hc t live
    intro n m k F
    obtain ⟨l,hl,G,_⟩ := block 1
    rw [Nat.mul_one,Nat.mul_one] at G
    exact ⟨_,par F G hl⟩
  intro D
  obtain ⟨M,pos,seed⟩ := bounded_seeds P hp hq hc D
  refine ⟨M*B,by positivity,fun n m lo hi ok => ?_⟩
  obtain ⟨a,b,k,L,F,le,rfl,rfl⟩ := seed n m lo hi ok
  obtain ⟨l,hl,G,est⟩ := block L
  have small : leastRank P (a+q*L) (b+p*L) ≤ k*l := Nat.sInf_le (par F G hl)
  calc
    _ ≤ ((k*l:ℕ):ℝ) := Nat.cast_le.mpr small
    _ = (k:ℝ)*l := by rw [Nat.cast_mul]
    _ ≤ (M:ℝ)*(B*(((q*L:ℕ):ℝ)+1)^e) :=
      mul_le_mul (Nat.cast_le.mpr le) est (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      gcongr
      exact Nat.le_add_left _ _

theorem window_order (hp : 0 < p) (hq : 0 < q) (hc : Nat.Coprime p q)
    (blocks : PlainBlocks X Y p q e) (par : Appendable P X Y)
    (low : ∀ D : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ n m k : ℕ, q*m ≤ p*n → p*n ≤ q*m+D →
      P n m k → c * ((n:ℝ)+1)^e ≤ k) : WindowOrder P p q e := by
  obtain ⟨tail,up⟩ := forward_order (P := P) hp hq hc blocks @par
  refine ⟨tail,fun D => ?_⟩
  obtain ⟨c,hc',lo⟩ := low D
  obtain ⟨C,hC,hi⟩ := up D
  refine ⟨c,C,hc',hC,fun n m l r ok => ?_⟩
  have opt : P n m (leastRank P n m) := Nat.sInf_mem (s := {k | P n m k}) ok
  exact ⟨opt,lo n m _ l r opt,hi n m l r ok⟩

end LieMemory