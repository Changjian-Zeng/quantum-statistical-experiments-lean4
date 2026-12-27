import JointReach
import CriticalBlockStructure
import FcbMEstimate

namespace FixedCatalystBridge
open Matrix BlockDiagMemory CriticalBlockStructure LieMemory
open QuantumCommon hiding copies
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

variable {h d f b p q e n m k l : ℕ} {X : Fin h → Space d} {Y : Fin h → Space f}
  {Z : Fin h → Space k} {T : Fin h → Space l} {A : Fin h → Space b} {a : Fin h}

theorem cross_postprocess {u : ℕ} {aux : Bool} (hy : ∀ i, IsQuantumState (Y i))
    (hx : ∀ i, IsQuantumState (X i)) (R : plainBlocks Y X p q)
    (w : Cross aux X Y n m u) : Feasible aux X n (q*(m/p)) u := by
  have G := discard_power Y (fun i => (hy i).2) (Nat.mul_div_le m p)
  have H := repeat_block (plain_stable Y X (fun i => (hy i).2) (fun i => (hx i).2)) R (m/p)
  have K : Exact (copies Y m) (copies X (q*(m/p))) := exact_trans G H
  refine ⟨w.1,?_⟩
  rcases w.2 with W | ⟨ha,c,B,hB,W⟩
  · exact Or.inl (chain W K)
  exact Or.inr ⟨ha,c,B,hB,chain W (exact_kron K (exact_id B))⟩

theorem plain_optimal (hx : ∀ i, IsQuantumState (X i)) (lo : m ≤ n) :
    0 < cost false X n m ∧ RankExact (cost false X n m) (copies X n) (copies X m) := by
  obtain ⟨Φ,hΦ⟩ := discard_power X (fun i => (hx i).2) lo
  have ok : ∃ j, Feasible false X n m j :=
    ⟨Fintype.card (LieMemory.Word d m)+1,Nat.succ_pos _,
      Or.inl ⟨Φ,fun _ => (rank_le_card_height _).trans (Nat.le_succ _),hΦ⟩⟩
  have w : Feasible false X n m (cost false X n m) :=
    Nat.sInf_mem (s := {j | Feasible false X n m j}) ok
  exact ⟨w.1,w.2.resolve_right (fun a => Bool.false_ne_true a.1)⟩

theorem register_delivery (hx : ∀ i, IsQuantumState (X i)) (hp : 0 < p) (hb : 0 < b)
    (F : ∀ n m, q*m ≤ p*n → fixedBlocks X Y A n m) (lo : q*m ≤ p*n) :
    WithRegister X Y A n m (b * cost false X n ((q*m) ⌈/⌉ p)) := by
  obtain ⟨ht,hl,_⟩ := memory_ceiling hp lo
  obtain ⟨hu,U⟩ := plain_optimal hx ht
  have idR : RankExact b A A := by
    refine ⟨CPTPMap.id _,fun j => (rank_le_card_height _).trans_eq (Fintype.card_fin _),?_⟩
    exact fun _ => CPTPMap.id_apply _
  rw [mul_comm b]
  exact ⟨Nat.mul_pos hu hb,chain (parallel_tensor U idR) (F _ _ hl)⟩

def RankComparison (X : Fin h → Space d) (Y : Fin h → Space f) (A : Fin h → Space b)
    (p q : ℕ) : Prop :=
  ∀ n m : ℕ, q*m ≤ p*n →
    Cross true X Y n m (leastRank (Cross true X Y) n m) ∧
    WithRegister X Y A n m (leastRank (WithRegister X Y A) n m) ∧
    cost true X n (q*(m/p)) ≤ leastRank (Cross true X Y) n m ∧
    leastRank (Cross true X Y) n m ≤ leastRank (WithRegister X Y A) n m ∧
    leastRank (WithRegister X Y A) n m ≤ b * cost false X n ((q*m) ⌈/⌉ p)

theorem rank_comparison (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hp : 0 < p) (hb : 0 < b) (ha : Admissible A)
    (F : ∀ n m, q*m ≤ p*n → fixedBlocks X Y A n m) (R : plainBlocks Y X p q) :
    RankComparison X Y A p q := by
  intro n m lo
  have W := register_delivery hx hp hb F lo
  have U : WithRegister X Y A n m (leastRank (WithRegister X Y A) n m) :=
    Nat.sInf_mem (s := {j | WithRegister X Y A n m j}) ⟨_,W⟩
  have C : Cross true X Y n m (leastRank (WithRegister X Y A) n m) :=
    ⟨U.1,Or.inr ⟨rfl,b,A,ha,U.2⟩⟩
  have V : Cross true X Y n m (leastRank (Cross true X Y) n m) :=
    Nat.sInf_mem (s := {j | Cross true X Y n m j}) ⟨_,C⟩
  exact ⟨V,U,cost_le (cross_postprocess hy hx R V),Nat.sInf_le C,Nat.sInf_le W⟩

def RankGrowth (X : Fin h → Space d) (Y : Fin h → Space f) (A : Fin h → Space b)
    (p q e : ℕ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n m : ℕ, q*m ≤ p*n →
    c * (max 1 ((m:ℝ) / (((p*n-q*m:ℕ):ℝ)+1)^3))^e ≤ (leastRank (Cross true X Y) n m:ℝ) ∧
    leastRank (Cross true X Y) n m ≤ leastRank (WithRegister X Y A) n m ∧
    (leastRank (WithRegister X Y A) n m:ℝ) ≤ C * ((m:ℝ)+1)^e

theorem rank_growth (hp : 0 < p) (hq : 0 < q) (hb : 0 < b)
    (U : ∀ aux, Uniform X aux e) (W : RankComparison X Y A p q) :
    RankGrowth X Y A p q e := by
  obtain ⟨c,_,hc,_,hl⟩ := U true
  obtain ⟨_,C,_,hC,hu⟩ := U false
  refine ⟨c / ((p:ℝ)*(((q:ℝ)+1)^3+1))^e,b*C*((q:ℝ)+1)^e,
    by positivity,by positivity,fun n m lo => ?_⟩
  obtain ⟨_,_,h₁,h₂,h₃⟩ := W n m lo
  obtain ⟨le,hd⟩ := loss_after_reverse hp lo (D := p*n-q*m) (by omega)
  have ht := (memory_ceiling hp lo).1
  exact ⟨(memory_lower_scale hc hp hq hd (hl n _ le).1).trans (Nat.cast_le.mpr h₁),
    h₂,(Nat.cast_le.mpr h₃).trans (memory_upper_scale hC hp lo (hu n _ ht).2)⟩

def RankWindow (X : Fin h → Space d) (Y : Fin h → Space f) (A : Fin h → Space b)
    (p q e : ℕ) : Prop :=
  ∀ D : ℕ, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ n m : ℕ, q*m ≤ p*n → p*n ≤ q*m+D →
      c * ((n:ℝ)+1)^e ≤ (leastRank (Cross true X Y) n m:ℝ) ∧
      leastRank (Cross true X Y) n m ≤ leastRank (WithRegister X Y A) n m ∧
      (leastRank (WithRegister X Y A) n m:ℝ) ≤ C * ((n:ℝ)+1)^e

theorem rank_window (hp : 0 < p) (hb : 0 < b)
    (U : ∀ aux, Uniform X aux e) (W : RankComparison X Y A p q) :
    RankWindow X Y A p q e := by
  intro D
  obtain ⟨c,_,hc,_,hl⟩ := bounded_loss (U true) (D+q)
  obtain ⟨_,C,_,hC,hu⟩ := U false
  refine ⟨c,b*C,hc,by positivity,fun n m lo hi => ?_⟩
  obtain ⟨_,_,h₁,h₂,h₃⟩ := W n m lo
  obtain ⟨le,hd⟩ := loss_after_reverse hp lo hi
  have ht := (memory_ceiling hp lo).1
  refine ⟨(hl n _ le hd).1.trans (Nat.cast_le.mpr h₁),h₂,(Nat.cast_le.mpr h₃).trans ?_⟩
  rw [Nat.cast_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (hu n _ ht).2.trans
  gcongr

end FixedCatalystBridge
