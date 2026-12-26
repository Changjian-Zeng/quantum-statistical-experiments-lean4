import LimitNonnegative
import StrictClosure

noncomputable section
namespace ArcOrder
open Matrix QuantumCommon QCert BlockDiagMemory

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G} {J : Finset (Fin 2)}

theorem target_extend (hy : ∀ i, IsQuantumState (B i))
    {c : ℝ} (h : FcAt (fun _ => (1 : Sq Unit)) B J c) (m k : ℕ) :
    FcAt (fcBlock B m) (fcBlock B (m+k)) J (k*c) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero,zero_mul,Nat.add_zero]
    exact (fcZero (fcBlock_state hy m) (fcBlock_state hy m)).mpr (exact_id _)
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← Nat.add_assoc]
    exact fcAt_chain ih (fcSample_step hy h _)

theorem cost_necessary (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (feas : ∃ c, FcAt (fun _ => (1 : Sq Unit)) B J c) (f : FcAtLeastOne Z B) :
    fcLimit Z B J = 0 := by
  obtain ⟨c,hc⟩ := feas
  have a : Exact Z (fun _ => (1 : Sq Unit)) := by
    obtain ⟨T,ht⟩ := constant_state_channel I _ (fcSample_unit 0)
    exact ⟨T, fun i => by rw [ht,(hz i).2,one_smul]⟩
  have b : ∃ t, FcAt Z B J t := ⟨c,hc.1,fcFits_pre a hc.2⟩
  have nn := (fcLimit_spec hz hy b).2.1
  by_contra ne
  have d := lt_of_le_of_ne nn (Ne.symm ne)
  have r : (1 : ℝ) ∈ closure (blockSlopes (plainBlocks Z B)) :=
    (strict_closure hz hy zero_le_one).mp f
  have z : IsClosed {x : ℝ | fcLimit Z B J ≤ (1 - x) * c} :=
    isClosed_le continuous_const ((continuous_const.sub continuous_id).mul continuous_const)
  have w : blockSlopes (plainBlocks Z B) ⊆ {x : ℝ | fcLimit Z B J ≤ (1 - x) * c} := by
    rintro x ⟨n,m,hn,g,rfl⟩
    have le : m ≤ n := by
      by_contra! e
      have a' := (plain_stable Z B (fun i => (hz i).2) (fun i => (hy i).2)).down g e.le
      have h := (fcZero (J := J) (fcBlock_state hz n) (fcBlock_state hy n)).mpr a'
      exact d.not_ge (by simpa using fcLimit_le hz hy b hn h)
    have l := target_extend hy hc m (n-m)
    rw [Nat.add_sub_of_le le] at l
    have p : FcAt (fcBlock Z n) (fcBlock B n) J (↑(n-m)*c) :=
      ⟨l.1,fcFits_pre g l.2⟩
    refine (fcLimit_le hz hy b hn p).trans_eq ?_
    rw [Nat.cast_sub le]
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    field_simp
  have q : fcLimit Z B J ≤ (1 - 1) * c := closure_minimal w z r
  exact d.not_ge (by simpa using q)

theorem cost_one (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (t : LinearMap.range (B 1).mulVecLin ≤ LinearMap.range (B 0).mulVecLin)
    (f : FcAtLeastOne Z B) : fcLimit Z B {1} = 0 :=
  cost_necessary hz hy (fcAt_one_of_range fcSample_unit hy t) f

end ArcOrder
#print axioms ArcOrder.target_extend
#print axioms ArcOrder.cost_necessary
#print axioms ArcOrder.cost_one
