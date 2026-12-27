import JointWindow
import FcbMSlope
import FcbMMinimum
import FcbMTransfer

namespace FixedCatalystBridge
open Matrix BlockDiagMemory CriticalBlockStructure
open QuantumCommon hiding copies
open LieMemory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

variable {h d f b p q e n m k l : ℕ} {X : Fin h → Space d} {Y : Fin h → Space f}
  {Z : Fin h → Space k} {T : Fin h → Space l} {A : Fin h → Space b} {a : Fin h}

def MemoryDirection (X : Fin h → Space d) (Y : Fin h → Space f)
    (A : Fin h → Space b) (p q e : ℕ) : Prop :=
  plainBlocks X Y q p ∧ CrossBound X Y p q ∧
  (∀ n m, fixedBlocks X Y A n m ↔ q*m ≤ p*n) ∧
  CatalystCenterPetz.asymptoticRateOf (plainBlocks X Y) = ENNReal.ofReal ((p:ℝ)/q) ∧
  CatalystCenterPetz.asymptoticRateOf (fixedBlocks X Y A) = ENNReal.ofReal ((p:ℝ)/q) ∧
  RankComparison X Y A p q ∧ RankGrowth X Y A p q e ∧ RankWindow X Y A p q e

theorem memory_direction (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hp : 0 < p) (hq : 0 < q) (hb : 0 < b) (ha : Admissible A)
    (F : plainBlocks X Y q p) (R : plainBlocks Y X p q)
    (B : CrossBound X Y p q) (U : ∀ aux, Uniform X aux e)
    (H : ∀ n m, q*m ≤ p*n → fixedBlocks X Y A n m) :
    MemoryDirection X Y A p q e := by
  have W := rank_comparison hx hy hp hb ha H R
  have iffB := reversible_iff ha B H
  refine ⟨F,B,iffB,reversible_rate hx hy hp hq F B,?_,W,rank_growth hp hq hb U W,
    rank_window hp hb U W⟩
  apply peak_rate (fixed_stable X Y A (fun i => (hx i).2) (fun i => (hy i).2))
  exact ⟨hq,hp,H _ _ (mul_comm _ _).le,fun n m => (iffB n m).mp⟩

theorem exact_window (H : MemoryDirection X Y A p q e) (n m : ℕ) :
    ((∃ j, Cross true X Y n m j) ↔ q*m ≤ p*n) ∧
    ((∃ j, WithRegister X Y A n m j) ↔ q*m ≤ p*n) := by
  obtain ⟨_,B,F,_,_,W,_⟩ := H
  refine ⟨⟨?_,fun h => ⟨_,(W n m h).1⟩⟩,⟨?_,fun h => ⟨_,(W n m h).2.1⟩⟩⟩
  · rintro ⟨_,w⟩
    exact B w
  · rintro ⟨_,_,Φ,_,hΦ⟩
    exact (F n m).mp ⟨Φ,hΦ⟩

def MemoryBridge (X : Fin h → Space d) (Y : Fin h → Space f) (a : Fin h) (r : ℝ) : Prop :=
  ∃ (k l : ℕ) (Z : Fin h → Space k) (T : Fin h → Space l) (p q b : ℕ)
      (A : Fin h → Space b),
    k = (X a).rank ∧ l = (Y a).rank ∧
    (∀ i, IsFaithfulState (Z i)) ∧ (∀ i, IsFaithfulState (T i)) ∧
    Exact X Z ∧ Exact Z X ∧ Exact Y T ∧ Exact T Y ∧
    0 < p ∧ 0 < q ∧ p.Coprime q ∧ p < k ∧ q < l ∧ r = (p:ℝ)/q ∧
    (∀ i j, exponent Z i = exponent T j) ∧
    0 < b ∧ b = ∑ j : Fin q, k^j.val * l^(((q-1)*p)/q-(j.val*p)/q) ∧
    (∀ i, IsFaithfulState (A i)) ∧ SharedSupport A a ∧ Admissible A ∧
    2*q-1 < 2*l ∧ Exact (copies X (2*q-1)) A ∧ Exact (copies Y (2*p)) A ∧
    MemoryDirection X Y A p q (exponent Z a) ∧ MemoryDirection Y X A q p (exponent T a)

theorem memory_bridge_of_blocks {r : ℝ} (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (diff : ∃ i j, X i ≠ X j)
    (hk : k = (X a).rank) (hl : l = (Y a).rank)
    (hz : ∀ i, IsFaithfulState (Z i)) (ht : ∀ i, IsFaithfulState (T i))
    (xz : Exact X Z) (zx : Exact Z X) (yt : Exact Y T) (ty : Exact T Y)
    (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (hpk : p ≤ k-1) (hql : q ≤ l-1) (hr : r = (p:ℝ)/q)
    (F : Exact (copies X q) (copies Y p)) (R : Exact (copies Y p) (copies X q))
    (eq : ∀ i j, exponent Z i = exponent T j)
    (W : BridgeConstruction Z T k l p q) : MemoryBridge X Y a r := by
  obtain ⟨b,A,ha,hb,hxA,H,K⟩ := transfer_construction xz zx ty yt W
  obtain ⟨B,C⟩ := reversible_bound hz ht zx xz ty yt diff a hp hq
    (exchange_transfer zx yt F) (exchange_transfer ty xz R)
  have hb' : 0 < b := Nat.pos_of_ne_zero (joint_dimension (ha a)).out
  have had := faithful_admissible a ha
  refine ⟨k,l,Z,T,p,q,b,A,hk,hl,hz,ht,xz,zx,yt,ty,hp,hq,hc,by omega,by omega,hr,
    eq,hb',hb,ha,fun i => register_shared ha i a,had,by omega,
    hxA,reverse_preparation hx hy R hxA,?_,?_⟩
  · exact memory_direction hx hy hp hq hb' had F R B
      (fun u => equivalent_uniform xz zx (faithful_memory hz a u)) H
  · exact memory_direction hy hx hq hp hb' had R F C
      (fun u => equivalent_uniform yt ty (faithful_memory ht a u)) (fun _ _ h => K _ _ h)

theorem memory_bridge_of_construction {r : ℝ}
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (sx : SharedSupport X a) (sy : SharedSupport Y a) (diff : ∃ i j, X i ≠ X j)
    (hh : SupportBlocks X Y a r)
    (build : ∀ {k l p q : ℕ} {Z : Fin h → Space k} {T : Fin h → Space l},
      (∀ i, IsFaithfulState (Z i)) → (∀ i, IsFaithfulState (T i)) →
      0 < q → 0 < p → plainBlocks Z T q p → plainBlocks T Z p q →
        BridgeConstruction Z T k l p q) :
    MemoryBridge X Y a r := by
  obtain ⟨k,l,Z,T,p,q,hk,hl,hz,ht,xz,zx,yt,ty,hp,hq,hc,hpk,hql,hr,F,R,eq,_⟩ :=
    critical_memory hx hy sx sy hh
  exact memory_bridge_of_blocks hx hy diff hk hl hz ht xz zx yt ty hp hq hc hpk hql hr F R eq
    (build hz ht hq hp (exchange_transfer zx yt F) (exchange_transfer ty xz R))

theorem memory_support {r : ℝ} (H : MemoryBridge X Y a r) :
    SupportBlocks X Y a r := by
  obtain ⟨k,l,_,_,p,q,_,_,hk,hl,_,_,_,_,_,_,hp,hq,hc,hp',hq',hr,_,_,_,_,_,_,_,_,_,F,R⟩ := H
  exact ⟨p,q,hp,hq,hc,by omega,by omega,hr,F.1,R.1⟩

end FixedCatalystBridge
