import FcbMemory

namespace FixedCatalystBridge
open Matrix BlockDiagMemory CriticalBlockStructure
open QuantumCommon hiding copies
open LieMemory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

variable {h d f : ℕ} {X : Fin h → Space d} {Y : Fin h → Space f}
  {a : Fin h} {r : ℝ}

theorem reversible_memory_bridge (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (sx : SharedSupport X a) (sy : SharedSupport Y a) (diff : ∃ i j, X i ≠ X j)
    (hr : 0 < r) (F : OrdinarySeq X Y r) (R : OrdinarySeq Y X r⁻¹) :
    ∃ (k l : ℕ) (Z : Fin h → Space k) (T : Fin h → Space l)
        (p q b : ℕ) (L : Fin h → Space b),
    0 < p ∧ 0 < q ∧ p.Coprime q ∧ r = (p:ℝ)/q ∧
    p < (X a).rank ∧ q < (Y a).rank ∧ plainBlocks X Y q p ∧ plainBlocks Y X p q ∧
    0 < b ∧ b = ∑ j : Fin q, (X a).rank^j.val * (Y a).rank^(((q-1)*p)/q-(j.val*p)/q) ∧
    (∀ i, IsFaithfulState (L i)) ∧ SharedSupport L a ∧ Admissible L ∧
    2*q-1 < 2*(Y a).rank ∧ Exact (copies X (2*q-1)) L ∧ Exact (copies Y (2*p)) L ∧
    (∀ n m : ℕ, fixedBlocks X Y L n m ↔ q*m ≤ p*n) ∧
    (∀ n m : ℕ, fixedBlocks Y X L m n ↔ p*n ≤ q*m) ∧
    CatalystCenterPetz.asymptoticRateOf (plainBlocks X Y) = ENNReal.ofReal ((p:ℝ)/q) ∧
    CatalystCenterPetz.asymptoticRateOf (plainBlocks Y X) = ENNReal.ofReal ((q:ℝ)/p) ∧
    k = (X a).rank ∧ l = (Y a).rank ∧
    (∀ i, IsFaithfulState (Z i)) ∧ (∀ i, IsFaithfulState (T i)) ∧
    Exact X Z ∧ Exact Z X ∧ Exact Y T ∧ Exact T Y ∧
    (∀ i j, exponent Z i = exponent T j) ∧
    RankComparison X Y L p q ∧ RankComparison Y X L q p ∧
    RankGrowth X Y L p q (exponent Z a) ∧ RankGrowth Y X L q p (exponent T a) ∧
    RankWindow X Y L p q (exponent Z a) ∧ RankWindow Y X L q p (exponent T a) := by
  obtain ⟨k,l,Z,T,p,q,b,L,hk,hl,hz,ht,xz,zx,yt,ty,hp,hq,hc,hpk,hql,he,same,hb,hd,ha,
    hs,had,hn,px,py,⟨B,_,U,ru,_,C,G,W⟩,⟨B',_,V,rv,_,C',G',W'⟩⟩ :=
    reversible_bridge hx hy sx sy diff hr F R
  subst k l
  exact ⟨_,_,Z,T,p,q,b,L,hp,hq,hc,he,hpk,hql,B,B',hb,hd,ha,hs,had,hn,px,py,
    U,fun n m => V m n,ru,rv,rfl,rfl,hz,ht,xz,zx,yt,ty,same,C,C',G,G',W,W'⟩

theorem reversible_fixed_catalyst (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (sx : SharedSupport X a) (sy : SharedSupport Y a) (diff : ∃ i j, X i ≠ X j)
    (hr : 0 < r) (F : OrdinarySeq X Y r) (R : OrdinarySeq Y X r⁻¹) :
    ∃ (p q b : ℕ) (L : Fin h → Space b),
    0 < p ∧ 0 < q ∧ p.Coprime q ∧ r = (p:ℝ)/q ∧
    p < (X a).rank ∧ q < (Y a).rank ∧ plainBlocks X Y q p ∧ plainBlocks Y X p q ∧
    0 < b ∧ b = ∑ j : Fin q, (X a).rank^j.val * (Y a).rank^(((q-1)*p)/q-(j.val*p)/q) ∧
    (∀ i, IsFaithfulState (L i)) ∧ SharedSupport L a ∧ Admissible L ∧
    2*q-1 < 2*(Y a).rank ∧ Exact (copies X (2*q-1)) L ∧ Exact (copies Y (2*p)) L ∧
    (∀ n m : ℕ, fixedBlocks X Y L n m ↔ q*m ≤ p*n) ∧
    (∀ n m : ℕ, fixedBlocks Y X L m n ↔ p*n ≤ q*m) ∧
    CatalystCenterPetz.asymptoticRateOf (plainBlocks X Y) = ENNReal.ofReal ((p:ℝ)/q) ∧
    CatalystCenterPetz.asymptoticRateOf (plainBlocks Y X) = ENNReal.ofReal ((q:ℝ)/p) := by
  obtain ⟨_,_,_,_,p,q,b,L,hp,hq,hc,he,hpk,hql,B,B',hb,hd,ha,hs,had,hn,px,py,U,V,ru,rv,_⟩ :=
    reversible_memory_bridge hx hy sx sy diff hr F R
  exact ⟨p,q,b,L,hp,hq,hc,he,hpk,hql,B,B',hb,hd,ha,hs,had,hn,px,py,U,V,ru,rv⟩

end FixedCatalystBridge
