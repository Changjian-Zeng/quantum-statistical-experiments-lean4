import JointBounds
import JointFinite
import JointReach

noncomputable section
namespace LieMemory
open Matrix QuantumCommon BlockDiagMemory
open scoped Kronecker
variable {h d f b p q k l m n u : ℕ} {X : Fin h → Space d} {Y : Fin h → Space f}
    {Z : Fin h → Space k} {T : Fin h → Space l} {a : Fin h} {r : ℝ} {A : Fin h → Space b}

theorem WithRegister.transfer (W : WithRegister Z T A n m u) (xz : Exact X Z) (ty : Exact T Y) :
    WithRegister X Y A n m u := by
  have id : Exact A A := ⟨CPTPMap.id _,fun i => CPTPMap.id_apply _⟩
  obtain ⟨Φ,hΦ⟩ := exact_kron (copies_transfer xz n) id
  obtain ⟨pos,Ψ,rank,hΨ⟩ := W
  refine ⟨pos,chain ⟨Ψ.comp Φ,fun j => ?_,fun i => ?_⟩ (exact_kron (copies_transfer ty m) id)⟩
  · exact (rank_mul_le_left _ _).trans (rank (finProdFinEquiv.symm j).1)
  rw [CPTPMap.comp_apply,hΦ,hΨ]

def FullWindow (X : Fin h → Space d) (Y : Fin h → Space f) (p q e : ℕ) : Prop :=
  WindowLaws X Y p q e ∧
    (∀ n m : ℕ, q*m ≤ p*n → ∃ k, Cross true X Y n m k) ∧
    ∀ D : ℕ, ∃ (b : Fin (D+1) → ℕ) (A : ∀ t, Fin h → Space (b t)) (c C : ℝ),
      0 < c ∧ 0 < C ∧ (∀ t i, IsFaithfulState (A t i)) ∧
      ∀ n m : ℕ, q*m ≤ p*n → p*n ≤ q*m+D →
        ∃ (t : Fin (D+1)) (k : ℕ), t.val = p*n-q*m ∧ WithRegister X Y (A t) n m k ∧
          c*((n:ℝ)+1)^e ≤ (leastRank (Cross true X Y) n m : ℝ) ∧
          leastRank (Cross true X Y) n m ≤ k ∧ (k:ℝ) ≤ C*((n:ℝ)+1)^e

theorem full_window (hz : ∀ i, IsFaithfulState (Z i)) (ht : ∀ i, IsFaithfulState (T i))
    (a : Fin h) (xz : Exact X Z) (zx : Exact Z X) (yt : Exact Y T) (ty : Exact T Y)
    (hp : 0 < p) (hq : 0 < q) (hc : Nat.Coprime p q)
    (F : Exact (copies Z q) (copies T p)) (R : Exact (copies T p) (copies Z q)) :
    FullWindow X Y p q (exponent Z a) := by
  have w := lifted_window hz ht a xz zx yt ty hp hq hc F R
  have reach : ∀ n m : ℕ, q*m ≤ p*n → ∃ b, ∃ A : Fin h → Space b,
      (∀ i, IsFaithfulState (A i)) ∧ ∃ k, WithRegister X Y A n m k := by
    intro n m lo
    obtain ⟨b,A,ha,k,M⟩ := reachable_register hz ht hq F lo
    exact ⟨b,A,ha,k,M.transfer xz ty⟩
  refine ⟨w,fun n m lo => ?_,fun D => ?_⟩
  · obtain ⟨b,A,ha,k,M⟩ := reach n m lo
    exact ⟨k,M.1,Or.inr ⟨rfl,b,A,faithful_admissible a ha,M.2⟩⟩
  have blocks := (compress_blocks hz (faithful_memory hz a false) F).transfer xz ty
  obtain ⟨b,A,C,hC,ha,all⟩ := window_registers hp hq hc blocks reach D
  obtain ⟨c,_,hpos,_,bd⟩ := (w.1 true).2 D
  refine ⟨b,A,c,C,hpos,hC,ha,fun n m lo hi => ?_⟩
  obtain ⟨t,k,eq,M,bound⟩ := all n m lo hi
  have g : Cross true X Y n m k :=
    ⟨M.1,Or.inr ⟨rfl,_,A t,faithful_admissible a (ha t),M.2⟩⟩
  exact ⟨t,k,eq,M,(bd n m lo hi ⟨k,g⟩).2.1,Nat.sInf_le g,bound⟩

theorem critical_memory (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (sx : SharedSupport X a) (sy : SharedSupport Y a) (ex : SupportBlocks X Y a r) :
    ∃ (k l : ℕ) (Z : Fin h → Space k) (T : Fin h → Space l) (p q : ℕ),
      k = (X a).rank ∧ l = (Y a).rank ∧
      (∀ i, IsFaithfulState (Z i)) ∧ (∀ i, IsFaithfulState (T i)) ∧
      Exact X Z ∧ Exact Z X ∧ Exact Y T ∧ Exact T Y ∧
      0 < p ∧ 0 < q ∧ Nat.Coprime p q ∧ p ≤ k-1 ∧ q ≤ l-1 ∧ r = (p:ℝ)/q ∧
      Exact (copies X q) (copies Y p) ∧ Exact (copies Y p) (copies X q) ∧
      (∀ i j, exponent Z i = exponent T j) ∧
      FullWindow X Y p q (exponent Z a) ∧ FullWindow Y X q p (exponent T a) := by
  obtain ⟨k,l,Z,T,hk,hl,hz,ht,xz,zx,yt,ty,blocks,same,_⟩ := supported_memory hx hy sx sy ex
  obtain ⟨p,q,hp,hq,hc,hpk,hql,eq,F,R⟩ := blocks
  exact ⟨k,l,Z,T,p,q,hk,hl,hz,ht,xz,zx,yt,ty,hp,hq,hc,hpk,hql,eq,
    exchange_transfer xz ty F,exchange_transfer yt zx R,same,
    full_window hz ht a xz zx yt ty hp hq hc F R,
    full_window ht hz a yt ty xz zx hq hp hc.symm R F⟩

end LieMemory