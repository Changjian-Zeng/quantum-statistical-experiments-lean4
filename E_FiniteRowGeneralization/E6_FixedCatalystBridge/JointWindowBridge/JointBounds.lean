import JointExtent
import JointConclusion

noncomputable section
namespace LieMemory
open Matrix QuantumCommon BlockDiagMemory
open scoped Kronecker

variable {h d f b p q e k l : ℕ} {X : Fin h → Space d} {Y : Fin h → Space f}
    {Z : Fin h → Space k} {T : Fin h → Space l} {a : Fin h} {r : ℝ}

theorem PlainBlocks.transfer (blocks : PlainBlocks Z T p q e)
    (xz : Exact X Z) (ty : Exact T Y) : PlainBlocks X Y p q e := by
  obtain ⟨C,hC,h⟩ := blocks
  refine ⟨C,hC,fun L => ?_⟩
  obtain ⟨u,pos,F,est⟩ := h L
  have g : Cross false Z T (q*L) (p*L) u := ⟨pos,Or.inl F⟩
  rcases (cross_transfer xz ty g).2 with G|⟨bad,_⟩
  · exact ⟨u,pos,G,est⟩
  contradiction

def WindowLaws (X : Fin h → Space d) (Y : Fin h → Space f) (p q e : ℕ) : Prop :=
  (∀ aux, WindowOrder (Cross aux X Y) p q e) ∧
    ∀ {b : ℕ} (A : Fin h → Space b), Admissible A → WindowOrder (WithRegister X Y A) p q e

theorem lifted_window (hz : ∀ i, IsFaithfulState (Z i)) (ht : ∀ i, IsFaithfulState (T i))
    (a : Fin h) (xz : Exact X Z) (zx : Exact Z X) (yt : Exact Y T) (ty : Exact T Y)
    (hp : 0 < p) (hq : 0 < q) (hc : Nat.Coprime p q)
    (F : Exact (copies Z q) (copies T p)) (R : Exact (copies T p) (copies Z q)) :
    WindowLaws X Y p q (exponent Z a) := by
  have blocks := (compress_blocks hz (faithful_memory hz a false) F).transfer xz ty
  have low : ∀ D : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ n m u : ℕ, q*m ≤ p*n → p*n ≤ q*m+D →
      Cross true X Y n m u → c * ((n:ℝ)+1)^(exponent Z a) ≤ u := by
    intro D
    obtain ⟨c,hc',est⟩ := memory_window hz a true ht hp R D
    exact ⟨c,hc',fun n m u lo hi E => est n m u lo hi (cross_transfer zx yt E)⟩
  constructor
  · intro aux
    refine window_order hp hq hc blocks (cross_appendable X Y aux) ?_
    intro D
    obtain ⟨c,pos,hc'⟩ := low D
    refine ⟨c,pos,fun n m u lo hi E => hc' n m u lo hi ⟨E.1,?_⟩⟩
    exact E.2.imp id (fun t => ⟨rfl,t.2⟩)
  · intro b A ha
    refine window_order hp hq hc blocks (register_appendable X Y A) ?_
    intro D
    obtain ⟨c,pos,hc'⟩ := low D
    exact ⟨c,pos,fun n m u lo hi E =>
      hc' n m u lo hi ⟨E.1,Or.inr ⟨rfl,b,A,ha,E.2⟩⟩⟩

theorem reversible_window (hx : ∀ i, IsFaithfulState (X i)) (hy : ∀ i, IsFaithfulState (Y i))
    (a : Fin h) (hp : 0 < p) (hq : 0 < q) (hc : Nat.Coprime p q)
    (F : Exact (copies X q) (copies Y p)) (R : Exact (copies Y p) (copies X q)) :
    WindowLaws X Y p q (exponent X a) := by
  have x : Exact X X := ⟨CPTPMap.id _,fun i => CPTPMap.id_apply _⟩
  have y : Exact Y Y := ⟨CPTPMap.id _,fun i => CPTPMap.id_apply _⟩
  exact lifted_window hx hy a x x y y hp hq hc F R

theorem support_window (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (sx : SharedSupport X a) (sy : SharedSupport Y a) (ex : SupportBlocks X Y a r) :
    ∃ (k l : ℕ) (Z : Fin h → Space k) (T : Fin h → Space l) (p q : ℕ),
      k = (X a).rank ∧ l = (Y a).rank ∧
      (∀ i, IsFaithfulState (Z i)) ∧ (∀ i, IsFaithfulState (T i)) ∧
      Exact X Z ∧ Exact Z X ∧ Exact Y T ∧ Exact T Y ∧
      0 < p ∧ 0 < q ∧ Nat.Coprime p q ∧ p ≤ k-1 ∧ q ≤ l-1 ∧ r = (p:ℝ)/q ∧
      Exact (copies X q) (copies Y p) ∧ Exact (copies Y p) (copies X q) ∧
      (∀ i j, exponent Z i = exponent T j) ∧
      WindowLaws X Y p q (exponent Z a) ∧ WindowLaws Y X q p (exponent T a) := by
  obtain ⟨k,l,Z,T,hk,hl,hz,ht,xz,zx,yt,ty,blocks,same,_⟩ := supported_memory hx hy sx sy ex
  obtain ⟨p,q,hp,hq,hc,hpk,hql,eq,F,R⟩ := blocks
  exact ⟨k,l,Z,T,p,q,hk,hl,hz,ht,xz,zx,yt,ty,hp,hq,hc,hpk,hql,eq,
    exchange_transfer xz ty F,exchange_transfer yt zx R,same,
    lifted_window hz ht a xz zx yt ty hp hq hc F R,
    lifted_window ht hz a yt ty xz zx hq hp hc.symm R F⟩

end LieMemory