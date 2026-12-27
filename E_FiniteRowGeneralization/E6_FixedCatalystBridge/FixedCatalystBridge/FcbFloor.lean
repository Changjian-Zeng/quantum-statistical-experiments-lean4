import FcbRates
import FcbLift

namespace FixedCatalystBridge
open QuantumCommon QCert BlockDiagMemory CriticalBlockStructure CatalyticStructure CatalystCenterPetz
open scoped ENNReal

variable {T I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  {X : T → Sq I} {Y : T → Sq D} {a b : ℕ}

theorem slopes_into_floor (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    {P : Prop → Prop → Prop}
    (ok : ∀ A B, A → (JointImage X → JointImage Y → B) → P A B) :
    blockSlopes (plainBlocks X Y) ⊆ FloorRates X Y P := by
  rintro _ ⟨a,b,ha,h,rfl⟩
  rcases Nat.eq_zero_or_pos b with rfl|hb
  · simp only [Nat.cast_zero,zero_div]
    exact slope_zero_register hx hy (fun A B u v => ok A B u (fun _ _ => v))
  obtain ⟨G,f,d,K,hk,g,s,w,_⟩ := fixed_bridge hx hy ha hb h
  exact ⟨by positivity,G,f,d,K,hk,ok _ _ ⟨2*a-1,by omega,g⟩ s,
    fun n _ => w n _ (slope_floor ha b n)⟩

theorem prepared_floor_rate (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i)) :
    asymptoticRateOf (plainBlocks X Y) =
      sSup (ENNReal.ofReal '' FloorRates X Y (fun prepared _ => prepared)) :=
  prepared_sup_condition hx hy (slopes_into_floor hx hy (fun _ _ hp _ => hp)) (fun _ _ h => h)

theorem shared_floor_rate [Fintype T] [Nonempty T]
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (sx : JointImage X) (sy : JointImage Y) :
    asymptoticRateOf (plainBlocks X Y) = sSup (ENNReal.ofReal '' FloorRates X Y And) ∧
    asymptoticRateOf (plainBlocks X Y) =
      sSup (ENNReal.ofReal '' FloorRates X Y (fun _ shared => shared)) :=
  ⟨prepared_sup_condition hx hy (slopes_into_floor hx hy (fun _ _ hp hs => ⟨hp,hs sx sy⟩))
    (fun _ _ h => h.1),common_sup_condition hx hy
      (slopes_into_floor hx hy (fun _ _ _ hs => hs sx sy)) (fun _ _ h => h)⟩

theorem prepared_all_lengths (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (ha : 0 < a) (hb : 0 < b) (h : preparedBlocks X Y a b) :
    ∃ (G : Type) (_f : Fintype G) (_d : DecidableEq G) (L : T → Sq G),
      (∀ i, IsQuantumState (L i)) ∧ Prepared X L ∧
      ∀ n m, a*m ≤ b*n → fixedBlocks X Y L n m := by
  obtain ⟨_,_,_,_,hk,⟨c,hc,hp⟩,he⟩ := h
  obtain ⟨G,f,d,L,hl,hc',_,hf,_⟩ := fixed_bridge_aux hx hy hk ha hb he
  exact ⟨G,f,d,L,hl,⟨c+2*a-1,by omega,hc' c hp⟩,hf⟩

theorem prepared_hit_iff (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (ha : 0 < a) (hb : 0 < b) :
    (∃ d, 0 < d ∧ preparedBlocks X Y (a*d) (b*d)) ↔
      ∃ (G : Type) (_f : Fintype G) (_d : DecidableEq G) (L : T → Sq G),
        (∀ i, IsQuantumState (L i)) ∧ Prepared X L ∧
        ∀ n m, a*m ≤ b*n → fixedBlocks X Y L n m := by
  constructor
  · rintro ⟨d,hd,h⟩
    obtain ⟨G,f,e,L,hl,hp,hf⟩ :=
      prepared_all_lengths hx hy (Nat.mul_pos ha hd) (Nat.mul_pos hb hd) h
    refine ⟨G,f,e,L,hl,hp,fun n m hnm => hf _ _ ?_⟩
    rw [mul_right_comm a d m,mul_right_comm b d n]
    exact Nat.mul_le_mul_right d hnm
  rintro ⟨G,f,e,L,hl,hp,hf⟩
  exact ⟨1,one_pos,G,f,e,L,hl,hp,hf _ _ (by rw [mul_one,mul_one,mul_comm])⟩

end FixedCatalystBridge
