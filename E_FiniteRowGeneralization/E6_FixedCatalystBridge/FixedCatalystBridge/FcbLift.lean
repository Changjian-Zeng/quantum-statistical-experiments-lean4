import FcbLSupport

namespace FixedCatalystBridge
open Matrix Finset QuantumCommon BlockDiagMemory QCert CriticalBlockStructure CatalyticStructure
open scoped MatrixOrder ComplexOrder Kronecker

variable {T I D H : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype H] [DecidableEq H] {X : T → Sq I} {Y : T → Sq D} {K : T → Sq H}
  {a b n m : ℕ}

theorem fixed_bridge_aux (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hk : ∀ i, IsQuantumState (K i)) (ha : 0 < a) (_hb : 0 < b) (h : fixedBlocks X Y K a b) :
    ∃ (G : Type) (_f : Fintype G) (_d : DecidableEq G) (L : T → Sq G),
      (∀ i, IsQuantumState (L i)) ∧
      (∀ c : ℕ, Exact (fun i => tensorPowerMat (X i) c) K →
        Exact (fun i => tensorPowerMat (X i) (c+2*a-1)) L) ∧
      ((∀ i j, LinearMap.range (X i).mulVecLin = LinearMap.range (X j).mulVecLin) →
        (∀ i j, LinearMap.range (Y i).mulVecLin = LinearMap.range (Y j).mulVecLin) →
        (∀ i j, LinearMap.range (K i).mulVecLin = LinearMap.range (K j).mulVecLin) →
        ∀ i j, LinearMap.range (L i).mulVecLin = LinearMap.range (L j).mulVecLin) ∧
      (∀ n m : ℕ, a*m ≤ b*n → fixedBlocks X Y L n m) ∧
      (fixedBlocks Y X K b a → ∀ n m : ℕ, b*n ≤ a*m → fixedBlocks Y X L m n) := by
  have xt := fun i => (hx i).2
  have yt := fun i => (hy i).2
  exact ⟨Cycle I D H a b, inferInstance, inferInstance,
    cyclicRow X Y K a b ((1 / (a : ℝ) : ℝ) : ℂ), cycle_state hx hy hk ha b,
    cycle_prepare xt yt ha h, fun q r s => cycle_range q r s a b _,
    cycle_forward xt yt ha h _, fun f => cycle_reverse xt yt ha f _⟩

theorem change_length {d e : ℕ} (u : d = e)
    (h : Exact (fun i => tensorPowerMat (X i) d) K) : Exact (fun i => tensorPowerMat (X i) e) K := by
  subst e
  exact h

theorem fixed_bridge (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (ha : 0 < a) (hb : 0 < b) (h : plainBlocks X Y a b) :
    ∃ (G : Type) (_f : Fintype G) (_d : DecidableEq G) (L : T → Sq G),
      (∀ i, IsQuantumState (L i)) ∧
      Exact (fun i => tensorPowerMat (X i) (2*a-1)) L ∧
      ((∀ i j, LinearMap.range (X i).mulVecLin = LinearMap.range (X j).mulVecLin) →
        (∀ i j, LinearMap.range (Y i).mulVecLin = LinearMap.range (Y j).mulVecLin) →
        ∀ i j, LinearMap.range (L i).mulVecLin = LinearMap.range (L j).mulVecLin) ∧
      (∀ n m : ℕ, a*m ≤ b*n → fixedBlocks X Y L n m) ∧
      (plainBlocks Y X b a → ∀ n m : ℕ, b*n ≤ a*m → fixedBlocks Y X L m n) := by
  let E := fun i => tensorPowerMat (X i) 0
  obtain ⟨G, f, d, L, hl, hp, hr, hf, hg⟩ :=
    fixed_bridge_aux hx hy (fun i => power_state (hx i) 0) ha hb (attach_idle E h)
  refine ⟨G, f, d, L, hl, ?_, fun q r => hr q r (power_range q 0), hf,
    fun g => hg (attach_idle E g)⟩
  exact change_length (d := 0+2*a-1) (by omega) (hp 0 (exact_id E))

theorem fixed_bridge_faithful (hx : ∀ i, IsFaithfulState (X i)) (hy : ∀ i, IsFaithfulState (Y i))
    (ha : 0 < a) (_hb : 0 < b) (h : plainBlocks X Y a b) (r : plainBlocks Y X b a) :
    ∃ (G : Type) (_f : Fintype G) (_d : DecidableEq G) (L : T → Sq G),
      (∀ i, IsFaithfulState (L i)) ∧
      Exact (fun i => tensorPowerMat (X i) (2*a-1)) L ∧
      (∀ n m : ℕ, a*m ≤ b*n → fixedBlocks X Y L n m) ∧
      (∀ n m : ℕ, b*n ≤ a*m → fixedBlocks Y X L m n) ∧
      Fintype.card G = ∑ j : Fin a,
        Fintype.card I ^ j.val * Fintype.card D ^ (((a-1)*b)/a - (j.val*b)/a) := by
  let E := fun i => tensorPowerMat (X i) 0
  have he (i : T) : IsFaithfulState (E i) :=
    ⟨tensorPowerMat_posDef (hx i).1 0, (power_state (hx i).isQuantumState 0).2⟩
  have xt := fun i => (hx i).2
  have yt := fun i => (hy i).2
  refine ⟨Cycle I D (Fin 0 → I) a b, inferInstance, inferInstance,
    cyclicRow X Y E a b ((1 / (a : ℝ) : ℝ) : ℂ), cycle_faithful hx hy he ha b,
    ?_, cycle_forward xt yt ha (attach_idle E h) _, cycle_reverse xt yt ha (attach_idle E r) _, ?_⟩
  · exact change_length (d := 0+2*a-1) (by omega)
      (cycle_prepare xt yt ha (attach_idle E h) 0 (exact_id E))
  · rw [cycle_dim]
    simp only [Fintype.card_fun, Fintype.card_fin, pow_zero, mul_one, reserve]

end FixedCatalystBridge
