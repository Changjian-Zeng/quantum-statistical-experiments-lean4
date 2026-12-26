import QuantumCommon.ArcSlackRates

/-! Every individual block gives a lexicographic comparison. In particular
both real coefficients are unique for a normalized experiment. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory Filter Topology

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {V : Fin 3 → Sq ι} {W : Fin 3 → Sq κ} {x y h k : ℝ} {n m : ℕ}

theorem arcSlack_block (hx : ∀ i, IsQuantumState (V i))
    (hy : ∀ i, IsQuantumState (W i)) (ha : ArcScores V x h) (hb : ArcScores W y k)
    (he : indexCovered V W n m) :
    (n:ℝ)*x ≤ m*y ∧ ((n:ℝ)*x = m*y → (n:ℝ)*(h-x^2/2) ≤ m*(k-y^2/2)) := by
  apply arcSlackRate_scaled
  intro δ hd
  filter_upwards [arcScores_joint ha hb hd,arcSlackRate_pos x (h-δ)] with t ht hp
  obtain ⟨L,U,P,Q,hc,hl,hu⟩ := ht
  rw [← hl] at hp
  have h := Real.log_le_log (pow_pos hp n) (indexCircle_block hx hy hc he)
  rwa [Real.log_pow,Real.log_pow,hl,hu] at h

theorem arcSlack_unique (hx : ∀ i, IsQuantumState (V i))
    (ha : ArcScores V x h) (hb : ArcScores V y k) : x = y ∧ h = k := by
  have he : indexCovered V V 1 1 := Or.inl (exact_id _)
  have hf := arcSlack_block hx hx ha hb he
  have hg := arcSlack_block hx hx hb ha he
  simp only [Nat.cast_one,one_mul] at hf hg
  have e := le_antisymm hf.1 hg.1
  subst y
  exact ⟨rfl,sub_left_inj.mp (le_antisymm (hf.2 rfl) (hg.2 rfl))⟩

end QuantumCommon
