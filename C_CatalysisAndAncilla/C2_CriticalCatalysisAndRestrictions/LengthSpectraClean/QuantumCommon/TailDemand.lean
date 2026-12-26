import QuantumCommon.TailSpectrum

namespace QuantumCommon
open QuantumCat
variable {S : AddSubmonoid ℕ} {g N d : ℕ} {X Y : Experiment 2 d}

/-- An arbitrary demand predicate. The one finite prefix we may discard is
chosen *after* the catalyst. -/
def ServesTail (T : ℕ → Prop) (F : ℕ → ℕ → Prop) : Prop :=
  ∃ M : ℕ, ∀ n, M ≤ n → T n → F n n

def TailIndex (T : ℕ → Prop) (g b : ℕ) : Prop :=
  ∃ h : ℕ, h ∣ g ∧ g/h ≤ b ∧ ∃ M : ℕ, ∀ n, M ≤ n → T n → h ∣ n

theorem Realizes.tail_demand (r : Realizes S X Y) (p : LengthPeriod S g N)
    (T : ℕ → Prop) (b : ℕ) :
    ((∃ c ≤ b, ∃ K : Experiment 2 c, PairwiseAux K ∧
      ServesTail T (fixedBlocks X Y K)) ↔ TailIndex T g b) ∧
    ((∃ c ≤ b, ∃ K : Experiment 2 c, FaithfulAux K ∧ K 0 * K 1 = K 1 * K 0 ∧
      ServesTail T (fixedBlocks X Y K)) ↔ TailIndex T g b) := by
  have lower : (∃ c ≤ b, ∃ K : Experiment 2 c, PairwiseAux K ∧
      ServesTail T (fixedBlocks X Y K)) → TailIndex T g b := by
    rintro ⟨_,hb,K,hk,M,hf⟩
    obtain ⟨h,_,q,hd,hh⟩ := r.period_lower p hk
    exact ⟨h,hd,hh.trans hb,M,fun n hn ht => q.divides n (hf n hn ht)⟩
  have upper : TailIndex T g b → (∃ c ≤ b, ∃ K : Experiment 2 c,
      FaithfulAux K ∧ K 0 * K 1 = K 1 * K 0 ∧ ServesTail T (fixedBlocks X Y K)) := by
    rintro ⟨h,hd,hb,M,hm⟩
    obtain ⟨K,hk,hc,hf⟩ := r.progression p hd
    exact ⟨_,hb,K,hk,hc,max M ((h+g*N)*g+N),fun n hn ht =>
      hf n (le_of_max_le_right hn) (hm n (le_of_max_le_left hn) ht)⟩
  exact ⟨⟨lower, fun x => by
    obtain ⟨c,hb,K,hk,_,hf⟩ := upper x
    exact ⟨c,hb,K,faithful_aux_pairwise hk,hf⟩⟩,
    ⟨fun ⟨c,hb,K,hk,_,hf⟩ => lower ⟨c,hb,K,faithful_aux_pairwise hk,hf⟩,upper⟩⟩

theorem tailIndex_all (g b : ℕ) : TailIndex (fun _ => True) g b ↔ g ≤ b := by
  constructor
  · rintro ⟨h,_,hb,M,hf⟩
    have hu := (Nat.dvd_add_right (hf M le_rfl trivial)).mp (hf (M+1) (by omega) trivial)
    rw [Nat.eq_one_of_dvd_one hu, Nat.div_one] at hb
    exact hb
  · exact fun hb => ⟨1, one_dvd _, by simpa using hb, 0, fun _ _ _ => one_dvd _⟩

theorem Realizes.tail_minimum (r : Realizes S X Y) (p : LengthPeriod S g N)
    (b : ℕ) :
    ((∃ c ≤ b, ∃ K : Experiment 2 c, PairwiseAux K ∧
      ServesTail (fun _ => True) (fixedBlocks X Y K)) ↔ g ≤ b) ∧
    ((∃ c ≤ b, ∃ K : Experiment 2 c, FaithfulAux K ∧ K 0 * K 1 = K 1 * K 0 ∧
      ServesTail (fun _ => True) (fixedBlocks X Y K)) ↔ g ≤ b) := by
  simpa only [tailIndex_all] using r.tail_demand p (fun _ => True) b

end QuantumCommon
