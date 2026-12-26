import QuantumCommon.DimensionBoundHelly

/-! Along each arithmetic ray n + g t we observe the eventual answer
of ONE catalyst. This is different from its response at length n. -/
namespace QuantumCommon
open QuantumCat
variable {S : AddSubmonoid ℕ} {g N d c h : ℕ} {X Y : Experiment 2 d}

def responds (g : ℕ) (X Y : Experiment 2 d) (K : Experiment 2 c) (n : ℕ) : Prop :=
  ∃ M : ℕ, ∀ t : ℕ, M ≤ t → fixedBlocks X Y K (n+g*t) (n+g*t)

theorem Realizes.response_at (r : Realizes S X Y) (p : LengthPeriod S g N)
    {K : Experiment 2 c} {M : ℕ} (q : LengthPeriod (equalHits r K) h M)
    (hd : h ∣ g) (n : ℕ) : responds g X Y K n ↔ h ∣ n := by
  constructor
  · rintro ⟨m,hm⟩
    have u := q.divides (n+g*m) (hm m le_rfl)
    rw [Nat.add_comm] at u
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hd m)).mp u
  · intro hn
    refine ⟨M, fun t ht => q.full _ ?_ (dvd_add hn (dvd_mul_of_dvd_left hd t))⟩
    exact ht.trans ((Nat.le_mul_of_pos_left _ p.pos).trans (Nat.le_add_left _ _))

theorem Realizes.response_lower (r : Realizes S X Y) (p : LengthPeriod S g N)
    {K : Experiment 2 c} (hk : PairwiseAux K) :
    ∃ h : ℕ, h ∣ g ∧ g/h ≤ c ∧ ∀ n, responds g X Y K n ↔ h ∣ n := by
  obtain ⟨h,_,q,hd,hc⟩ := r.period_lower p hk
  exact ⟨h,hd,hc,r.response_at p q hd⟩

theorem Realizes.response_witness (r : Realizes S X Y) (p : LengthPeriod S g N)
    (hd : h ∣ g) :
    ∃ K : Experiment 2 (g/h), FaithfulAux K ∧ K 0 * K 1 = K 1 * K 0 ∧
      ∀ n, responds g X Y K n ↔ h ∣ n := by
  obtain ⟨K,hk,hc,q⟩ := r.exact_progression p hd
  exact ⟨K,hk,hc,r.response_at p q hd⟩

/-- Shattering uses the class of possible response sets on residues.
The same auxiliary must answer all positive and negative tests. -/
def ResponseShattered (X Y : Experiment 2 d) (g : ℕ) (F : Finset ℕ) : Prop :=
  ∀ P : ℕ → Prop, ∃ c : ℕ, ∃ K : Experiment 2 c, PairwiseAux K ∧
    ∀ n ∈ F, responds g X Y K n ↔ P n

theorem Realizes.response_upper (r : Realizes S X Y) (p : LengthPeriod S g N)
    {F : Finset ℕ} (hit : ResponseShattered X Y g F) :
    F.card ≤ g.primeFactors.card := by
  obtain ⟨E,hc,he,tests⟩ := prime_upper g p.pos (fun n => n ∈ F)
  obtain ⟨_,K,hk,pattern⟩ := hit (fun n => n ∈ E)
  obtain ⟨h,hd,_,eq⟩ := r.response_lower p hk
  have all := (tests h hd).mpr (fun n hn => (eq n).mp ((pattern n (he n hn)).mpr hn))
  have sub : F ⊆ E := fun n hn => (pattern n hn).mp ((eq n).mpr (all n hn))
  exact (Finset.card_le_card sub).trans hc

end QuantumCommon
