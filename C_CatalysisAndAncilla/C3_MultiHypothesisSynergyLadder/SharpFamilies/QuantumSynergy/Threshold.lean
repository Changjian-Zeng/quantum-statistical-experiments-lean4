import QuantumSynergy.SingleTest
import QuantumSynergy.Indistinguishable
import QuantumSynergy.SmallWitness

namespace QuantumSynergy
variable {h r k : ℕ}

/-- A query gives only a Boolean answer to the same one-copy test.
Systems being compared may have different local dimensions. -/
def Determines (h k : ℕ) : Prop :=
  ∀ {r : ℕ} (V W : Family r), SingleFamily h V → SingleFamily h W →
    (∀ D : Finset (Fin r), D.card ≤ k → (D ∈ V ↔ D ∈ W)) → V = W

theorem recover (V : Family r) (low : LowerFamily Vᶜ)
    (bound : (facets Vᶜ).card ≤ k) (D : Finset (Fin r)) :
    D ∈ V ↔ ∃ E : Finset (Fin r), E ⊆ D ∧ E.card ≤ k ∧ E ∈ V := by
  constructor
  · intro hit
    obtain ⟨E,sub,size,out⟩ := small_witness Vᶜ low D (by simpa using hit)
    exact ⟨E,sub,size.trans bound,by simpa using out⟩
  · rintro ⟨E,sub,_,inside⟩
    by_contra miss
    exact (Finset.mem_compl.mp (low.2 sub (Finset.mem_compl.mpr miss))) inside

theorem determines_of_cap
    (cap : ∀ {r : ℕ} (V : Family r), SingleFamily h V →
      LowerFamily Vᶜ ∧ (facets Vᶜ).card ≤ k) : Determines h k := by
  intro r V W hv hw tests
  ext D
  rw [recover V (cap V hv).1 (cap V hv).2 D, recover W (cap W hw).1 (cap W hw).2 D]
  exact ⟨fun ⟨E,sub,sz,hit⟩ => ⟨E,sub,sz,(tests E sz).mp hit⟩,
    fun ⟨E,sub,sz,hit⟩ => ⟨E,sub,sz,(tests E sz).mpr hit⟩⟩

theorem miss_full (hh : 3 ≤ h) (lt : k < r)
    (low : Realized h (Finset.univ.erase (Finset.univ : Finset (Fin r)))) :
    ¬ Determines h k := by
  let U := Finset.univ.erase (Finset.univ : Finset (Fin r))
  have ok (F : Family r) (good : Realized h F) : SingleFamily h Fᶜ := by
    rw [single_iff hh, compl_compl, physical_iff (by omega)]
    exact good
  intro rule
  have e := rule Uᶜ (Finset.univ : Family r)ᶜ (ok U low)
    (ok _ (all_good hh)) (by
      intro D sz
      have ne : D ≠ Finset.univ := by
        intro univ
        rw [univ, Finset.card_univ, Fintype.card_fin] at sz
        exact lt.not_ge sz
      simp [U, ne])
  have contra := Finset.ext_iff.mp e Finset.univ
  simp [U] at contra

theorem exact_thresholds (k : ℕ) :
    (Determines 3 k ↔ 3 ≤ k) ∧ (Determines 4 k ↔ 24 ≤ k) ∧
    (∀ h, 5 ≤ h → ¬ Determines h k) := by
  refine ⟨⟨fun eq => le_of_not_gt fun lt => miss_full (by decide) lt low_three eq, ?_⟩,
    ⟨fun eq => le_of_not_gt fun lt => miss_full (by decide) lt low_four eq, ?_⟩,
    fun h hh => miss_full (by omega) (Nat.lt_succ_self k)
      (low_many h (k+1) hh (Nat.succ_pos _))⟩
  · intro hk
    apply determines_of_cap
    intro r V hv
    obtain ⟨lo,b⟩ := (single_classification V).1.mp hv
    exact ⟨lo,b.trans hk⟩
  · intro hk
    apply determines_of_cap
    intro r V hv
    obtain ⟨lo,b⟩ := (single_classification V).2.1.mp hv
    exact ⟨lo,b.trans hk⟩

end QuantumSynergy
