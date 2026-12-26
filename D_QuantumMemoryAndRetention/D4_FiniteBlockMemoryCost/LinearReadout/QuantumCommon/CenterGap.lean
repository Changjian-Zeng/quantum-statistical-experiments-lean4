import QuantumCommon.CenterRestriction

/-! A cut in the row-overlap graph blocks every connecting product. -/
namespace QuantumCommon
open CatalystCenterPetz

theorem cut_word_zero {m d : ℕ} {K : Experiment m d} (L : Fin m → Prop)
    (hc : ∀ i j, L i → ¬ L j → K i * K j = 0)
    (w : List (Fin m)) {p q : Fin m} (hp : L p) (hq : ¬ L q) :
    K p * (w.map K).prod * K q = 0 := by
  induction w generalizing p with
  | nil => simpa using hc p q hp hq
  | cons i w ih =>
    rw [List.map_cons,List.prod_cons]
    by_cases hi : L i
    · rw [mul_assoc (K p),ih hi,mul_zero]
    · rw [← mul_assoc (K p),hc p i hp hi,zero_mul,zero_mul]

/-- The implication is only one-way. Products on a walk need not stay
nonzero when all successive pairs have nonzero products. -/
theorem cut_not_coupled {m d : ℕ} {K : Experiment m d} (hk : IsValidExperiment K)
    (L : Fin m → Prop) (hc : ∀ i j, L i → ¬ L j → K i * K j = 0)
    {p q : Fin m} (hp : L p) (hq : ¬ L q) : ¬ CoupledRows K p q := by
  intro h
  obtain ⟨w,_,hn⟩ := (center_bounded_word hk p q).mp h
  exact hn (cut_word_zero L hc w hp hq)

/-- No restriction to d or fewer rows can couple both endpoints of the
path on d+1 labels. The restriction map may even repeat rows. -/
theorem path_gap {d m : ℕ} {K : Experiment (d+1) d} (hk : IsValidExperiment K)
    (ha : ∀ i j : Fin (d+1), K i * K j ≠ 0 ↔ i.val ≤ j.val+1 ∧ j.val ≤ i.val+1)
    (hm : m ≤ d) (f : Fin m → Fin (d+1)) {p q : Fin m} (hp : f p = 0)
    (hq : f q = Fin.last d) : ¬ CoupledRows (K ∘ f) p q := by
  have hmiss : ∃ t, ∀ i, f i ≠ t := by
    by_contra! hs
    have hc := Fintype.card_le_of_surjective f hs
    rw [Fintype.card_fin,Fintype.card_fin] at hc
    omega
  obtain ⟨t,ht⟩ := hmiss
  have hne (i : Fin m) : (f i).val ≠ t.val := fun he => ht i (Fin.ext he)
  apply cut_not_coupled (K := K ∘ f) (fun i => hk (f i)) (fun i => (f i).val < t.val)
  · intro i j hi hj
    by_contra hm'
    have := ((ha (f i) (f j)).mp hm').2
    have := hne j
    omega
  · have := hne p
    rw [hp,Fin.val_zero] at *
    omega
  · rw [hq,Fin.val_last]
    omega

end QuantumCommon
