import CbsBase

/-! The least eventual period divides all eventual periods. -/
namespace CriticalBlockStructure

def Deficit (p q : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ := p*n - q*f n

def TailPeriod (D : ℕ → ℕ) (a : ℕ) : Prop :=
  ∃ N, ∀ n, N ≤ n → D (n+a) = D n

def IndexGcd (F : ℕ → ℕ → Prop) (p q g : ℕ) : Prop :=
  (∀ j, F (q*j) (p*j) → g ∣ j) ∧
    ∀ d, (∀ j, F (q*j) (p*j) → d ∣ j) → d ∣ g

/-- Zero is among the indices and imposes no divisibility condition. -/
structure PeriodLaw (F : ℕ → ℕ → Prop) (p q : ℕ) (f : ℕ → ℕ) (g : ℕ) : Prop where
  maxRow : ∀ n m, F n m ↔ m ≤ f n
  pos : 0 < g
  gcd : IndexGcd F p q g
  indices : ∃ N, ∀ j, N ≤ j → (F (q*j) (p*j) ↔ g ∣ j)
  periods : ∀ a, TailPeriod (Deficit p q f) a ↔ q*g ∣ a
  least : IsLeast {a | 0 < a ∧ TailPeriod (Deficit p q f) a} (q*g)
  zeros : ∃ N, ∀ n, N ≤ n → (Deficit p q f n = 0 ↔ q*g ∣ n)
  minima : ∃ N, ∀ n, N ≤ n → ∀ r, r ≡ n [MOD q*g] → Deficit p q f n ≤ Deficit p q f r

section Period
variable {D : ℕ → ℕ} {N n a b : ℕ}

theorem shift_multiple (h : ∀ r, N ≤ r → D (r+a) = D r) (hn : N ≤ n) (j : ℕ) :
    D (n+a*j) = D n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, h _ (by omega), ih]

theorem TailPeriod.mult (h : TailPeriod D a) (j : ℕ) : TailPeriod D (a*j) := by
  obtain ⟨N, e⟩ := h
  exact ⟨N, fun _ hn => shift_multiple e hn j⟩

theorem TailPeriod.sub (ha : TailPeriod D a) (hb : TailPeriod D b)
    (h : b ≤ a) : TailPeriod D (a-b) := by
  obtain ⟨M, e⟩ := ha
  obtain ⟨N, f⟩ := hb
  refine ⟨M+N, fun n hn => ?_⟩
  rw [← f (n+(a-b)) (by omega), Nat.add_assoc, Nat.sub_add_cancel h, e _ (by omega)]

theorem period_exists (h : ∃ a, 0 < a ∧ TailPeriod D a) :
    ∃ d, IsLeast {a | 0 < a ∧ TailPeriod D a} d ∧ ∀ a, TailPeriod D a ↔ d ∣ a := by
  classical
  let d := Nat.find h
  have hd : 0 < d ∧ TailPeriod D d := Nat.find_spec h
  refine ⟨d, ⟨hd, fun _ h' => Nat.find_min' h h'⟩, fun a => ⟨fun ha => ?_, ?_⟩⟩
  · have hm : TailPeriod D (a%d) := by
      rw [Nat.mod_eq_sub_mul_div]
      exact ha.sub (hd.2.mult _) (Nat.mul_div_le _ _)
    apply Nat.dvd_of_mod_eq_zero
    by_contra hne
    exact Nat.find_min h (Nat.mod_lt a hd.1) ⟨Nat.pos_of_ne_zero hne, hm⟩
  · rintro ⟨j, rfl⟩
    exact hd.2.mult j

end Period
end CriticalBlockStructure
