import QuantumCommon.AllMultiples
import Mathlib.Data.Nat.Factorization.Basic

/-! Each distinct prime dividing the period can force a separate request.
The bound of the full family is the radical of the period. -/

namespace QuantumCommon
open QuantumCat
variable {S : AddSubmonoid ℕ} {g d : ℕ} {X Y : Experiment 2 d}

def primeRequests (g : ℕ) : Finset ℕ := g.primeFactors.image (fun p => g / p)

private theorem divisor_complement {p : ℕ} (hp : p ∈ g.primeFactors) :
    g / (g / p) = p := by
  obtain ⟨ht, hd, hn⟩ := Nat.mem_primeFactors.mp hp
  have hg := Nat.pos_of_ne_zero hn
  have hq := Nat.div_pos (Nat.le_of_dvd hg hd) ht.pos
  exact Nat.div_eq_of_eq_mul_right hq (Nat.div_mul_cancel hd).symm

theorem primeRequests_card (g : ℕ) : (primeRequests g).card = g.primeFactors.card := by
  apply Finset.card_image_of_injOn
  intro p hp q hq he
  change g / p = g / q at he
  exact (divisor_complement hp).symm.trans ((congrArg (g / ·) he).trans (divisor_complement hq))

private theorem prime_product_dvd (D : Finset ℕ) (hD : ∀ p ∈ D, Nat.Prime p)
    (k : ℕ) (hk : ∀ p ∈ D, p ∣ k) : (∏ p ∈ D, p) ∣ k := by
  induction D using Finset.induction_on generalizing k with
  | empty => simp
  | @insert p D hp ih =>
    rw [Finset.prod_insert hp]
    have hd := hk p (Finset.mem_insert_self _ _)
    have eq := Nat.mul_div_cancel' hd
    have pprime := hD p (Finset.mem_insert_self _ _)
    suffices h : (∏ q ∈ D, q) ∣ k / p from
      (Nat.mul_dvd_mul_left p h).trans (dvd_of_eq eq)
    refine ih (fun q hq => hD q (Finset.mem_insert_of_mem hq)) _ ?_
    intro q hq
    have hqi : q ∈ insert p D := Finset.mem_insert_of_mem hq
    have hv : q ∣ p * (k / p) := by rw [eq]; exact hk q hqi
    rcases (hD q hqi).dvd_mul.mp hv with h | h
    · rcases (Nat.dvd_prime pprime).mp h with he | he
      · exact ((hD q hqi).ne_one he).elim
      · exact (hp (he ▸ hq)).elim
    · exact h

/-- The cost of any subfamily indexed by a subset of the prime factors
is exactly the product of its indices, including the empty product. -/
theorem Realizes.prime_bound (r : Realizes S X Y) (per : LengthPeriod S g 0)
    (D : Finset ℕ) (hd : D ⊆ g.primeFactors) (b : ℕ) :
    diagonalDimensionBound X Y (fun n => n ∈ D.image (fun p => g/p)) b ↔
      (∏ p ∈ D, p) ≤ b := by
  have hprime (p : ℕ) (hp : p ∈ D) := (Nat.mem_primeFactors.mp (hd hp)).1
  have cost (p : ℕ) (hp : p ∈ D) : minCatDim S (g/p) = p := by
    have hdv := (Nat.mem_primeFactors.mp (hd hp)).2.1
    have hdiv : g/p ∣ g := ⟨p, (Nat.div_mul_cancel hdv).symm⟩
    rw [per.cost _ (Nat.zero_le _), Nat.gcd_eq_right hdiv, divisor_complement (hd hp)]
  rw [r.all_multiples per]
  constructor
  · rintro ⟨k, hk, hb, hm⟩
    refine (Nat.le_of_dvd hk (prime_product_dvd D hprime k ?_)).trans hb
    intro p hp
    have hv := hm _ (Finset.mem_image_of_mem (fun q => g/q) hp)
    rwa [cost p hp] at hv
  · intro hb
    refine ⟨_, Finset.prod_pos (fun p hp => (hprime p hp).pos), hb, ?_⟩
    intro n hn
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
    rw [cost p hp]
    exact Finset.dvd_prod_of_mem _ hp

theorem Realizes.prime_lower (r : Realizes S X Y) (per : LengthPeriod S g 0)
    {F : Finset ℕ} (hF : F ⊂ primeRequests g) :
    ∃ b, diagonalDimensionBound X Y (fun n => n ∈ F) b ∧
      ¬ diagonalDimensionBound X Y (fun n => n ∈ primeRequests g) b := by
  obtain ⟨n, hn, miss⟩ := Finset.exists_of_ssubset hF
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
  let D := g.primeFactors.erase p
  let b := ∏ q ∈ D, q
  have sub : D ⊆ g.primeFactors := Finset.erase_subset _ _
  have hpos : 0 < b :=
    Finset.prod_pos fun q hq => (Nat.mem_primeFactors.mp (sub hq)).1.pos
  refine ⟨b, ?_, ?_⟩
  · obtain ⟨c, hc, K, hk, f⟩ := (r.prime_bound per D sub b).mpr le_rfl
    refine ⟨c, hc, K, hk, fun m hm => f m ?_⟩
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (hF.1 hm)
    have ne : q ≠ p := by rintro rfl; exact miss hm
    exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨ne, hq⟩)
  · intro h
    have hle := (r.prime_bound per g.primeFactors (Finset.Subset.refl _) b).mp h
    have eq : p * b = ∏ q ∈ g.primeFactors, q :=
      Finset.mul_prod_erase g.primeFactors (fun q => q) hp
    have hlt : b < p * b := by
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right
        (Nat.mem_primeFactors.mp hp).1.one_lt hpos
    exact hlt.not_ge (eq.le.trans hle)

end QuantumCommon
