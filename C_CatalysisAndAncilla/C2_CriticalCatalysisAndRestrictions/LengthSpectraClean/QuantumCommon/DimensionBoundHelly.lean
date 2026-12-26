import QuantumCommon.PrimeUpper
import QuantumCommon.PrimeLower
import QuantumCommon.PureTable

/-! All tests below share a dimension cap. The catalyst itself can depend
on the tested subfamily. In the conclusion a single catalyst must work
for every member of the original family. -/
namespace QuantumCommon
open QuantumCat
variable {S : AddSubmonoid ℕ} {g d : ℕ} {X Y : Experiment 2 d}

def DimensionBoundHelly (X Y : Experiment 2 d) (k : ℕ) : Prop :=
  ∀ (T : ℕ → Prop) (b : ℕ), (∀ F : Finset ℕ, F.card ≤ k → (∀ n ∈ F, T n) →
    diagonalDimensionBound X Y (fun n => n ∈ F) b) → diagonalDimensionBound X Y T b

theorem Realizes.prime_tests (r : Realizes S X Y) (p : LengthPeriod S g 0)
    (T : ℕ → Prop) :
    ∃ F : Finset ℕ, F.card ≤ g.primeFactors.card ∧ (∀ x ∈ F, T x) ∧
      ∀ b, diagonalDimensionBound X Y T b ↔ diagonalDimensionBound X Y (fun n => n ∈ F) b := by
  obtain ⟨F,hc,ht,h⟩ := prime_fullIndex g p.pos T
  exact ⟨F,hc,ht,fun b => (r.full_demand p T b).1.trans
    ((h b).trans (r.full_demand p _ b).1.symm)⟩

/-- A single explicit cap fails on the whole family while every proper
subfamily succeeds at that very cap. -/
theorem Realizes.prime_obstruction (r : Realizes S X Y) (p : LengthPeriod S g 0) :
    let B := (∏ i ∈ g.primeFactors, i) - 1
    (¬ diagonalDimensionBound X Y (fun n => n ∈ primeRequests g) B) ∧
    ∀ F : Finset ℕ, F ⊂ primeRequests g → diagonalDimensionBound X Y (fun n => n ∈ F) B := by
  have h := r.prime_bound p g.primeFactors (Finset.Subset.refl _)
  have hp : 0 < ∏ i ∈ g.primeFactors, i :=
    Finset.prod_pos (fun _ hi => (Nat.mem_primeFactors.mp hi).1.pos)
  constructor
  · intro hf
    have := (h _).mp hf
    omega
  · intro F hF
    obtain ⟨b,⟨c,hc,K,hk,hf⟩,no⟩ := r.prime_lower p hF
    have lt := mt (h b).mpr no
    exact ⟨c,by omega,K,hk,hf⟩

theorem Realizes.bound_helly_iff (r : Realizes S X Y) (p : LengthPeriod S g 0)
    (k : ℕ) : DimensionBoundHelly X Y k ↔ g.primeFactors.card ≤ k := by
  constructor
  · intro test
    by_contra! h
    obtain ⟨no, yes⟩ := r.prime_obstruction p
    apply no
    apply test
    intro F hc hf
    apply yes
    refine ⟨fun _ h' => hf _ h', ?_⟩
    intro he
    have := Finset.card_le_card he
    rw [primeRequests_card] at this
    omega
  · intro hk T b test
    obtain ⟨F,hc,ht,e⟩ := r.prime_tests p T
    exact (e b).mpr (test F (hc.trans hk) ht)

theorem prime_count_exists (k : ℕ) : ∃ g : ℕ, 0 < g ∧ g.primeFactors.card = k := by
  induction k with
  | zero => exact ⟨1,by decide,by simp⟩
  | succ k ih =>
    obtain ⟨g,hg,he⟩ := ih
    obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (g+1)
    have hn : p ∉ g.primeFactors := by
      intro h
      have := Nat.le_of_dvd hg (Nat.mem_primeFactors.mp h).2.1
      omega
    refine ⟨p*g,Nat.mul_pos pr.pos hg,?_⟩
    rw [Nat.primeFactors_mul pr.ne_zero hg.ne', pr.primeFactors, Finset.singleton_union,
      Finset.card_insert_of_notMem hn,he]

theorem realize_bound_helly (k : ℕ) :
    ∃ g : ℕ, ∃ S : AddSubmonoid ℕ, LengthPeriod S g 0 ∧
      ∃ d, ∃ X Y : Experiment 2 d, Realizes S X Y ∧ ∀ t, DimensionBoundHelly X Y t ↔ k ≤ t := by
  obtain ⟨g,hg,he⟩ := prime_count_exists k
  let S : AddSubmonoid ℕ :=
    { carrier := {n | g ∣ n}
      zero_mem' := dvd_zero _
      add_mem' := fun hx hy => dvd_add hx hy }
  have p : LengthPeriod S g 0 := ⟨hg, fun _ h => h, fun _ _ h => h⟩
  obtain ⟨d,X,Y,r⟩ := realize_lengths _ p.nontrivial
  exact ⟨g,S,p,d,X,Y,r,fun t => by rw [r.bound_helly_iff p,he]⟩

end QuantumCommon
