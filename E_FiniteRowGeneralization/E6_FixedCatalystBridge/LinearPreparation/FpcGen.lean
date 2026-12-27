import FixedCatalystBridge

namespace LinearPreparation
open Finset QuantumCommon CriticalBlockStructure FixedCatalystBridge

variable {S : ℕ → ℕ → Prop} {a b : ℕ}

theorem tile_minima (hb : 0 < b) (h : TileRules S a b) :
    ∃ g : ℕ → ℕ, ∀ m, IsLeast {n | S n m} (g m) := by
  classical
  have repeatable (k : ℕ) : S (k*a) (k*b) := by
    induction k with
    | zero => simpa using h.empty 0
    | succ k ih => simpa only [Nat.succ_mul] using h.shift ih
  have ex (m : ℕ) : ∃ n, S n m :=
    ⟨m*a, h.down (repeatable m) (Nat.le_mul_of_pos_right m hb)⟩
  exact ⟨fun m => Nat.find (ex m), fun m =>
    ⟨Nat.find_spec (ex m), fun _ hn => Nat.find_min' (ex m) hn⟩⟩

theorem tile_minimum_tail (ha : 0 < a) (hb : 0 < b) (h : TileRules S a b)
    {g : ℕ → ℕ} (hg : ∀ m, IsLeast {n | S n m} (g m)) :
    ∃ M, ∀ m, M ≤ m → g (m+b) = g m + a := by
  obtain ⟨E, _, _, _, hs⟩ := sylvester_cover_bound ha hb h
  refine ⟨(seeds a b ∪ E).sup Prod.snd, fun m hm => ?_⟩
  refine le_antisymm ((hg (m+b)).2 (h.shift (hg m).1)) ?_
  obtain ⟨w, hw, k, u, hn, he⟩ := (hs _ _).mp (hg (m+b)).1
  cases k with
  | zero =>
    have hl : w.2 ≤ m := (Finset.le_sup (f := Prod.snd) hw).trans hm
    rw [zero_mul] at he
    omega
  | succ k =>
    rw [Nat.succ_mul] at hn he
    have hmin : g m ≤ w.1 + k*a + u :=
      (hg m).2 ((hs _ _).mpr ⟨w, hw, k, u, rfl, by omega⟩)
    omega

theorem tile_minimum_shift (ha : 0 < a) (hb : 0 < b) (h : TileRules S a b) :
    ∃ g : ℕ → ℕ, (∀ m, IsLeast {n | S n m} (g m)) ∧
      ∃ M, ∀ m, M ≤ m → g (m+b) = g m + a := by
  obtain ⟨g, hg⟩ := tile_minima hb h
  exact ⟨g, hg, tile_minimum_tail ha hb h hg⟩

theorem peak_minimum_shift (hs : BlockStable S) (hp : Peak S a b) :
    ∃ g : ℕ → ℕ, (∀ m, IsLeast {n | S n m} (g m)) ∧
      ∃ M, ∀ m, M ≤ m → g (m+b) = g m + a :=
  tile_minimum_shift hp.1 hp.2.1 (stable_tiles hs hp)

end LinearPreparation
