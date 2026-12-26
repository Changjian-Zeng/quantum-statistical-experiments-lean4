import QuantumSynergy.FourSquares
import Mathlib.Data.Nat.Sqrt

namespace QuantumSynergy

private def firstHit {α : Type} (f : ℕ → Option α) : ℕ → Option α
  | 0 => none
  | k+1 => match f k with
    | none => firstHit f k
    | some a => some a

private theorem hit_iff {α : Type} (f : ℕ → Option α) (k : ℕ) (p : α → Prop)
    (yes : ∀ i, ∀ a, f i = some a → p a)
    (ok : ∃ i < k, ∃ a, f i = some a) :
    ∃ a, firstHit f k = some a ∧ p a := by
  induction k with
  | zero => obtain ⟨i,h,_⟩ := ok; omega
  | succ k ih =>
    cases e : f k with
    | some a => exact ⟨a,by simp [firstHit,e],yes k a e⟩
    | none =>
      obtain ⟨i,hi,a,ha⟩ := ok
      have ne : i ≠ k := by rintro rfl; simp [e] at ha
      simpa [firstHit,e] using ih ⟨i,by omega,a,ha⟩

private theorem hit_sound {α : Type} (f : ℕ → Option α) (k : ℕ) (p : α → Prop)
    (yes : ∀ i, ∀ a, f i = some a → p a) (a : α) (hit : firstHit f k = some a) : p a := by
  induction k with
  | zero => simp [firstHit] at hit
  | succ k ih =>
    cases e : f k with
    | some b =>
      simp [firstHit,e] at hit
      exact hit ▸ yes k b e
    | none => exact ih (by simpa [firstHit,e] using hit)

private def seek (n : ℕ) (f : ℕ → Option (Fin 4 → ℕ)) :=
  firstHit f (Nat.sqrt n + 1)

private def lastSquare (n a b c : ℕ) : Option (Fin 4 → ℕ) :=
  let d := Nat.sqrt (n - (a^2 + b^2 + c^2))
  if a^2+b^2+c^2+d^2 = n then some ![a,b,c,d] else none

private def squares (n : ℕ) : Option (Fin 4 → ℕ) :=
  seek n fun a => seek (n-a^2) fun b => seek (n-(a^2+b^2)) (lastSquare n a b)

private theorem squares_correct (n : ℕ) :
    ∃ v, squares n = some v ∧ (∑ i, v i * v i) = n := by
  let p := fun v : Fin 4 → ℕ => (∑ i, v i * v i) = n
  have last (a b c : ℕ) (v) (eq : lastSquare n a b c = some v) : p v := by
    unfold lastSquare at eq
    dsimp only at eq
    split at eq
    · rename_i h
      simp only [Option.some.injEq] at eq
      subst v
      simpa [p,Fin.sum_univ_succ,pow_two,add_assoc] using h
    · contradiction
  have inner (a b v) (eq : seek (n-(a^2+b^2)) (lastSquare n a b) = some v) : p v :=
    hit_sound _ _ p (last a b) v eq
  have middle (a v) (eq : (seek (n-a^2) fun b => seek (n-(a^2+b^2)) (lastSquare n a b)) = some v) : p v :=
    hit_sound _ _ p (inner a) v eq
  obtain ⟨a,b,c,d,e⟩ := Nat.sum_four_squares n
  have good : lastSquare n a b c = some ![a,b,c,d] := by
    have he : n - (a^2+b^2+c^2) = d^2 := by omega
    have h : Nat.sqrt (d^2) = d := Nat.sqrt_eq' d
    simp [lastSquare,he,h,e]
  obtain ⟨v,hv,_⟩ := hit_iff _ _ p (last a b)
    ⟨c,Nat.lt_succ_of_le (Nat.le_sqrt'.mpr (show c^2 ≤ n-(a^2+b^2) by omega)),_,good⟩
  obtain ⟨w,hw,_⟩ := hit_iff _ _ p (inner a)
    ⟨b,Nat.lt_succ_of_le (Nat.le_sqrt'.mpr (show b^2 ≤ n-a^2 by omega)),v,hv⟩
  exact hit_iff _ _ p middle
    ⟨a,Nat.lt_succ_of_le (Nat.le_sqrt'.mpr (show a^2 ≤ n by omega)),w,hw⟩

def squareCode (q : ℚ) (i : Fin 4) : ℚ :=
  ((squares (q.num.natAbs * q.den)).getD (fun _ => 0) i : ℚ) / q.den

theorem squareCode_correct (q : ℚ) (hq : 0 < q) :
    (∑ i, squareCode q i * squareCode q i) = q := by
  obtain ⟨v,ev,hv⟩ := squares_correct (q.num.natAbs * q.den)
  have den : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have aux : (∑ i, (v i:ℚ) * v i) = (q.num.natAbs:ℚ) * q.den := by exact_mod_cast hv
  have he := congrArg (fun z : ℤ => (z:ℚ)) (Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq.le))
  rw [Int.cast_natCast] at he
  have mul : (q.num : ℚ) = q * q.den := (div_eq_iff den).mp (Rat.num_div_den q)
  rw [he,mul] at aux
  simp only [squareCode, ev, Option.getD_some, div_mul_div_comm, ← Finset.sum_div, aux]
  field_simp

end QuantumSynergy
