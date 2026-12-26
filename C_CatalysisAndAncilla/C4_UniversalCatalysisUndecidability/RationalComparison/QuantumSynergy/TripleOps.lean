import QuantumSynergy.Triples
import Mathlib.Tactic.Ring

namespace QuantumSynergy

theorem value_surjective : Function.Surjective value := by
  intro q
  refine ⟨(q.num.toNat, (-q.num).toNat, q.den - 1), ?_⟩
  have num : (q.num.toNat : ℚ) - ((-q.num).toNat : ℚ) = (q.num : ℚ) := by
    exact_mod_cast q.num.toNat_sub_toNat_neg
  have den : ((q.den - 1 : ℕ) : ℚ) + 1 = (q.den : ℚ) := by
    exact_mod_cast Nat.sub_add_cancel q.pos
  simp only [value, num, den, Rat.num_div_den]

theorem value_plus (a b : Triple) : value (tplus a b) = value a + value b := by
  simp only [value, tplus, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  rw [div_add_div _ _ (by positivity) (by positivity)]
  congr 1 <;> ring

theorem value_times (a b : Triple) : value (ttimes a b) = value a * value b := by
  simp only [value, ttimes, Nat.cast_add, Nat.cast_mul]
  rw [div_mul_div_comm]
  congr 1 <;> ring

theorem teq_iff (a b : Triple) : teq a b = true ↔ value a = value b := by
  rw [teq, decide_eq_true_eq, value, value, div_eq_div_iff (by positivity) (by positivity),
    sub_mul, sub_mul, sub_eq_sub_iff_add_eq_add]
  norm_cast

open Primrec

private theorem xLeft : Primrec fun p : Triple × Triple => p.1.1 := fst.comp fst
private theorem yLeft : Primrec fun p : Triple × Triple => p.1.2.1 := fst.comp (snd.comp fst)
private theorem zLeft : Primrec fun p : Triple × Triple => p.1.2.2 := snd.comp (snd.comp fst)
private theorem xRight : Primrec fun p : Triple × Triple => p.2.1 := fst.comp snd
private theorem yRight : Primrec fun p : Triple × Triple => p.2.2.1 := fst.comp (snd.comp snd)
private theorem zRight : Primrec fun p : Triple × Triple => p.2.2.2 := snd.comp (snd.comp snd)

private theorem dLeft : Primrec fun p : Triple × Triple => p.1.2.2 + 1 :=
  nat_add.comp zLeft (const 1)
private theorem dRight : Primrec fun p : Triple × Triple => p.2.2.2 + 1 :=
  nat_add.comp zRight (const 1)

private theorem denominator : Primrec fun p : Triple × Triple =>
    p.1.2.2 * p.2.2.2 + p.1.2.2 + p.2.2.2 :=
  nat_add.comp (nat_add.comp (nat_mul.comp zLeft zRight) zLeft) zRight

theorem prim_plus : Primrec₂ tplus :=
  Primrec₂.mk <| (nat_add.comp (nat_mul.comp xLeft dRight) (nat_mul.comp xRight dLeft)).pair
    ((nat_add.comp (nat_mul.comp yLeft dRight) (nat_mul.comp yRight dLeft)).pair denominator)

theorem prim_times : Primrec₂ ttimes :=
  Primrec₂.mk <| (nat_add.comp (nat_mul.comp xLeft xRight) (nat_mul.comp yLeft yRight)).pair
    ((nat_add.comp (nat_mul.comp xLeft yRight) (nat_mul.comp yLeft xRight)).pair denominator)

theorem prim_teq : Primrec₂ teq :=
  Primrec₂.mk <| Primrec.eq.decide.comp
    (nat_add.comp (nat_mul.comp xLeft dRight) (nat_mul.comp yRight dLeft))
    (nat_add.comp (nat_mul.comp xRight dLeft) (nat_mul.comp yLeft dRight))

end QuantumSynergy
