import SymPacket
import GrowthLimit
import RectangularOrder

noncomputable section
namespace CongruentForms
open JointGrid Real
set_option maxHeartbeats 450000

variable {L : Type} [Fintype L] {c : L → ℝ} {g : Packet L → ℝ}

def SymGrowth (c : L → ℝ) (g : Packet L → ℝ) (P : Packet L) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ n : ℕ, (r ^ (∑ i, c i))^n ≤ g (symPacket P n) ∧
    g (symPacket P n) ≤ ((n:ℝ)+1)^Fintype.card P.D * (r ^ (∑ i, c i))^n

theorem sym_growth_unique (h : Ordinary c g) {P : Packet L} {x y : ℝ}
    (hx : SymGrowth c g P x) (hy : SymGrowth c g P y) : x = y :=
  le_antisymm (growth_limit (k := Fintype.card P.D) hx.1 hy.1 h.degree
    (fun n _ => (hx.2 n).1.trans (hy.2 n).2))
    (growth_limit (k := Fintype.card P.D) hy.1 hx.1 h.degree
      (fun n _ => (hy.2 n).1.trans (hx.2 n).2))

theorem sym_product_poly {J : Type} [Fintype J] [DecidableEq J] (h : Ordinary c g)
    {Y : J → Packet L} {r : J → ℝ} {k : J → ℕ} (hr : ∀ j, 0 ≤ r j)
    (up : ∀ j (n : ℕ), g (symPacket (Y j) n) ≤ ((n:ℝ)+1) ^ k j * (r j ^ (∑ i, c i))^n)
    (n : ℕ) (t : ↥(typeSet J n)) :
    (∏ j, g (symPacket (Y j) (t.val j))) ≤
      ((n:ℝ)+1)^(∑ j, (k j : ℝ)) * (∏ j, r j ^ t.val j)^(∑ i, c i) := by
  let d := ∑ i, c i
  have point (j : J) : g (symPacket (Y j) (t.val j)) ≤
      ((n:ℝ)+1)^(k j) * ((r j)^t.val j)^d := by
    have lt : t.val j ≤ n :=
      (Finset.single_le_sum (f := t.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans_eq
        (type_sum t.property)
    have base : (t.val j:ℝ)+1 ≤ (n:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right lt 1
    have hp := (hr j)
    refine (up j (t.val j)).trans ?_
    rw [← rpow_natCast_mul hp, mul_comm (t.val j:ℝ) d, rpow_mul_natCast hp]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) base _)
      (pow_nonneg (rpow_nonneg hp _) _)
  have wp (s : Finset J) : (∏ j ∈ s, (r j ^ t.val j)^d) = (∏ j ∈ s, r j ^ t.val j)^d := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj,Finset.prod_insert hj,ih,Real.mul_rpow
        (pow_nonneg (hr j) _) (Finset.prod_nonneg fun i _ => pow_nonneg (hr i) _)]
  have poly (s : Finset J) : (∏ j ∈ s, ((n:ℝ)+1)^(k j)) =
      ((n:ℝ)+1)^(∑ j ∈ s, (k j:ℝ)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj,Finset.sum_insert hj,ih,rpow_add (by positivity : 0 < (n:ℝ)+1),
        rpow_natCast]
  have le := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun j _ => value_nonneg h (symPacket (Y j) (t.val j))) (fun j _ => point j)
  rw [Finset.prod_mul_distrib,wp,poly] at le
  exact le

theorem sym_product_bound {J : Type} [Fintype J] [DecidableEq J] (h : Ordinary c g)
    {Y : J → Packet L} {r : J → ℝ} (hr : ∀ j, SymGrowth c g (Y j) (r j))
    (n : ℕ) (t : ↥(typeSet J n)) :
    (∏ j, g (symPacket (Y j) (t.val j))) ≤
      ((n:ℝ)+1)^(∑ j, (Fintype.card (Y j).D : ℝ)) * (∏ j, r j ^ t.val j)^(∑ i, c i) := by
  exact sym_product_poly (k := fun j => Fintype.card (Y j).D) h (fun j => (hr j).1)
    (fun j m => ((hr j).2 m).2) n t

end CongruentForms
#print axioms CongruentForms.SymGrowth
#print axioms CongruentForms.sym_growth_unique
#print axioms CongruentForms.sym_product_poly
#print axioms CongruentForms.sym_product_bound
