import RowProject

noncomputable section
namespace RowCompare
open QuantumCommon RowLists ListSpectrum
open scoped Classical ENNReal
set_option maxHeartbeats 2200000
variable {T : Type} {X : Table T}

variable {Y Z : Table T}

theorem lift_le (hy : Y ∈ domain X) (hz : Z ∈ domain X) :
    reaches (lift X Y hy) (lift X Z hz) ↔ point Y ≤ point Z := Iff.rfl

theorem lift_eq (hy : Y ∈ domain X) (hz : Z ∈ domain X) (h : point Y = point Z) :
    lift X Y hy = lift X Z hz :=
  Quotient.sound ⟨(lift_le hy hz).mpr h.le,(lift_le hz hy).mpr h.ge⟩

theorem lift_min (hy : Y ∈ domain X) : reaches 1 (lift X Y hy) := discard Y

variable [Fintype T] (hx : shared X)
include hx

theorem lift_word (hy : Y ∈ domain X) (n : ℕ) :
    lift X (word Y n) (domain_word hx hy n) = (lift X Y hy)^n := by
  induction n with
  | zero =>
    rw [pow_zero,← lift_one hx]
    exact lift_eq _ _ (by rw [point_word,zero_smul]; rfl)
  | succ n ih =>
    rw [pow_succ,← ih,← lift_prod hx]
    exact lift_eq _ _ (by rw [point_word,succ_nsmul,← point_add,point_word])

theorem lift_bound (hy : Y ∈ domain X) :
    ∃ k : ℕ, reaches (lift X Y hy) ((lift X X (domain_origin hx))^k) := by
  obtain ⟨k,hk⟩ := (domain_iff hx).mp hy
  refine ⟨k,?_⟩
  rw [← lift_word hx,lift_le,point_word]
  exact hk

theorem cancel_mono {f : Table T → ℝ} (hf : Normalized X f)
    (hy : Y ∈ domain X) (hz : Z ∈ domain X)
    (h : cancel reaches (lift X Y hy) (lift X Z hz)) : f Y ≤ f Z := by
  obtain ⟨a,h⟩ := h
  revert h
  refine Quotient.inductionOn a fun A e => ?_
  have h1 := project_order e
  rw [project_prod,project_prod,project_lift,project_lift] at h1
  have g := hf.mono _ (domain_tensor hx hy (normal_domain A))
    _ (domain_tensor hx hz (normal_domain A)) h1
  rw [hf.add _ hy _ (normal_domain A),hf.add _ hz _ (normal_domain A)] at g
  exact le_of_add_le_add_right g

theorem bad_pair {f : Table T → ℝ} (hf : Normalized X f)
    (hy : Y ∈ domain X) {n m : ℕ} (h : (n:ℝ) < m * f Y) :
    ¬ cancel reaches ((lift X Y hy)^m) ((lift X X (domain_origin hx))^n) := by
  rw [← lift_word hx,← lift_word hx]
  intro e
  have v := cancel_mono hx hf _ _ e
  rw [normalized_word hx hf hy,normalized_word hx hf (domain_origin hx),hf.unit,mul_one] at v
  exact h.not_ge v

end RowCompare

#print axioms RowCompare.lift_le
#print axioms RowCompare.lift_eq
#print axioms RowCompare.lift_min
#print axioms RowCompare.lift_word
#print axioms RowCompare.lift_bound
#print axioms RowCompare.cancel_mono
#print axioms RowCompare.bad_pair
