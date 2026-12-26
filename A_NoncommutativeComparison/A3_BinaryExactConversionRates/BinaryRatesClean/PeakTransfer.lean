import SmallPower
import PeakBoundPair
noncomputable section
namespace PeakForms
open JointGrid SingleSign CongruentForms TraceStates Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1000000
variable {L : Type} {D : ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}

variable {I : Type*} {p : Packet L → ℝ} {f q : I → Packet L → ℝ}

theorem polynomial_compare {x y a b : ℝ} {j k n : ℕ} (hn : 0 < n)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hy : 0 ≤ y)
    (aj : a ≤ ((n:ℝ)+1)^j) (bk : b ≤ ((n:ℝ)+1)^k)
    (e : x^n ≤ 2 * a * b * y^n) :
    x^n ≤ ((n:ℝ)+1)^(1+j+k) * y^n := by
  have le : (2:ℝ) ≤ (n:ℝ)+1 := by
    have l : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [pow_add,pow_add,pow_one]
  exact e.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul le aj ha (by positivity)) bk hb (by positivity)) (pow_nonneg hy _))

theorem peak_transfer (hd : 0 < D) (hg : PeakModel D g p)
    (hf : ∀ i, PeakModel D (f i) (q i)) (h : PeakTest p q)
    (X Y : Packet L) [Nonempty Y.D] {t : ℝ} (ht : 0 ≤ t)
    (test : ∀ i, f i X ≤ t * f i Y) : g X ≤ t * g Y := by
  rcases isEmpty_or_nonempty X.D with he|ne
  · rw [hg.eval.empty X]
    exact mul_nonneg ht (eval_nonneg hg.eval Y)
  have hx := (hg.eval.pos X ne).le
  have hy := mul_nonneg ht (eval_nonneg hg.eval Y)
  have loss : ∀ n : ℕ, 0 < n → g X ^ n ≤
      ((n:ℝ)+1)^(1+Fintype.card X.D^2+Fintype.card Y.D^2) * (t * g Y)^n := by
    intro n hn
    obtain ⟨P,cp,ep⟩ := small_power X hd n
    obtain ⟨Q,cq,eq⟩ := small_power Y hd n
    have np : Nonempty P.D := small_nonempty hg.eval (ep hg.eval)
    have nq : Nonempty Q.D := small_nonempty hg.eval (eq hg.eval)
    have pair := pair_transfer hg hf h P Q (pow_nonneg ht n) (fun i => by
      rw [ep (hf i).eval,eq (hf i).eval,← mul_pow]
      exact pow_le_pow_left₀ (eval_nonneg (hf i).eval X) (test i) n)
    rw [ep hg.eval,eq hg.eval,← mul_pow] at pair
    exact polynomial_compare hn (Nat.cast_nonneg _) (Nat.cast_nonneg _) hy
      (by exact_mod_cast cp) (by exact_mod_cast cq) pair
  have z := growth_limit (k:=1+Fintype.card X.D^2+Fintype.card Y.D^2)
    hx hy (D:=1) one_pos (by simpa only [rpow_one] using loss)
  exact z

end PeakForms
#print axioms PeakForms.polynomial_compare
#print axioms PeakForms.peak_transfer
