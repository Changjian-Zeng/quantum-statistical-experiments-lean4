import NxReturnChannel

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration
open scoped Kronecker ComplexOrder MatrixOrder

variable {m n b c a r : ℕ} {I D K T : Type}
    [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype K] [DecidableEq K] [Fintype T] [DecidableEq T]
    {p : T → (Unit ⊕ T) → ℝ} {X : T → Sq I} {Y V : T → Sq D}
local notation "W" => Fin m → D
local notation "E" => Space m D Unit
local notation "U" => (1 : Sq Unit)
open Real Filter
open scoped Matrix.Norms.Operator

theorem return_exponent {q c : ℝ} (hq : 0 < q) (hc : 0 < c) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m:ℝ) ≤ q*n →
      3 * exp (-c*n) ≤ exp (-a*m) := by
  let a := c/(2*q)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a,ha,?_⟩
  filter_upwards [eventually_ge_atTop ⌈log 3 / (c/2)⌉₊] with n hn
  have hl := (div_le_iff₀ (by positivity : 0 < c/2)).mp
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))
  intro m hm
  calc
    _ = exp (log 3 + -c*n) := by rw [exp_add,Real.exp_log (by norm_num)]
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hm ha.le
      have he : a*q = c/2 := by unfold a; field_simp
      rw [← mul_assoc,he] at hh
      exact exp_le_exp.mpr (by linarith)

theorem return_report (hx : ∀ i, IsQuantumState (X i)) (hi : Function.Injective X)
    {β q : ℝ} (hβ : 0 < β) (hq : 0 < q) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in atTop, ∃ p : T → (Unit ⊕ T) → ℝ,
      (∀ i j, 0 ≤ p i j) ∧ (∀ i, ∑ j, p i j = 1) ∧
      (∀ i j, Rep p i j ≠ 0 →
        LinearMap.range (X j).mulVecLin ≤ LinearMap.range (X i).mulVecLin) ∧
      (∀ m : ℕ, (m:ℝ) ≤ q*n → ‖Rep p - 1‖ ≤ exp (-a*m) ∧
        ∀ i, ‖Rep p - 1‖ + Fail p i ≤ exp (-a*m)) ∧
      Exact (fun i => tensorPowerMat (X i) ⌈β*n⌉₊) (fun i => diagLaw (p i)) := by
  obtain ⟨c,hc,he⟩ := directional_report hx hi hβ
  obtain ⟨a,ha,hr⟩ := return_exponent hq hc
  refine ⟨a,ha,?_⟩
  filter_upwards [he,hr] with n hn h
  obtain ⟨p,hp,hs,hd,ht,hr⟩ := hn
  refine ⟨p,hp,hs,ht,?_,hr⟩
  intro m hm
  obtain ⟨hn,hf⟩ := rep_dist hp hs (exp_pos _).le hd
  specialize h m hm
  exact ⟨hn.trans (by linarith [exp_pos (-c*n)]),fun i => by linarith [hf i]⟩

end NoncommutingTargetRates
