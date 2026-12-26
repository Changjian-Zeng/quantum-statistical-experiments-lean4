import QuantumSpectral.RadialBridge
import QuantumSpectral.AbsorbPowers
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}
open ZeroInterDuality Set
variable {S R : Set (Space m)} {a t c : ℝ} {n : ℕ}
open Filter
open scoped Topology

theorem mesh_polynomial {C δ : ℝ} (hc : 0 < C) (hd : 0 < δ) (m : ℕ) :
    ∃ b : ℝ, 0 < b ∧ ∃ D : ℕ, ∀ n : ℕ, Real.exp 1 * (2*meshFactor m C δ n+2)^2 ≤
      b*((n:ℝ)+1)^D := by
  let k := 2*m^2-2
  let v := 1 + 4*C/δ
  have hv : 1 ≤ v := le_add_of_nonneg_right (by positivity)
  have hp := zero_lt_one.trans_le hv
  refine ⟨Real.exp 1 * (4*v^k)^2,by positivity,k*2,fun n => ?_⟩
  have nv : (1:ℝ) ≤ n+1 := le_add_of_nonneg_left (by positivity)
  have pos : (1:ℝ) ≤ v * (n+1) := one_le_mul_of_one_le_of_one_le hv nv
  have step : 1+4*C*n/δ ≤ v*(n+1) := by
    unfold v
    have := show (0:ℝ) ≤ n + 4*C/δ by positivity
    calc
      _ ≤ 1+4*C*n/δ + ((n:ℝ)+4*C/δ) := le_add_of_nonneg_right this
      _ = _ := by ring
  have sm : 2*meshFactor m C δ n + 2 ≤ 4*(v*(n+1))^k := by
    have a := pow_le_pow_left₀ (by positivity) step k
    have c := one_le_pow₀ pos (n := k)
    unfold meshFactor
    unfold k at *
    linarith
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold meshFactor; positivity) sm 2)
    (Real.exp_pos _).le).trans_eq ?_
  rw [mul_pow v,← mul_assoc 4,mul_pow,pow_mul]
  ring

theorem word_loss_positive (ks : IsCompact S) (kr : IsCompact R)
    (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosDef) (hr : ∀ Y ∈ R, Y.PosDef) (d r : ℝ) (n : ℕ) :
    0 ≤ blockLoss S R d r n := by
  have k := block_optimal ks kr ns nr hs hr d r n
  rw [← left_root S hs,← right_root R hr] at k
  exact (test_poly (ns.image _) (nr.image _) k).1

theorem polynomial_upper (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosDef) (hr : ∀ Y ∈ R, Y.PosDef) {d r b : ℝ}
    (h : Decomposes (leftDomain (rootAt d '' S)) (rightDomain (rootAt r '' R)) n b) :
    blockLoss S R d r n ≤ 4*overhead m n*b^2 := by
  unfold blockLoss
  rw [← left_root S hs,← right_root R hr]
  exact Allows.loss_le (positive_left _ n) (positive_right _ n)
    ((ns.image _).image _) ((nr.image _).image _) (from_polynomial h)

theorem path_limit (ext : SliceExtension m) (ks : IsCompact S) (kr : IsCompact R)
    (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosDef) (hr : ∀ Y ∈ R, Y.PosDef) (d r : ℝ) :
    Tendsto (fun n : ℕ => (blockLoss S R d r n)^(1/(n:ℝ))) atTop
      (𝓝 ((pathRadius S R d r)^2)) := by
  obtain ⟨C,δ,hc,hd,lo,_,lower⟩ := path_lower ks kr ns nr hs hr d r
  have nn := word_loss_positive ks kr ns nr hs hr d r
  apply root_limit _ _ (sq_nonneg _) nn
  · obtain ⟨b,hb,D,up⟩ := mesh_polynomial hc hd m
    refine ⟨b,hb,D,fun n hn => ?_⟩
    rw [← pow_mul]
    exact (lower n hn).trans (mul_le_mul_of_nonneg_right (up n) (nn n))
  intro q hq
  have h := Real.lt_sqrt_of_sq_lt hq
  obtain ⟨b,hb,hp⟩ := path_decompose ext ks kr ns nr hs hr h
  refine ⟨4*b^2,by positivity,2*m^2,fun n _ => ?_⟩
  refine (polynomial_upper ns nr hs hr (hp n)).trans_eq ?_
  rw [overhead,mul_pow b,← pow_mul (Real.sqrt q),Nat.mul_comm n 2,pow_mul (Real.sqrt q),
    Real.sq_sqrt ((sq_nonneg _).trans hq.le)]
  ring

end QuantumSpectral
