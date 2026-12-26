import arc.UsePower
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set Filter
open scoped MatrixOrder ComplexOrder Topology
variable {d : ℕ}

variable {B M T : Space d} {h : ℝ} {J : Type} [Fintype J]

theorem reg_pin_label {P : Space d} (j : P * P = P) {b : ℝ}
    (e : B * P = (b : ℂ) • P) (T : Space d) :
    expectation B (P * T * P) = b * expectation P T := by
  rw [expectation,expectation,← Matrix.mul_assoc,← Matrix.mul_assoc,e,Matrix.smul_mul,
    Matrix.smul_mul,trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,trace_mul_cycle,j]

theorem reg_pin_split (pm : M.PosSemidef) (G : Splitting B J) (hh : 0 < h)
    (k : ∀ U : Space d, U.PosSemidef →
      expectation M U ≤ expectation 1 U ^ (1-h) * expectation B U ^ h)
    (pt : T.PosSemidef) :
    expectation M T ≤ (Fintype.card J : ℝ) * expectation (matPosRpow B h) T := by
  apply (split_observable G pm pt).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have b (j : J) : expectation M (G.P j * T * G.P j) ≤
      expectation (matPosRpow B h * G.P j) T := by
    have ep : (G.P j * T * G.P j).PosSemidef := by
      simpa only [G.herm] using pt.mul_mul_conjTranspose_same (G.P j)
    have pe : (G.P j).PosSemidef := by
      simpa only [G.herm,G.idem] using posSemidef_self_mul_conjTranspose (G.P j)
    have e := expectation_positive pe pt
    have o : (1 : Space d) * G.P j = ((1:ℝ):ℂ) • G.P j := by simp
    apply (k _ ep).trans
    rw [reg_pin_label (G.idem j) o,one_mul,reg_pin_label (G.idem j) (G.eig j),
      Real.mul_rpow (G.nonneg j) e,mul_left_comm,
      ← Real.rpow_add' e (show 1-h+h ≠ 0 by linarith),sub_add_cancel,Real.rpow_one]
    rw [G.power h hh.ne',expectation,expectation,Matrix.smul_mul,trace_smul,
      smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  apply (Finset.sum_le_sum (fun j _ => b j)).trans
  simp only [expectation,← Complex.re_sum,← Matrix.trace_sum,← Finset.sum_mul,← Finset.mul_sum,
    G.total,Matrix.mul_one,le_refl]

theorem reg_pin_power (pm : M.PosSemidef) (pt : T.PosSemidef) (n : ℕ) :
    expectation (matTensorPow M n) (matTensorPow T n) = expectation M T ^ n := by
  rw [expectation,← word_mul,matTensorPow_trace,trace_expectation pm pt,
    ← Complex.ofReal_pow,Complex.ofReal_re]

theorem reg_pin_remove {a b : ℝ} (hb : 0 ≤ b)
    (cap : ∀ n : ℕ, a ^ n ≤ (Fintype.card (Fin d → Fin (n+1)):ℝ) * b ^ n) : a ≤ b := by
  rcases hb.eq_or_lt with z|p
  · have u := cap 1
    simpa only [← z,pow_one,mul_zero] using u
  rw [← div_le_one p]
  apply tensor_polynomial_remove (t := d)
  intro n
  rw [div_pow,div_le_iff₀ (pow_pos p _),Real.rpow_natCast]
  simpa only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_add,Nat.cast_one] using cap n

theorem reg_pin_pos (pb : B.PosSemidef) (pm : M.PosSemidef) (hh : 0 < h)
    (k : ∀ n (f : Space d → ℝ), Trial d n f → f M ≤ f 1 ^ (1-h) * f B ^ h) :
    M ≤ matPosRpow B h := by
  have pe : (matPosRpow B h).PosSemidef := by
    have e := posSemidef_self_mul_conjTranspose (matPosRpow B (h/2))
    rwa [(isPSD_matPosRpow pb.isHermitian _).1.eq,
      matPosRpow_mul_matPosRpow pb.isHermitian,add_halves] at e
  apply (test_order pm pe).mpr
  intro T pt
  apply reg_pin_remove (d := d) (expectation_positive pe pt)
  intro n
  rw [← reg_pin_power pm pt n,← reg_pin_power pe pt n,← moment_power_tensor pb h n]
  obtain ⟨G⟩ := tensor_splitting pb n
  apply reg_pin_split (tensor_positive pm n) G hh _ (tensor_positive pt n)
  intro U hu
  have e := k n (fun Z => expectation (matTensorPow Z n) U) ⟨U,hu,fun _ _ => rfl⟩
  rw [tensor_one] at e
  exact e

theorem reg_pin_zero (pm : M.PosSemidef) (B : Space d)
    (k : ∀ n (f : Space d → ℝ), Trial d n f → f M ≤ f 1 ^ (1-(0:ℝ)) * f B ^ (0:ℝ)) :
    M ≤ 1 := by
  apply (test_order pm PosSemidef.one).mpr
  intro T pt
  have t : Trial d 1 (fun Z => expectation Z T) := by
    refine ⟨matTensorPow T 1,tensor_positive pt _,fun Z _ => ?_⟩
    change expectation Z T = _
    rw [expectation,expectation,← word_mul,matTensorPow_trace,pow_one]
  simpa only [Real.rpow_zero,sub_zero,Real.rpow_one,mul_one] using k 1 _ t

theorem reg_pin (pb : B.PosDef) (pm : M.PosSemidef) (hh : h ∈ Icc (0:ℝ) 1)
    (k : ∀ n (f : Space d → ℝ), Trial d n f → f M ≤ f 1 ^ (1-h) * f B ^ h) :
    M ≤ matPosRpow B h := by
  rcases hh.1.eq_or_lt with e|e
  · subst h
    have a : matPosRpow B 0 = 1 := pb.isUnit.mul_right_cancel
      (by rw [Matrix.one_mul]; exact supportProj_mul_self_psd (moment_isPSD pb.posSemidef))
    rw [a]
    exact reg_pin_zero pm B k
  exact reg_pin_pos pb.posSemidef pm e k

end QuantumSpectral

#print axioms QuantumSpectral.reg_pin_label
#print axioms QuantumSpectral.reg_pin_split
#print axioms QuantumSpectral.reg_pin_power
#print axioms QuantumSpectral.reg_pin_remove
#print axioms QuantumSpectral.reg_pin_pos
#print axioms QuantumSpectral.reg_pin_zero
#print axioms QuantumSpectral.reg_pin
