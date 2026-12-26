import PinOrdLimitScale

noncomputable section
namespace PinOrd
open Matrix QuantumCommon QCert MeasureTheory Topology Filter Set
open scoped Matrix.Norms.Frobenius ComplexConjugate
set_option maxHeartbeats 1800000

open Real BlockDiagMemory
open scoped MatrixOrder ComplexOrder
variable {D : Type} [Fintype D] [DecidableEq D] {B : Sq D}

theorem power_spectral (U : Rot D) (d : D → ℝ) (n : ℕ) :
    tensorPowerMat (spectral U d) n =
      spectral (⟨wordRep n U,word_iso n U,word_coiso n U⟩ : Rot (Fin n → D))
        (likelihood d n) := by
  have a : tensorPowerMat (Matrix.diagonal (fun i => (d i:ℂ))) n =
      Matrix.diagonal (fun i => (likelihood d n i:ℂ)) := by
    ext i j : 1
    rw [tensorPowerMat_apply]
    by_cases h : i = j
    · subst j
      simp only [likelihood,diagonal_apply_eq,Complex.ofReal_prod]
    · obtain ⟨k,hk⟩ := Function.ne_iff.mp h
      rw [diagonal_apply_ne _ h]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (diagonal_apply_ne _ hk)
  simp only [spectral,wordRep,← tensorPowerMat_mul,a,tensorPowerMat_conjTranspose]

theorem typical_window (hp : B.PosDef) (ht : B.trace = 1) {β : ℝ} (hb : 0 < β) :
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ ∀ n : ℕ, ∃ E : Sq (Fin n → D),
      Window (tensorPowerMat B n) E (exp ((-entropy hp.1.eigenvalues-β)*n))
        (exp ((-entropy hp.1.eigenvalues+β)*n)) ∧
      1 - exp (-r*n) - exp (-s*n) ≤ (tensorPowerMat B n * E).trace.re := by
  let U : Rot D := hp.1.eigenvectorUnitary
  let d := hp.1.eigenvalues
  have e : B = spectral U d := hp.1.spectral_theorem
  have m : ∑ i, d i = 1 := by rw [← spectral_trace U,← e,ht,Complex.one_re]
  obtain ⟨r,s,f,g,t⟩ := tilt_mass hp.eigenvalues_pos m hb
  refine ⟨r,s,f,g,fun n => ?_⟩
  have a := congrArg (fun M => tensorPowerMat M n) e
  change tensorPowerMat B n = tensorPowerMat (spectral U d) n at a
  rw [power_spectral] at a
  rw [a]
  refine ⟨_,window_mask _ _ _ _,?_⟩
  rw [mask,spectral_mul,spectral_trace]
  exact t n

theorem typical (hp : B.PosDef) (ht : B.trace = 1) {β : ℝ} (hb : 0 < β) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ∃ Q E : Sq (Fin n → D),
      Window (universal D n) Q (exp ((-entropy hp.1.eigenvalues-β/2)*n)/2)
        (exp ((-entropy hp.1.eigenvalues+β)*n)) ∧
      Window (tensorPowerMat B n) E (exp ((-entropy hp.1.eigenvalues-β/2)*n))
        (exp ((-entropy hp.1.eigenvalues+β/2)*n)) ∧
      (∀ A : Sq D, Commute Q (tensorPowerMat A n)) ∧
      Q.trace.re ≤ exp ((entropy hp.1.eigenvalues+2*β)*n) ∧
      (∀ R : Sq D, IsQuantumState R → Q * tensorPowerMat R n * Q ≤
        exp ((-entropy hp.1.eigenvalues+β)*n) • (1 : Sq _)) ∧
      1 - exp (-ε*n) ≤ (tensorPowerMat B n * (Q*E)).trace.re := by
  let k := Fintype.card D ^ 2
  let H := entropy hp.1.eigenvalues
  obtain ⟨r,s,hr,hs,t⟩ := typical_window hp ht (half_pos hb)
  obtain ⟨ε,hε,f⟩ := mass_scale k hb hr hs
  refine ⟨ε,hε,?_⟩
  filter_upwards [rank_scale k H hb,f] with n y z
  obtain ⟨E,j,g⟩ := t n
  have v : exp ((-H-β/2)*n)/2 ≤ exp ((-H+β)*n) :=
    (half_le_self (exp_pos _).le).trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)))
  have a : IsQuantumState B := ⟨hp.posSemidef,ht⟩
  have p := (universal_positive D n).posSemidef
  obtain ⟨Q,q,b⟩ := j.cover (tensorPowerMat_isQuantumState a n).1 (universal_bound a n) p
    (universal_commute B n) (exp_pos _) (exp_pos _).le v
  refine ⟨Q,E,q,j,fun A => (q.center _ (universal_commute A n).symm).symm,
    y _ ((q.dimension p).trans (universal_trace D n)),
    fun R h => q.capped (universal_bound h n) (exp_pos _).le,?_⟩
  refine le_trans ?_ b
  rw [← exp_sub,show (-entropy hp.1.eigenvalues+β/2)*n - (-H+β)*n =
    -(β/2)*n by unfold H; ring]
  have w := mul_le_mul_of_nonneg_left (universal_trace D n) (exp_pos (-(β/2)*n)).le
  unfold k at z
  linarith

end PinOrd
#print axioms PinOrd.power_spectral
#print axioms PinOrd.typical_window
#print axioms PinOrd.typical
