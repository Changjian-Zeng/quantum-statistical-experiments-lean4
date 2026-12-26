import SpectralCommute

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder

variable {I H : Type} [Fintype I] [LinearOrder I] [Fintype H] [DecidableEq H]
  {A B : Mat H} {d n : ℕ} {P Q : Mat (Fin d)}

open ZeroInterDuality

theorem quarter_recover (hp : P.PosSemidef) :
    matPosRpow P (1/4)^4 = P := by
  rw [show 4 = 2*2 by rfl,pow_mul,sq,sq,matPosRpow_mul_matPosRpow hp.isHermitian,
    matPosRpow_mul_matPosRpow hp.isHermitian]
  norm_num
  exact matPosRpow_one_eq_self (spectral_positive hp)

theorem half_pair_iff (hp : P.PosSemidef) (hq : Q.PosSemidef) :
    firstPower P Q (1/2) = squarePower P Q (1/2) ↔ Commute P Q := by
  let A := matPosRpow P (1/4)
  let B := matPosRpow Q (1/4)
  have ha : A.IsHermitian := (isPSD_matPosRpow hp.isHermitian _).1
  have hb : B.IsHermitian := (isPSD_matPosRpow hq.isHermitian _).1
  have e : firstPower P Q (1/2) - squarePower P Q (1/2) =
      ((A*B-B*A)ᴴ * (A*B-B*A)).trace.re / 2 := by
    rw [← sep_square_identity ha hb,firstPower,squarePower]
    unfold A B
    rw [sq (matPosRpow P _),sq (matPosRpow Q _),matPosRpow_mul_matPosRpow hp.isHermitian,
      matPosRpow_mul_matPosRpow hq.isHermitian]
    norm_num
  rw [← sub_eq_zero,e]
  constructor
  · intro hz
    have hc : Commute A B := by
      by_contra hn
      have hu : A*B - B*A ≠ 0 := sub_ne_zero.mpr hn
      have hp' := Matrix.posSemidef_conjTranspose_mul_self (A*B-B*A)
      have hne := mt trace_conjTranspose_mul_self_eq_zero_iff.mp hu
      have ht := (Complex.pos_iff.mp (lt_of_le_of_ne hp'.trace_nonneg (Ne.symm hne))).1
      exact (half_pos ht).ne' hz
    have h := hc.pow_pow 4 4
    unfold A B at h
    rwa [quarter_recover hp,quarter_recover hq] at h
  intro h
  have hc : Commute A B :=
    (positive_power_commute hq.isHermitian (positive_power_commute hp.isHermitian h _).symm _).symm
  rw [hc.eq,sub_self,Matrix.mul_zero,trace_zero,Complex.zero_re,zero_div]

def FoldMoments (F : WordFold d n) : Prop :=
  ∀ P Q : Mat (Fin d), P.PosSemidef → Q.PosSemidef →
    ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      squarePower (F.forward.apply (tensorPowerMat P n)) (F.forward.apply (tensorPowerMat Q n)) s =
        (squarePower P Q s)^n ∧
      firstPower (F.forward.apply (tensorPowerMat P n)) (F.forward.apply (tensorPowerMat Q n)) s =
        (firstPower P Q s)^n

def FoldCommutes (F : WordFold d n) : Prop :=
  ∀ P Q : Mat (Fin d), P.PosSemidef → Q.PosSemidef → Commute P Q →
    Commute (F.forward.apply (tensorPowerMat P n)) (F.forward.apply (tensorPowerMat Q n))

theorem fold_commutes {F : WordFold d n} (h : FoldMoments F) : FoldCommutes F := by
  intro P Q hp hq hc
  obtain ⟨h1,h2⟩ := h P Q hp hq (1/2) (by norm_num) (by norm_num)
  rw [← half_pair_iff (folded_power_psd F hp) (folded_power_psd F hq),h1,h2,
    (half_pair_iff hp hq).mpr hc]

theorem fold_commute_iff {F : WordFold d n} (h : FoldMoments F) (hn : 0 < n)
    (hp : P.PosSemidef) (hq : Q.PosSemidef) :
    Commute (F.forward.apply (tensorPowerMat P n)) (F.forward.apply (tensorPowerMat Q n)) ↔
      Commute P Q := by
  refine ⟨fun hc => ?_,fold_commutes h P Q hp hq⟩
  obtain ⟨h1,h2⟩ := h P Q hp hq (1/2) (by norm_num) (by norm_num)
  have he := (half_pair_iff (folded_power_psd F hp) (folded_power_psd F hq)).mpr hc
  rw [h1,h2] at he
  have h0 : 0 ≤ firstPower P Q (1/2) := by
    rw [first_as_second hp.isHermitian hq.isHermitian]
    exact schattenNormPow_nonneg _ _
  have h3 : 0 ≤ squarePower P Q (1/2) := by
    rw [square_as_fourth hp.isHermitian hq.isHermitian]
    exact schattenNormPow_nonneg _ _
  apply (half_pair_iff hp hq).mp
  rcases lt_trichotomy (firstPower P Q (1/2)) (squarePower P Q (1/2)) with ht|ht|ht
  · exact False.elim ((pow_lt_pow_left₀ ht h0 hn.ne').ne he)
  · exact ht
  exact False.elim ((pow_lt_pow_left₀ ht h3 hn.ne').ne he.symm)

theorem folded_commuting_exists (hd : 0 < d) (n : ℕ) :
    ∃ F : WordFold d n, HasMoment F ∧ HasSquare F ∧ FoldMoments F ∧ FoldCommutes F := by
  obtain ⟨F,hF⟩ := folded_both_closed hd n
  exact ⟨F,fun P Q hp hq s hs ht =>
    (hF P Q hp.posSemidef hq.posSemidef s hs.le ht.le).2,fun P Q hp hq s hs ht =>
    (hF P Q hp.posSemidef hq.posSemidef s hs.le ht.le).1,hF,fold_commutes hF⟩

end MultipleDecisions
