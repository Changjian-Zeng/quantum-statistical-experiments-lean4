import QuantumCommon.GapSandwich
import QuantumCommon.GapTrial

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

open Real
open scoped Classical
variable {E F G : Type} [Fintype E] [Fintype F] [Fintype G]
    [DecidableEq E] [DecidableEq F] [DecidableEq G]
    {P Q : Matrix F F ℂ} {R S : Matrix E E ℂ} {A B : Matrix G G ℂ}
    {v : F → F → ℂ} {w z : F → ℝ} {s : ℝ} {n m : ℕ}

def profileLoss (P Q : Matrix F F ℂ) (R S : Matrix E E ℂ) (n m : ℕ) (s : ℝ) : ℝ :=
  (m : ℝ) * log (commonProfile R S s) - (n : ℝ) * log (commonProfile P Q s)

theorem profile_loss_exp [Nonempty F] [Nonempty E]
    (hp : P.PosDef) (hq : Q.PosDef) (hr : R.PosDef) (hs : S.PosDef)
    (ht : s ∈ Set.Icc (0:ℝ) 1) (n m : ℕ) :
    exp (profileLoss P Q R S n m s) * commonProfile P Q s ^ n = commonProfile R S s ^ m := by
  have hx := gap_profile_pos hp hq ht
  have hy := gap_profile_pos hr hs ht
  rw [profileLoss,exp_sub,exp_nat_mul,exp_nat_mul,exp_log hx,exp_log hy,
    div_mul_cancel₀ _ (pow_pos hx n).ne']

theorem profile_loss_nonneg [Nonempty F] [Nonempty E]
    (hp : P.PosDef) (hq : Q.PosDef) (hr : R.PosDef) (hs : S.PosDef)
    (ht : s ∈ Set.Icc (0:ℝ) 1)
    (h : commonProfile P Q s ^ n ≤ commonProfile R S s ^ m) :
    0 ≤ profileLoss P Q R S n m s := by
  apply Real.exp_le_exp.mp
  rw [exp_zero]
  apply le_of_mul_le_mul_right _ (pow_pos (gap_profile_pos hp hq ht) n)
  rw [one_mul,profile_loss_exp hp hq hr hs ht]
  exact h

theorem gap_word_trial [Nonempty F] [Nonempty E] [Nonempty G]
    (Φ : CPTPMap ((Fin n → F) × G) ((Fin m → E) × G))
    (hp : P.PosDef) (hq : Q.PosDef) (hr : R.PosDef) (hs : S.PosDef)
    (ha : A.PosDef) (hb : B.PosDef)
    (h0 : Φ.apply (tensorPowerMat P n ⊗ₖ A) ≤ tensorPowerMat R m ⊗ₖ A)
    (h1 : Φ.apply (tensorPowerMat Q n ⊗ₖ B) ≤ tensorPowerMat S m ⊗ₖ B)
    (hk : ∀ j, (Φ.kraus j).rank ≤ k) (hl : pureLabels P Q v w z)
    (h2 : 0 < s) (h3 : s < 1) :
    trial k (@gapWord F n v) (@gapWordWeight F n (tiltedLaw w z s (commonProfile P Q s)))
      (@gapWordSlope F n z) (min s (1-s)) (profileLoss P Q R S n m s) := by
  have hi : s ∈ Set.Icc (0:ℝ) 1 := ⟨h2.le,h3.le⟩
  obtain ⟨_,hw,hP,hQ,_⟩ := hl
  obtain ⟨u,a,b,hu,hv,hA,hB,ht⟩ := gap_source ha hb
  obtain ⟨hf,hg⟩ := gap_prod_rows (gap_word_first hP n) (gap_word_second hQ n) hA hB
  obtain ⟨C,hc,hm⟩ := gap_meet Φ
    (fun i : (Fin n → F) × G => gapWordSlope z i.1)
    (fun i => b i.2) (fun _ => rfl)
    ((tensorPowerMat_posDef hp n).kronecker ha) ((tensorPowerMat_posDef hq n).kronecker hb)
    hk hf hg h2 h3 rfl (fun i => (mul_pos (gap_word_pos hw i.1) (hv i.2)).le) h0 h1
  have hpi : (@gapWordWeight F n (tiltedLaw w z s (commonProfile P Q s))) =
      fun i => gapWordWeight w i * exp (s * gapWordSlope z i) / commonProfile P Q s ^ n :=
    funext (tilted_word _ _ _ _)
  rw [hpi]
  refine trial_of_tail Φ (pow_pos (gap_profile_pos hp hq hi) n) (gap_profile_pos ha hb hi)
    hu hv (ht s hi) C hc ?_
  intro H
  rw [profile_loss_exp hp hq hr hs hi, ← gap_profile_power_aux hr hs ha hb m hi]
  exact hm H

end QuantumCommon
