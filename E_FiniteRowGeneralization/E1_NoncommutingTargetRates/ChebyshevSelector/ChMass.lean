import ChStep

namespace ChebyshevSelector
open Polynomial Finset Real
variable {m K L s n : ℕ}

variable {d : ℕ} {f g : ℝ[X]} {c : ℕ → ℝ[X]} {A r : ℝ}

scoped notation "BinMass" => (fun (c : ℕ → ℝ[X]) (s : ℕ) (t : ℝ) =>
  Polynomial.eval t (BinPoly s) * Polynomial.eval t (c s))

def MassCap (m K L : ℕ) (c : ℕ → ℝ[X]) (A : ℝ) : Prop :=
  ∀ s < L, ∀ t : ℝ, K ≤ t → t ≤ m → BinMass c s t ≤ 4^s*A

theorem forward_mass (hf : FilterPair m f g) (hs : s < L) (t : ℝ) :
    (BinPoly (s+1)).eval t * (MoveTo c g s).eval t =
      BinMass c s t * (1 - (Stay L f s).eval t) := by
  have hx := congrArg (Polynomial.eval t) (move_identity c hf hs)
  simp only [eval_mul,eval_sub,eval_one] at hx ⊢
  exact hx

theorem mass_step (h : Smooth m L d c) (hf : FilterPair m f g)
    (hLK : L ≤ K) (ha : 0 ≤ A) (hb : MassCap m K L c A)
    (hsq : ∀ x : ℝ, ((K:ℝ)-L) ≤ x → x ≤ m → (f.eval x)^2 ≤ r) :
    MassCap m K L (After L c f g) ((r+1/4)*A) := by
  intro s hs t ht hu
  have htl : (L:ℝ) ≤ t := (Nat.cast_le.mpr hLK).trans ht
  have hnn (i : ℕ) (hi : i ≤ L) : 0 ≤ BinMass c i t :=
    have he : (i:ℝ) ≤ t := (Nat.cast_le.mpr hi).trans htl
    mul_nonneg (bin_nonneg i he) (h.pos i hi t he hu)
  have hfwd : (BinPoly s).eval t *
      (Nat.casesOn (motive := fun _ => ℝ[X]) s 0 (MoveTo c g)).eval t ≤ 4^s*A/4 := by
    cases s with
    | zero => simpa using (show 0 ≤ A/4 by positivity)
    | succ i =>
      change (BinPoly (i+1)).eval t * (MoveTo c g i).eval t ≤ _
      rw [forward_mass hf (show i < L by omega),pow_succ]
      have hn : 0 ≤ (Stay L f i).eval t := by
        dsimp only
        split
        · rw [eval_pow]; exact sq_nonneg _
        · rw [eval_one]; exact zero_le_one
      exact (mul_le_of_le_one_right (hnn i (by omega)) (by linarith)).trans
        ((hb i (by omega) t ht hu).trans (by linarith))
  have hstay : (Stay L f s).eval t ≤ r := by
    rw [show Stay L f s = (f.comp (X - C (s:ℝ)))^2 from ite_eq_left hs,
      eval_pow,eval_comp,eval_sub,eval_X,eval_C]
    have hsl : (s:ℝ) ≤ L := by exact_mod_cast hs.le
    exact hsq _ (by linarith) (by linarith)
  have hr : 0 ≤ r := (sq_nonneg _).trans (hsq t (by linarith) hu)
  dsimp only
  rw [eval_add,mul_add,eval_mul (p := c s),← mul_assoc]
  have hle := mul_le_mul (hb s hs t ht hu) hstay
    (by simp only [hs,ite_true,eval_pow]; exact sq_nonneg _) (by positivity)
  exact (add_le_add hle hfwd).trans (by linarith)

theorem seed (m K L : ℕ) :
    ∃ c : ℕ → ℝ[X], Smooth m L 0 c ∧ MassCap m K L c 1 := by
  let c : ℕ → ℝ[X] := fun s => ite (s = 0) 1 0
  refine ⟨c,⟨?_,?_,?_⟩,?_⟩
  · simp [c,mul_ite]
  · intro s _ t _ _
    by_cases he : s = 0 <;> simp [c,he]
  · intro s _
    by_cases he : s = 0 <;> simp [c,he]
  intro s _ t _ _
  by_cases he : s = 0
  · simp [c,he]
  · simp [c,he]

end ChebyshevSelector
