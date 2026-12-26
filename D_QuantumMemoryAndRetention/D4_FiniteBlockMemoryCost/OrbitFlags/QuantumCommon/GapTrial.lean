import QuantumCommon.GapList
import QuantumCommon.GapEffect
import QuantumCommon.GapProduct

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

open Real
open scoped Classical
variable {I B E F G : Type} [Fintype I] [Fintype B] [Fintype E] [Fintype F] [Fintype G]
    [DecidableEq E] [DecidableEq F] [DecidableEq G]
    {u : I → F → ℂ} {v : B → G → ℂ} {w z : I → ℝ} {a b : B → ℝ} {s e : ℝ}

def trialError {J : Type} [Fintype J] (u : I → F → ℂ) (p x : I → ℝ)
    (D : J → Matrix F F ℂ) (C : J → Finset ℝ) (H : ℝ) : ℝ :=
  ∑ j, ∑ i ∈ missed H x (fun _ => C j), p i * (star (u i) ⬝ᵥ (D j *ᵥ u i)).re

def trial (k : ℕ) (u : I → F → ℂ) (p x : I → ℝ) (e L : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (D : J → Matrix F F ℂ) (C : J → Finset ℝ),
    (∀ j, (D j).PosSemidef) ∧ (∑ j, D j) = 1 ∧ (∀ j, (C j).card ≤ k) ∧
    ∀ H, trialError u p x D C H ≤ 8 * exp 2 * exp (L - e * H)

theorem trial_error_eq (Φ : CPTPMap (F × G) E)
    (u : I → F → ℂ) (v : B → G → ℂ) (w z : I → ℝ) (a b : B → ℝ) (s : ℝ)
    (U W : ℝ) (C : Fin Φ.krausLen → ℝ → Finset ℝ)
    (D : Fin Φ.krausLen × B → Matrix F F ℂ)
    (hD : ∀ (f : F → ℂ) j r, (star f ⬝ᵥ (D (j,r) *ᵥ f)).re =
      a r * exp (s * b r) / W * ∑ t, ‖(Φ.kraus j *ᵥ fun q => f q.1 * v r q.2) t‖ ^ 2)
    (H : ℝ) :
    trialError u (fun i => w i * exp (s*z i) / U) z D (fun j => C j.1 (b j.2)) H =
      tailWeight Φ.kraus (gapProd u v) (fun i => w i.1 * a i.2)
        (fun i => z i.1 + b i.2) s H (fun i => z i.1) (fun i => b i.2) C / (U * W) := by
  unfold trialError tailWeight missed
  simp only [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro r _
  split
  · rw [hD, mul_add s, Real.exp_add]
    ring!
  · exact (zero_div _).symm

theorem trial_of_tail (Φ : CPTPMap (F × G) E) {U W L : ℝ}
    (hu : 0 < U) (hw : 0 < W)
    (hv : ∀ r, ∑ t, ‖v r t‖ ^ 2 = 1) (ha : ∀ r, 0 < a r)
    (hb : ∑ r, a r * exp (s * b r) = W)
    (C : Fin Φ.krausLen → ℝ → Finset ℝ)
    (hc : ∀ j x, (C j x).card ≤ k)
    (ht : ∀ H, tailWeight Φ.kraus (gapProd u v) (fun i => w i.1 * a i.2)
        (fun i => z i.1 + b i.2) s H (fun i => z i.1) (fun i => b i.2) C ≤
        8 * exp 2 * exp (-(e * H)) * (exp L * U * W)) :
    trial k u (fun i => w i * exp (s*z i) / U) z e L := by
  have hsum : ∑ r, a r * exp (s*b r) / W = 1 := by
    rw [← Finset.sum_div, hb, div_self hw.ne']
  obtain ⟨D,hd,hs,hh⟩ := gap_effect Φ v (fun r => a r * exp (s*b r) / W) hv
    (fun r => div_nonneg (mul_pos (ha r) (exp_pos _)).le hw.le) hsum
  refine ⟨Fin Φ.krausLen × B,inferInstance,D,fun j => C j.1 (b j.2),hd,hs,fun j => hc _ _,fun H => ?_⟩
  rw [trial_error_eq Φ u v w z a b s U W C D hh,div_le_iff₀ (mul_pos hu hw)]
  refine (ht H).trans_eq ?_
  rw [sub_eq_add_neg, exp_add]
  ring

end QuantumCommon
