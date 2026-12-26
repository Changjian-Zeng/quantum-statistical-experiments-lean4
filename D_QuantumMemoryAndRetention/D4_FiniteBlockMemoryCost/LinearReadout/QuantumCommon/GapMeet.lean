import QuantumCommon.GapEnvelope
import QuantumCommon.GapList

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

open Real
open scoped Classical
variable {I E F : Type} [Fintype I] [Fintype E] [DecidableEq E]
    [Fintype F] [DecidableEq F] {P Q : Matrix F F ℂ} {R S : Matrix E E ℂ}
    {u : I → F → ℂ} {w z : I → ℝ} {s e : ℝ}

theorem gap_high (Φ : CPTPMap F E)
    {b : Fin Φ.krausLen → ℕ} {V : (j : Fin Φ.krausLen) → Matrix E (Fin (b j)) ℂ}
    {p l : (j : Fin Φ.krausLen) → Fin (b j) → ℝ}
    (hb : ∀ j, branchRows (Φ.kraus j) P Q (V j) (p j) (l j))
    (h0 : Φ.apply P ≤ R) (h1 : Φ.apply Q ≤ S) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∑ j, ∑ i, p j i * exp (s * l j i) ≤ commonProfile R S s := by
  let X := (Σ j, Fin (b j))
  let v' := fun x : X => (V x.1)ᵀ x.2
  let p' := fun x : X => p x.1 x.2
  let l' := fun x : X => l x.1 x.2
  have hv (x : X) : ∑ t, ‖v' x t‖ ^ 2 = 1 := (hb x.1).2.1 x.2
  have hp (x : X) : 0 < p' x := (hb x.1).2.2.1 x.2
  have hm : ∑ x, (p' x : ℂ) • vecProj (v' x) ≤ R := by
    refine le_trans (le_of_eq ?_) h0
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun j _ => (hb j).2.2.2.2.1.symm
  have hn : ∑ x, ((p' x * exp (l' x) : ℝ) : ℂ) • vecProj (v' x) ≤ S := by
    refine le_trans (le_of_eq ?_) h1
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun j _ => (hb j).2.2.2.2.2.symm
  have h := gap_envelope hv hp hm hn hs
  rw [Fintype.sum_sigma] at h
  exact h

theorem gap_meet (Φ : CPTPMap F E) (x η : I → ℝ) (hz : ∀ i, z i = x i + η i)
    (hp : P.PosDef) (hq : Q.PosDef) (hk : ∀ j, (Φ.kraus j).rank ≤ k)
    (hP : P = ∑ i, (w i : ℂ) • vecProj (u i))
    (hQ : Q = ∑ i, ((w i * exp (z i) : ℝ) : ℂ) • vecProj (u i))
    (hs : 0 < s) (ht : s < 1) (he : e = min s (1-s))
    (hw : ∀ i, 0 ≤ w i)
    (h0 : Φ.apply P ≤ R) (h1 : Φ.apply Q ≤ S) :
    ∃ C : Fin Φ.krausLen → ℝ → Finset ℝ, (∀ j a, (C j a).card ≤ k) ∧
      ∀ H, tailWeight Φ.kraus u w z s H x η C ≤
        8 * exp 2 * exp (-(e * H)) * commonProfile R S s := by
  obtain ⟨b,V,p,l,hb,hc,hh⟩ := gap_list x η hz hp hq hk hP hQ hs ht he hw
  refine ⟨fun j => gapCenters e (l j),hc,fun H => (hh H).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (gap_high Φ hb h0 h1 ⟨hs.le,ht.le⟩) (by positivity)

end QuantumCommon
