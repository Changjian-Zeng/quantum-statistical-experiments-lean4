import QuantumCommon.GapProduce

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

open Real
open scoped Classical
variable {I E F J : Type} [Fintype I] [Fintype E] [Fintype F] [Fintype J]
    [DecidableEq F] {K : J → Matrix E F ℂ}
    {P Q : Matrix F F ℂ} {u : I → F → ℂ} {w z : I → ℝ} {s e : ℝ}

def tailWeight (K : J → Matrix E F ℂ) (u : I → F → ℂ) (w z : I → ℝ) (s H : ℝ)
    (x η : I → ℝ) (S : J → ℝ → Finset ℝ) : ℝ :=
  ∑ j, ∑ i ∈ missed H x (fun i => S j (η i)),
    w i * exp (s * z i) * (∑ t, ‖(K j *ᵥ u i) t‖ ^ 2)

theorem gap_list (x η : I → ℝ) (hz : ∀ i, z i = x i + η i)
    (hp : P.PosDef) (hq : Q.PosDef) (hk : ∀ j, (K j).rank ≤ k)
    (hP : P = ∑ i, (w i : ℂ) • vecProj (u i))
    (hQ : Q = ∑ i, ((w i * exp (z i) : ℝ) : ℂ) • vecProj (u i))
    (hs : 0 < s) (ht : s < 1) (he : e = min s (1-s))
    (hw : ∀ i, 0 ≤ w i) :
    ∃ (b : J → ℕ) (V : (j : J) → Matrix E (Fin (b j)) ℂ)
      (p l : (j : J) → Fin (b j) → ℝ),
      (∀ j, branchRows (K j) P Q (V j) (p j) (l j)) ∧
      (∀ j a, (gapCenters e (l j) a).card ≤ k) ∧
      ∀ H, tailWeight K u w z s H x η (fun j => gapCenters e (l j)) ≤
        8 * exp 2 * exp (-(e * H)) * ∑ j, ∑ i, p j i * exp (s * l j i) := by
  choose b V p l hb using fun j => branch_rows_exist (K j) hp hq
  have hh := fun j H => gap_one H x η hz hP hQ (hb j) hs ht he hw
  refine ⟨b,V,p,l,hb,fun j a => ((hh j 0).1 a).trans (hk j),?_⟩
  intro H
  unfold tailWeight
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => (hh j H).2

end QuantumCommon
