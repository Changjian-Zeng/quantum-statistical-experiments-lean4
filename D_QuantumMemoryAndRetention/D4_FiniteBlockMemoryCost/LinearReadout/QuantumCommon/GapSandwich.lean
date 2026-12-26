import QuantumCommon.GapLower
import QuantumCommon.GapMeet
import QuantumCommon.GapPrepare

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

theorem gap_sandwich (Φ : CPTPMap F E)
    {b : Fin Φ.krausLen → ℕ} {V : (j : Fin Φ.krausLen) → Matrix E (Fin (b j)) ℂ}
    {p l : (j : Fin Φ.krausLen) → Fin (b j) → ℝ}
    (hb : ∀ j, branchRows (Φ.kraus j) P Q (V j) (p j) (l j))
    (hp : P.PosDef) (hq : Q.PosDef)
    (h0 : Φ.apply P ≤ R) (h1 : Φ.apply Q ≤ S) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    commonProfile P Q s ≤ ∑ j, ∑ i, p j i * exp (s * l j i) ∧
    ∑ j, ∑ i, p j i * exp (s * l j i) ≤ commonProfile R S s := by
  refine ⟨?_,gap_high Φ hb h0 h1 hs⟩
  obtain ⟨M,hM⟩ := hasMean_exists hp.posSemidef hq.posSemidef s
  rw [← hasMean_trace hM hs, ← Φ.apply_trace M]
  unfold CPTPMap.apply CPMap.apply
  rw [Matrix.trace_sum,Complex.re_sum]
  exact Finset.sum_le_sum fun j _ => gap_lower (hb j) hM hs

theorem gap_data (Φ : CPTPMap F E)
    (hp : P.PosDef) (hq : Q.PosDef)
    (h0 : Φ.apply P ≤ R) (h1 : Φ.apply Q ≤ S) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    commonProfile P Q s ≤ commonProfile R S s := by
  choose b V p l hb using fun j => branch_rows_exist (Φ.kraus j) hp hq
  have ht := gap_sandwich Φ hb hp hq h0 h1 hs
  exact ht.1.trans ht.2
variable {G : Type} [Fintype G] [DecidableEq G] {A B : Matrix G G ℂ} {n m : ℕ}

theorem gap_compare [Nonempty G]
    (Φ : CPTPMap ((Fin n → F) × G) ((Fin m → E) × G))
    (hp : P.PosDef) (hq : Q.PosDef) (hr : R.PosDef) (hs : S.PosDef)
    (ha : A.PosDef) (hb : B.PosDef)
    (h0 : Φ.apply (tensorPowerMat P n ⊗ₖ A) ≤ tensorPowerMat R m ⊗ₖ A)
    (h1 : Φ.apply (tensorPowerMat Q n ⊗ₖ B) ≤ tensorPowerMat S m ⊗ₖ B)
    (ht : s ∈ Set.Icc (0:ℝ) 1) :
    commonProfile P Q s ^ n ≤ commonProfile R S s ^ m := by
  have h := gap_data Φ ((tensorPowerMat_posDef hp n).kronecker ha)
    ((tensorPowerMat_posDef hq n).kronecker hb) h0 h1 ht
  rw [gap_profile_power_aux hp hq ha hb n ht,
    gap_profile_power_aux hr hs ha hb m ht] at h
  exact le_of_mul_le_mul_right h (gap_profile_pos ha hb ht)

end QuantumCommon
