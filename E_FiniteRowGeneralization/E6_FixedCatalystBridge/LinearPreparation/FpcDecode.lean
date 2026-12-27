import FpcSignal
import FpcCal
import FpcInverse
import FpcAmp

namespace LinearPreparation
open Matrix QuantumCommon QCert BlockDiagMemory CatalyticStructure CriticalBlockStructure
open scoped MatrixOrder ComplexOrder Kronecker

variable {T G : Type} [Fintype T] [Nonempty T] [DecidableEq T] [Fintype G] [DecidableEq G]

/-- Exact correction after an imperfect classical decision. -/
theorem noise_decode {W : Type} [Fintype W] [DecidableEq W] (p : T → W → ℝ) (g : W → T)
    (hp : ∀ i x, 0 ≤ p i x) (hs : ∀ i, ∑ x, p i x = 1)
    {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1/4)
    (herr : ∀ i, (∑ x, if g x = i then 0 else p i x) ≤ e)
    {K : T → Sq G} (hk : ∀ i, IsQuantumState (K i))
    {c : ℝ} (dom : ∀ i j, K i ≤ (c:ℂ) • K j)
    (hsmall : (Fintype.card T : ℝ) * (4 * e) * c ≤ 1) :
    Exact (fun i => diagonal (fun x => (p i x : ℂ))) K := by
  obtain ⟨R,hr,hsum,hl⟩ := noise_inverse p g hp hs he he' herr
  apply (diagonal_exact_iff (fun i x => (p i x : ℂ)) K).mpr
  refine ⟨fun x => ∑ j, (R (g x) j : ℂ) • K j,
    fun x => calibrated_state hk he hsmall dom R hsum hl (g x),?_⟩
  intro i
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Complex.ofReal_mul, ← Complex.ofReal_sum,hr]
  simp [ite_smul]

theorem amplified_decode (q : T → T → ℝ) (hp : ∀ i j, 0 < q i j)
    (hs : ∀ i, ∑ j, q i j = 1)
    (hb : ∀ i j, i ≠ j → ∀ a, q i a * q j a ≤ (1 / (2 * (Fintype.card T : ℝ))) ^ 2)
    {K : T → Sq G} (hk : ∀ i, IsQuantumState (K i))
    {c : ℝ} (dom : ∀ i j, K i ≤ (c:ℂ) • K j)
    (l : ℕ) (hl : (1/2 : ℝ)^l ≤ 1/4)
    (hsmall : (Fintype.card T : ℝ) * (4 * (1/2 : ℝ)^l) * c ≤ 1) :
    Exact (fun i => tensorPowerMat (diagonal fun j => (q i j : ℂ)) l) K := by
  obtain ⟨g,hg,herr⟩ := noise_amplify q hp hs hb l
  let p (i : T) (x : Fin l → T) := ∏ t, q i (x t)
  have hpos (i : T) (x : Fin l → T) : 0 ≤ p i x :=
    Finset.prod_nonneg fun t _ => (hp i (x t)).le
  have h := noise_decode p g hpos hg (by positivity) hl herr hk dom hsmall
  have hq : (fun i => tensorPowerMat (diagonal fun j => (q i j : ℂ)) l) =
      (fun i => diagonal (fun x => (p i x : ℂ))) := funext fun i => letter_tensor (q i) l
  rw [hq]
  exact h

end LinearPreparation
