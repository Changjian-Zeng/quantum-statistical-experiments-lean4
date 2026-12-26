import QuantumCommon.WinBase
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


structure WinControl (k : ℕ) (F : ℝ → ℝ) : Prop where
  mono : ∀ x y, 0 < x → x ≤ y → F x ≤ F y
  band : ∀ x, 0 < x → WinBand k (fun i => F (2^i*x))

theorem winG_mono (x y : ℝ) (hx : 0 < x) (h : x ≤ y) : binG x ≤ binG y := by
  have hy := hx.trans_le h
  unfold binG
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem winGap {k : ℕ} {f : ℕ → ℝ} (h : ∀ i, i ≤ k → 0 < f i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, i ≤ k → δ ≤ f i := by
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image (Finset.range (k+1)) f
    ⟨0,Finset.mem_range.mpr (by omega)⟩
  exact ⟨f i,h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),fun j hj =>
    hmin j (Finset.mem_range.mpr (by omega))⟩

variable {U V I : Type} [Fintype U] [Fintype V] [DecidableEq I] {k K : ℕ}

omit [DecidableEq I] in
theorem winTransfer {A : U → Sq I} {B : V → Sq I}
    (hA : ∀ i, (A i).PosSemidef) (hB : ∀ i, (B i).PosSemidef)
    (hs : ∑ i, A i = ∑ i, B i) (hp : (∑ i, B i).PosDef)
    {F : ℝ → ℝ} (hF : WinControl k F)
    {x : U → ℝ} {y : V → ℝ} {a : U → ℕ} {b : V → ℕ} {r t : ℝ}
    (hy : ∀ i, 0 < y i) (hr : 0 < r) (ht : 0 < t)
    (ha : ∀ i, a i ≤ k) (hb : ∀ i, b i ≤ k)
    (hx₀ : ∀ i, 2^a i * r ≤ x i) (hy₀ : ∀ i, y i ≤ 2^b i * r)
    (hi : BinInterval A B a b) :
    (binEval A (fun i => F (x i*t)) - binEval B (fun i => F (y i*t))).PosDef := by
  obtain ⟨z,α,β,hz,hz',hβ,h⟩ := hF.band (r*t) (by positivity)
  obtain ⟨δ,hδ,hgap⟩ := winGap (k := k)
    (f := fun i => α + β * binSum z (i+1) - F (2^i*(r*t)))
    (fun i h' => sub_pos.mpr (h i h').2)
  refine binEval_transfer hA hB hs hp (hi z hz hz') (u := α) hβ.le hδ ?_ ?_
  · intro i
    refine (h (a i) (ha i)).1.le.trans (hF.mono _ _ (by positivity) ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hx₀ i) ht.le
  · intro i
    have hv : F (y i*t) ≤ F (2^(b i)*(r*t)) := by
      apply hF.mono _ _ (mul_pos (hy i) ht)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hy₀ i) ht.le
    linarith only [hv,hgap _ (hb i)]

theorem winGram [DecidableEq U] {A : Sq U} (h : A.PosDef)
    {J : Matrix U I ℂ} (hj : Jᴴ * J = 1) :
    ∑ i, binEffects ((h.1.eigenvectorUnitary : Sq U)ᴴ * J) i = 1 := by
  have e : (h.1.eigenvectorUnitary : Sq U) * (h.1.eigenvectorUnitary : Sq U)ᴴ = 1 :=
    Unitary.coe_mul_star_self _
  rw [binEffects_sum, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ _ J, e, Matrix.one_mul, hj]

variable [DecidableEq U] [DecidableEq V] {A : Sq U} {B : Sq V}
  {J : Matrix U I ℂ} {L : Matrix V I ℂ}

def winEval {D : Type} [Fintype D] [DecidableEq D] {X : Sq D} (h : X.PosDef)
    (Y : Matrix D I ℂ) (F : ℝ → ℝ) (t : ℝ) :=
  binEval (binEffects ((h.1.eigenvectorUnitary : Sq D)ᴴ * Y))
    (fun i => F ((h.1.eigenvalues i)⁻¹*t))

theorem winScreen {F : ℝ → ℝ} (hc : WinControl k F) (hk : K ≤ k)
    (hA : A.PosDef) (hB : B.PosDef) (hj : Jᴴ * J = 1) (hl : Lᴴ * L = 1)
    (h : BinScreen A B J L K) {t : ℝ} (ht : 0 < t) :
    (winEval hA J F t - winEval hB L F t).PosDef := by
  obtain ⟨_,_,a,b,r,hr,ha,hb,hx,hy,hi⟩ := h
  exact winTransfer (binEffects_psd _) (binEffects_psd _)
    ((winGram hA hj).trans (winGram hB hl).symm)
    (by rw [winGram hB hl]; exact PosDef.one) hc
    (fun i => inv_pos.mpr (hB.eigenvalues_pos i)) hr ht
    (fun i => (ha i).trans hk) (fun i => (hb i).trans hk) hx hy hi
end QuantumCommon
