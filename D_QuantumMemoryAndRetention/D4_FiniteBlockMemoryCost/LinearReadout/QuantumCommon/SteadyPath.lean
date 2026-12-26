import QuantumCommon.GapSandwich
import QuantumCommon.GapPinned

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

theorem path_order (Φ : CPTPMap F E) {U : Matrix F F ℂ} {T : Matrix E E ℂ}
    (hp : P.PosDef) (hq : Q.PosDef)
    (h0 : Φ.apply P ≤ R) (h1 : Φ.apply Q ≤ S) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hu : HasMean P Q s U) (ht : HasMean R S s T) :
    Φ.apply U ≤ T := by
  choose b V p l hb using fun j => branch_rows_exist (Φ.kraus j) hp hq
  let X := (Σ j, Fin (b j))
  let v' := fun x : X => (V x.1)ᵀ x.2
  let p' := fun x : X => p x.1 x.2
  let l' := fun x : X => l x.1 x.2
  have hv (x : X) : ∑ t, ‖v' x t‖ ^ 2 = 1 := (hb x.1).2.1 x.2
  have hp' (x : X) : 0 < p' x := (hb x.1).2.2.1 x.2
  have hm : ∑ x, (p' x : ℂ) • vecProj (v' x) ≤ R := by
    refine le_trans (le_of_eq ?_) h0
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun j _ => (hb j).2.2.2.2.1.symm
  have hn : ∑ x, ((p' x * exp (l' x) : ℝ) : ℂ) • vecProj (v' x) ≤ S := by
    refine le_trans (le_of_eq ?_) h1
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun j _ => (hb j).2.2.2.2.2.symm
  obtain ⟨Z,hz,hq'⟩ := gap_envelope_matrix hp' hm hn hs
  rw [Fintype.sum_sigma] at hq'
  have hz' : Z ≤ T := by
    have hh := hasMean_data (LinearMap.id (R := ℂ)) (fun X h => h) hz ht hs
    exact sub_nonneg.mp hh.nonneg
  refine le_trans ?_ (hq'.trans hz')
  unfold CPTPMap.apply CPMap.apply
  exact Finset.sum_le_sum fun j _ => gap_lower_matrix (hb j) hu hs

theorem path_definite {U : Matrix F F ℂ}
    (hp : P.PosDef) (hq : Q.PosDef) (hu : HasMean P Q s U) : U.PosDef := by
  obtain ⟨V,a,b,hv,_,_,rfl,rfl,rfl⟩ := hu
  have ha : (diagonal fun i => (a i:ℂ)).PosDef := hv.posDef_star_right_conjugate_iff.mp hp
  have hb : (diagonal fun i => (b i:ℂ)).PosDef := hv.posDef_star_right_conjugate_iff.mp hq
  apply hv.posDef_star_right_conjugate_iff.mpr
  apply Matrix.PosDef.diagonal
  intro i
  have h₁ : 0 < a i := by
    simpa using (Complex.pos_iff.mp (ha.diag_pos (i := i))).1
  have h₂ : 0 < b i := by
    simpa using (Complex.pos_iff.mp (hb.diag_pos (i := i))).1
  apply Complex.pos_iff.mpr
  refine ⟨?_, rfl⟩
  rw [Complex.ofReal_re]
  change 0 < edgeSeg (a i) (b i) s
  rw [edgeSeg,ite_eq_left ⟨h₁,h₂⟩]
  exact mul_pos h₁ (exp_pos _)

variable {m n r t : ℕ} {A : Fin 2 → Matrix (Fin r) (Fin r) ℂ}
    {B : Fin 2 → Matrix (Fin t) (Fin t) ℂ}

def segmentComparison (k n m : ℕ)
    (A : Fin 2 → Matrix (Fin r) (Fin r) ℂ) (B : Fin 2 → Matrix (Fin t) (Fin t) ℂ) : Prop :=
  ∃ b : ℕ, 0 < b ∧ ∃ W : Fin 2 → Matrix (Fin b) (Fin b) ℂ,
    (∀ i, (W i).PosDef) ∧
    ∃ Φ : CPTPMap ((Fin n → Fin r) × Fin b) ((Fin m → Fin t) × Fin b),
      (∀ j, (Φ.kraus j).rank ≤ k) ∧
      ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ P Q D,
        HasMean (A 0) (A 1) s P → HasMean (B 0) (B 1) s Q →
        HasMean (W 0) (W 1) s D →
        Φ.apply (tensorPowerMat P n ⊗ₖ D) ≤ tensorPowerMat Q m ⊗ₖ D

theorem segment_of_factor (ha : ∀ i, (A i).PosDef)
    (h : sharedFactor k n m A B) : segmentComparison k n m A B := by
  obtain ⟨b,hb,W,hw,Φ,hk,hh⟩ := h
  refine ⟨b,hb,W,hw,Φ,hk,?_⟩
  intro s hs P Q D hP hQ hD
  exact path_order Φ ((tensorPowerMat_posDef (ha 0) n).kronecker (hw 0))
    ((tensorPowerMat_posDef (ha 1) n).kronecker (hw 1)) (hh 0) (hh 1) hs
    (hasMean_tensor (gap_mean_power hP n) hD) (hasMean_tensor (gap_mean_power hQ m) hD)

theorem memory_segment {e : ℕ} [NeZero r] [NeZero a] [NeZero e]
    {X : Fin 2 → Matrix (Fin d) (Fin d) ℂ} {Y : Fin 2 → Matrix (Fin e) (Fin e) ℂ}
    {D : Fin 2 → Matrix (Fin a) (Fin a) ℂ}
    (hx : ∀ i, (X i).PosSemidef) (hy : ∀ i, (Y i).PosSemidef)
    (hd : ∀ i, (D i).PosSemidef) (hn : D 0 * D 1 ≠ 0)
    (hA : shortPair X A) (hB : shortPair Y B)
    (h : ViaMemory k (fun i => tensorPowerMat (X i) n ⊗ₖ D i)
      (fun i => tensorPowerMat (Y i) m ⊗ₖ D i)) :
    segmentComparison k n m A B :=
  segment_of_factor hA.1 (gap_pinned hx hy hd hn hA hB h)

end QuantumCommon
