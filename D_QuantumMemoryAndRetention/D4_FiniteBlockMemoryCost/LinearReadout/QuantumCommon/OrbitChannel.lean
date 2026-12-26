import QuantumCommon.OrbitFinite
import QuantumCommon.OrbitRange
import QuantumCommon.OrbitDistance

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}
variable {F : Type} [Fintype F] [DecidableEq F]
variable {E : Type} [Fintype E] [DecidableEq E]

open Real
open scoped Classical

variable {I T G : Type} [Fintype I] [Fintype T] [Fintype G]

/-- Test and approximation use the same rotated output of each branch.
The output index may include an auxiliary register. -/
theorem orbit_channel (Φ : CPTPMap F E) (H : Matrix F G ℂ)
    (hH : (H * Hᴴ).trace = 1) (hk : ∀ j, (Φ.kraus j).rank ≤ k)
    (U : I → Matrix E E ℂ) (hu : ∀ i, (U i)ᴴ * U i = 1)
    (Z : I → Fin Φ.krausLen → Matrix E G ℂ)
    (hz : ∀ i j, ∃ W : Matrix F G ℂ, U i * Z i j = Φ.kraus j * W)
    {R : T → Matrix E E ℂ} {a : I → T → ℝ} {p : I → ℝ} {L : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hr : ∀ x, (R x).PosSemidef) (hs : ∑ x, R x = 1)
    (ha : ∀ i x, 0 ≤ a i x) (hb : ∀ i x, a i x ≤ 1)
    (hL : 0 ≤ L) (hl : ∀ x, ∑ i, p i * a i x ≤ L)
    (hw : 15/16 ≤ ∑ i, p i * (successField R (a i) *
      (U i * Φ.apply (H * Hᴴ) * (U i)ᴴ)).trace.re)
    (hd : (∑ i, p i * ∑ j, ((Φ.kraus j * H - Z i j) *
      (Φ.kraus j * H - Z i j)ᴴ).trace.re) ≤ 1/16) :
    (Real.sqrt (15/16) - 1/4)^2 ≤ L * (k:ℝ) ∧ 1/2 < L * (k:ℝ) := by
  choose P hP using fun j => orbit_range (Φ.kraus j)
  have he := fun j => (hP j).1
  have hi := fun j => (hP j).2.1
  let Y := fun j => Φ.kraus j * H
  let D := fun j => Y j * (Y j)ᴴ
  let X := fun i j => U i * D j * (U i)ᴴ
  let q := fun j => (D j).trace.re
  have hD (j) : D j = Φ.kraus j * (H * Hᴴ) * (Φ.kraus j)ᴴ := by
    simp only [D,Y,conjTranspose_mul,Matrix.mul_assoc]
  have hsum : Φ.apply (H * Hᴴ) = ∑ j, D j := by
    simp_rw [hD]
    rfl
  have hq (j) : 0 ≤ q j :=
    (Complex.le_def.mp (Matrix.posSemidef_self_mul_conjTranspose (Y j)).trace_nonneg).1
  have hn : ∑ j, q j = 1 := by
    unfold q
    rw [← Complex.re_sum,← trace_sum,← hsum,Φ.apply_trace,hH,Complex.one_re]
  have ht (i j) : (X i j).PosSemidef ∧ (X i j).trace.re = q j := by
    unfold X q
    rw [hD]
    obtain ⟨h1,h2⟩ := orbit_rotate (Φ.kraus j) (U i) _ (hu i)
      (Matrix.posSemidef_self_mul_conjTranspose H)
    exact ⟨h1,congrArg Complex.re h2⟩
  have hscore : 15/16 ≤ orbitScore p (fun i => successField R (a i)) X := by
    simpa only [orbitScore, X, hsum,Matrix.mul_sum,Matrix.sum_mul,trace_sum,Complex.re_sum] using hw
  have hleak : orbitLeak p P X ≤ 1/16 := by
    refine le_trans (Finset.sum_le_sum ?_) hd
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hp i)
    apply orbit_distance_sum (Y := Y) (Z := Z i) (hu i) he hi
    intro j
    obtain ⟨W,hw'⟩ := hz i j
    rw [hw',← Matrix.mul_assoc,(hP j).2.2.1]
  obtain ⟨h₁,h₂⟩ := orbit_finite hp hr hs ha hb hl he hi (fun i j => (ht i j).1)
    hq (fun i j => (ht i j).2) hscore hleak
  have hbd := mul_le_mul_of_nonneg_left
    (orbit_label_bound hq hn (fun j => (hP j).2.2.2.trans (hk j))) hL
  exact ⟨h₁.trans hbd,h₂.trans_le hbd⟩

end QuantumCommon
