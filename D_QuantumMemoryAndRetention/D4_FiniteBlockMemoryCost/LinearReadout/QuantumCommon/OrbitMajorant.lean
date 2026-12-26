import QuantumCommon.OrbitChannel
import QuantumCommon.OrbitMass

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}
variable {F : Type} [Fintype F] [DecidableEq F]
variable {E : Type} [Fintype E] [DecidableEq E]

open Real
open scoped Classical

variable {I : Type*} {T G : Type} [Fintype T] [Fintype G]

/-- A single nonnegative vector dominates every test, for every parameter.
Its mass is bounded by the dimension of the quantum register. -/
theorem orbit_majorant (Φ : CPTPMap F E) (H : Matrix F G ℂ)
    (hH : (H * Hᴴ).trace = 1) (hk : ∀ j, (Φ.kraus j).rank ≤ k)
    (U : I → Matrix E E ℂ) (hu : ∀ i, (U i)ᴴ * U i = 1)
    (Z : I → Fin Φ.krausLen → Matrix E G ℂ)
    (hz : ∀ i j, ∃ W : Matrix F G ℂ, U i * Z i j = Φ.kraus j * W)
    {R : T → Matrix E E ℂ} (hr : ∀ x, (R x).PosSemidef) (hs : ∑ x, R x = 1) :
    ∃ b : T → ℝ, (∀ x, 0 ≤ b x) ∧ (∑ x, b x) ≤ (k:ℝ) ∧
    ∀ i (a : T → ℝ), (∀ x, 0 ≤ a x) → (∀ x, a x ≤ 1) → ∀ u : ℝ, 0 < u → u < 1 →
      (1-u) * (successField R a * (U i * Φ.apply (H * Hᴴ) * (U i)ᴴ)).trace.re ≤
        (∑ x, a x * b x) + (1/u-1) * ∑ j, ((Φ.kraus j * H - Z i j) *
          (Φ.kraus j * H - Z i j)ᴴ).trace.re := by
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
  obtain ⟨b,hb,hmass,hread⟩ := orbit_mass hr hs he hi hq
  refine ⟨b,hb,hmass.trans_le (orbit_label_bound hq hn (fun j =>
    (hP j).2.2.2.trans (hk j))),?_⟩
  intro i a ha hb' u hu' hu''
  obtain ⟨hm,hm'⟩ := success_effect hr hs ha hb'
  have hz' (j) : P j * (U i * Z i j) = U i * Z i j := by
    obtain ⟨W,hw'⟩ := hz i j
    rw [hw',← Matrix.mul_assoc,(hP j).2.2.1]
  have hd := orbit_distance_sum (Y := Y) (Z := Z i) (hu i) he hi hz'
  have hc : 0 ≤ 1/u-1 := sub_nonneg.mpr ((le_div_iff₀ hu').mpr (by simpa using hu''.le))
  rw [← hread]
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left hd hc) _)
  have ht' : U i * Φ.apply (H * Hᴴ) * (U i)ᴴ = ∑ j, X i j := by
    rw [hsum,Matrix.mul_sum,Matrix.sum_mul]
  rw [ht', Matrix.mul_sum,trace_sum, Complex.re_sum,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  exact (orbit_split (he j) (ht i j).1 hm hm' hu' hu'').trans
    (add_le_add_left (orbit_cap (he j) (hi j) (ht i j).1 hm (ht i j).2) _)

end QuantumCommon
