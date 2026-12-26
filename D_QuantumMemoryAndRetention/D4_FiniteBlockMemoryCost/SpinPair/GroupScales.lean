import ScaleAbsorption

noncomputable section
namespace GroupScales
open Finset GroupSampling GroupDifference GroupWidth GroupLocality
open scoped InnerProductSpace

variable {m n : ℕ} [NeZero m] [NeZero n] {D E : Type} [Fintype D] [Nonempty D]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {S : Fin m → Submodule ℂ E} {T : Fin n → Submodule ℂ E}
  {c d N ε β C k s : ℝ} {w : D → ℝ} {R : Fin m → Fin n → ℝ} {X : Fin m → Fin n → ℂ}

theorem scaled_profile (hn : 1 ≤ N) (hc : 0 < c) (he : 0 < ε) (hb : 0 < β)
    (hC : 0 ≤ C) (hs : 0 ≤ s)
    (hd : scaleStart c ε β C k s * Real.log (N+1) ≤ d)
    (a b : D → Fin ⌊ε*d⌋₊) (U : D → Fin (m+1) → E) (V : D → Fin (n+1) → E)
    (mix : ∀ i j, 0 ≤ mixed R i j) (l : ∀ i, 0 < R i 0) (u : ∀ j, 0 < R 0 j)
    (profile : ∀ i j, R i j ≤ Real.exp (-(c*d*Real.sqrt (N^(-(2:ℝ)/3)+(i.val+(j.val:ℝ))/N))))
    (cu : ∀ z, Contracting (segment m (a z)) (U z)) (cv : ∀ z, Contracting (segment n (b z)) (V z))
    (su : ∀ z i, U z (segment m (a z) i) ∈ S i) (sv : ∀ z j, V z (segment n (b z) j) ∈ T j)
    (hw : ∀ z, 0 ≤ w z) (tot : ∑ z, w z = 1)
    (nz : ∀ i j, jointAverage (fun z => segment m (a z)) (fun z => segment n (b z)) U V w i j ≠ 0)
    (e : ∀ i j, X i j / jointAverage (fun z => segment m (a z)) (fun z => segment n (b z))
      U V w i j = (R i j : ℂ)) :
    let r := max (1/2) (R 0 0)
    let K := cornerWidth (fun z => segment m (a z)) (fun z => segment n (b z)) R r
    let tail := C * (N+1)^k * Real.exp (-β*d)
    0 < ⌊ε*d⌋₊ ∧ (ε/2)*d ≤ (⌊ε*d⌋₊ : ℝ) ∧ (⌊ε*d⌋₊ : ℝ) ≤ ε*d ∧
    (K : ℝ) ≤ (8 + 64/(c^2*ε)) * (1+N/d^3) ∧
    gapFactor c * min 1 (d/N^((1:ℝ)/3)) ≤ 1-r ∧
    tail ≤ (1-r) * (N+1)^(-s) ∧ tail ≤ 1-r ∧ tail ≤ (N+1)^(-s) ∧
    LocalRealizes S T X r r K := by
  have n0 : 0 < N := by linarith
  have d0 : 0 < d := zero_lt_one.trans_le (scale_initial hn he hd).1
  obtain ⟨pp,lo,hi⟩ := scale_rounding hn he hd
  have h := profile_locality a b U V mix l u hc d0 n0 (half_pos he) lo
    (t := N ^ (-(2:ℝ)/3)) (by positivity) profile cu cv su sv hw tot nz e
  have margin := (scale_margin n0.le hc d0.le).trans h.1
  obtain ⟨mul,dec,fit⟩ := scale_absorption hn hc he hb hC hs hd
  exact ⟨pp,lo,hi,scale_width h.2.1,margin,
    mul.trans (mul_le_mul_of_nonneg_right margin (by positivity)),fit.trans margin,dec,h.2.2⟩

end GroupScales
