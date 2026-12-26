import QuantumCommon.BandInterior

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


open Real

variable {x y η L M β σ B E F w K t u c A : ℝ} {h : ℕ}

theorem band_top (hx : 0 < x) (hy : 0 < y) (hu : x^2+y^2=1) (hη : 0 < η)
    (hb : 0 < β) (hs : 0 < σ) (hB : 0 ≤ B) (hL : 0 < L) (M : ℝ) :
    ∃ U V : ℝ, 0 < U ∧ 0 < V ∧
    ∀ {h : ℕ} {E F w K t u c A : ℝ}, β ≤ K → 0 ≤ w →
    phaseTop x y η β σ B V U h E F w K t u c A →
    (E+β*w ≤ t ∧ t < E+β*h) ∧ (F+σ*w ≤ u ∧ u < F+σ*h) ∧
    ∀ i j : ℕ, E+β*i ∈ Set.Icc (t-K*w) t → F+σ*j ∈ Set.Icc (u-K*w) u →
      bandSpot x y η L M w c A h i j := by
  obtain ⟨U,V,hU,hV,ht⟩ := phase_top_spot hx hy hu hη hb hs hB hL M
  refine ⟨U,max V (B/(β*η)),hU,lt_of_lt_of_le hV (le_max_left _ _),?_⟩
  intro h E F w K t u c A hk hw htop
  have hw' := band_interior hx hy hu hη hb hk hw (le_max_right _ _) htop
  obtain ⟨hh,hr,hd,hm,hw'',hc⟩ := htop
  refine ⟨band_interior_row hb hη hh hw' hr.1.1.1,
    band_interior_row hs hη hh hw' hr.1.1.2,fun i j hi hj => ?_⟩
  exact ht hw ⟨hh,hr,hd,(le_max_left _ _).trans hm,hw'',hc⟩ hi hj

end QuantumCommon
