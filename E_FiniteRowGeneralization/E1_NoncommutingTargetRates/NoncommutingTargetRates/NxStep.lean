import NxSheetReady

namespace NoncommutingTargetRates
open Matrix Filter ChebyshevSelector

theorem encoder_step : Step := by
  intro U Q T _ _ _ _ _ _ _ u V w hi child ρ hp
  let _ : Nonempty (U ⊕ Q) := ⟨Sum.inl u⟩
  obtain ⟨μ,hu,hu',hμ⟩ := w.gap hi
  obtain ⟨C,hC,hh⟩ := sheet_exists w hi
  obtain ⟨α,r,_,_,_,hr,_,ha⟩ := alpha_parameters (Fintype.card (U ⊕ Q))
    (Fintype.card T) Fintype.card_pos hu (zero_le_one.trans hC) hp
  obtain ⟨τ,ht,hc⟩ := child r hr
  obtain ⟨N,hN⟩ := eventually_atTop.mp hc
  obtain ⟨δ,hd,_,hw⟩ := ha τ ht
  refine ⟨δ,hd,?_⟩
  filter_upwards [hw,eventually_ge_atTop (2*N)] with m hw' hm
  intro l hl
  obtain ⟨A,L,h⟩ := hh m l
  exact sheet_ready u w hu hu' hμ ht hN hm (hw' l hl) h

end NoncommutingTargetRates
