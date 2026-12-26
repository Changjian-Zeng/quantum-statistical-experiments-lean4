import QuantumCommon.WinTenProof
import QuantumCommon.WinTenRows

noncomputable section
namespace QuantumCommon

namespace WinTen

theorem full : Covers 0 64 := by
  have h0_4 : Covers 0 4 := Covers.join
    (Covers.join (covers valid0) (covers valid1))
    (Covers.join (covers valid2) (covers valid3))
  have h4_8 : Covers 4 8 := Covers.join
    (Covers.join (covers valid4) (covers valid5))
    (Covers.join (covers valid6) (covers valid7))
  have h8_20 : Covers 8 20 := Covers.join
    (Covers.join (covers valid8) (covers valid9))
    (Covers.join (covers valid10) (covers valid11))
  have h20_48 : Covers 20 48 := Covers.join
    (Covers.join (covers valid12) (covers valid13))
    (Covers.join (covers valid14) (covers valid15))
  intro u hu hl hr
  exact Covers.join (Covers.join h0_4 h4_8) (Covers.join h8_20
    (Covers.join h20_48 (Covers.join (covers valid16) (covers valid17)))) hu hl hr

end WinTen

theorem winTen_low {u : ℝ} (hu : 0 < u) (hl : u ≤ 1/128) :
    WinBand 10 (fun i => binG (2^i * u) + binG (16*(2^i * u))) := by
  refine WinTen.full hu ?_ ?_
  · push_cast
    positivity
  · push_cast
    linarith

end QuantumCommon
