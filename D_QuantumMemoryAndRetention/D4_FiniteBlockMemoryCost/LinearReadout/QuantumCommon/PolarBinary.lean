import QuantumCommon.PolarOptional
import QuantumCommon.SupportExact

/-! Binary self-delivery for finite nonempty alphabets. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped Kronecker ComplexOrder MatrixOrder

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype α] [DecidableEq α] [Nonempty α] {k l m n : ℕ}
    {X : Fin 2 → Matrix ι ι ℂ} {D : Fin 2 → Matrix α α ℂ}

theorem binary_cancel_finite (hx : ∀ i, (X i).PosSemidef) (hd : ∀ i, (D i).PosSemidef)
    (hn : D 0 * D 1 ≠ 0)
    (h : ViaMemory k (fun i => X i ⊗ₖ D i) (fun i => X i ⊗ₖ D i)) :
    ViaMemory k X X :=
  viaMemory_cancel_reindex (fun hp hq hne hv => binary_psd_cancel hp hq hne hv) hx hd hn h

theorem binary_optional_iff (hx : ∀ i, (X i).PosSemidef) :
    optionalDelivery k X ↔ ViaMemory k X X :=
  optional_iff_viaMemory (fun hp hq hne hv => binary_psd_cancel hp hq hne hv) hx

theorem binary_power_mono (hx : ∀ i, (X i).PosSemidef) (hmn : m ≤ n)
    (h : ViaMemory k (fun i => tensorPowerMat (X i) n) (fun i => tensorPowerMat (X i) n)) :
    ViaMemory k (fun i => tensorPowerMat (X i) m) (fun i => tensorPowerMat (X i) m) :=
  viaMemory_power_mono (fun hp hq hne hv => binary_psd_cancel hp hq hne hv) hx hmn h

theorem binary_optional_power_iff (hx : ∀ i, (X i).PosSemidef) :
    optionalDelivery k (fun i => tensorPowerMat (X i) n) ↔
    ViaMemory k (fun i => tensorPowerMat (X i) n) (fun i => tensorPowerMat (X i) n) :=
  binary_optional_iff (fun i => tensorPowerMat_posSemidef (hx i) n)

theorem binary_optional_power_mono (hx : ∀ i, (X i).PosSemidef) (hmn : m ≤ n)
    (h : optionalDelivery k (fun i => tensorPowerMat (X i) n)) :
    optionalDelivery k (fun i => tensorPowerMat (X i) m) :=
  (binary_optional_power_iff hx).mpr
    (binary_power_mono hx hmn ((binary_optional_power_iff hx).mp h))

theorem binary_optional_power_add (hx : ∀ i, (X i).PosSemidef)
    (hm : optionalDelivery k (fun i => tensorPowerMat (X i) m))
    (hn : optionalDelivery l (fun i => tensorPowerMat (X i) n)) :
    optionalDelivery (k*l) (fun i => tensorPowerMat (X i) (m+n)) :=
  (binary_optional_power_iff hx).mpr (viaMemory_power_add
    ((binary_optional_power_iff hx).mp hm) ((binary_optional_power_iff hx).mp hn))

end QuantumCommon
