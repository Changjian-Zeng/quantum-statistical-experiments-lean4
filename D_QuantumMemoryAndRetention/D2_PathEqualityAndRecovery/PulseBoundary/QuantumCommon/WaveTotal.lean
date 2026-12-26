import QuantumCommon.WavePhysical
import QuantumCommon.WaveResolved

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

variable {I : Type} [Fintype I]

variable [Fintype F] [DecidableEq F]
variable {G T J B : Type} [Fintype G] [DecidableEq G] [Fintype T] [Fintype J] [Fintype B]

variable {X Y S : Type} [Fintype X] [Fintype Y] [Fintype S] [DecidableEq X] [DecidableEq Y]

theorem wave_total [Nonempty B] (K : J → Matrix F G ℂ) (U : B → I → Matrix G X ℂ)
    (V : B → S → Matrix Y F ℂ) (ht : ∑ j, (K j)ᴴ * K j = 1) (hk : ∀ j, (K j).rank ≤ k)
    (hu : ∀ b, ∑ i, (U b i)ᴴ * U b i = 1) (hv : ∀ b, ∑ l, (V b l)ᴴ * V b l = 1)
    {n d w H D s M c : ℝ} (z : ℝ) (hn : 0 < n) (hd : 0 ≤ d) (hw : 0 < w)
    (hD : 1 ≤ D) (hs : 0 < s) (hwd : w ≤ D*(1+d))
    (hH : H = 1/4 * min (n/w^2) (Real.sqrt (n*w)))
    (hM : 0 < M) (hc : 0 < c) (hp : 1 ≤ k)
    (hgrid : M < n/w^3 → ∀ m (t : Fin m → ℝ), bandGrid z H s w t →
      waveDetailed (waveDevice K U V) t (s*w) c) :
    let C := bandConstant D s c M
    C * min (Real.sqrt (n/(1+d))) (n/(1+d)^3) ≤ (k:ℝ) ∧
    n ≤ max (((k:ℝ)/C)^2) ((k:ℝ)/C) * (1+d)^3 := by
  exact wave_physical K U V ht hk hu hv z hn hd hw hD hs hwd hH hM hc hp
    fun h m t hg => wave_resolved _ _ (hgrid h m t hg)

end QuantumCommon
