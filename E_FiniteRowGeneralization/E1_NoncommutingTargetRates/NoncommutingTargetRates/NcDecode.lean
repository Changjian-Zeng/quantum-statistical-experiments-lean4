import NcDecodeJoint
import NcDecodeDimension

namespace NoncommutingTargetRates
open Matrix Finset BlockDiagMemory

variable {m l : ℕ} {U Q D : Type}
variable [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q]

local notation "R" => Register m l Q
local notation "W" => Fin m → U ⊕ Q
local notation "H" => Fin m → U
local notation "E" => Fin l → U
local notation "F" => Fin l → U ⊕ Q
local notation "S" => Sparse m l U Q

scoped notation "DecodeChannel" => (fun {U : Type} (Q : Type) [Fintype U] [Fintype Q]
    [DecidableEq U] [DecidableEq Q] (m l : ℕ) (h : U) =>
  CPTPMap.ofIsometry (BMat (sparseDecode (m := m) (l := l) (Q := Q) h))
    (bmat_gram (sparseDecode_injective h)))

theorem decode_support (h : U) (X : Matrix (H × R) (H × R) ℂ) (a b : W)
    (ha : l < (sparseMask a).card ∨ l < (sparseMask b).card) :
    (DecodeChannel Q m l h).apply X a b = 0 := by
  exact bmat_channel_support (sparseDecode_injective h)
    (fun w : W => (sparseMask w).card ≤ l) (fun v => sparseRead_valid v.1 v.2)
    X a b (by simpa only [not_le] using ha)

theorem decode_reverse (h : U) (X : Matrix S S ℂ) :
    (DecodeChannel Q m l h).apply
      (BMat (sparseEncode h : S → H × R) * X * (BMat (sparseEncode h : S → H × R))ᴴ) =
      BMat (Subtype.val : S → W) * X * (BMat (Subtype.val : S → W))ᴴ :=
  bmat_channel_reverse (sparseEncode h) (sparseDecode h) (sparseDecode_injective h)
    Subtype.val (fun _ => h) (sparseDecode_reverse h) X

theorem decode_channel (h : U) :
    ∃ J : CPTPMap (H × R) W, J.krausLen = Fintype.card U ^ l ∧
      (∀ X a b, l < (sparseMask a).card ∨ l < (sparseMask b).card → J.apply X a b = 0) ∧
      ∀ X : Matrix S S ℂ,
        J.apply (BMat (sparseEncode h : S → H × R) * X * (BMat (sparseEncode h : S → H × R))ᴴ) =
          BMat (Subtype.val : S → W) * X * (BMat (Subtype.val : S → W))ᴴ := by
  refine ⟨DecodeChannel Q m l h,?_,decode_support h,decode_reverse h⟩
  change Fintype.card (Fin l → U) = _
  simp

end NoncommutingTargetRates
