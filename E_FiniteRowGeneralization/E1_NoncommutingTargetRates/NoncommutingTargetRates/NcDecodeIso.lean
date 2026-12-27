import NcDecodeLocal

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

theorem sparse_encode_iso (h : U) :
    let V := BMat (sparseEncode h : S → H × R)
    Vᴴ * V = 1 :=
  bmat_gram (sparseEncode_injective h)

theorem sparse_decode_iso (h : U) :
    let V := BMat (sparseDecode h : H × R → W × E)
    Vᴴ * V = 1 :=
  bmat_gram (sparseDecode_injective h)

theorem sparse_extend_iso (h : U) (r : R) :
    let V := BMat (sparseExtend (.inl h) r : W → W × F)
    Vᴴ * V = 1 :=
  bmat_gram (sparseExtend_injective (.inl h) r)

theorem sparse_extend_matrix (h : U) (r : R) :
    BMat (sparseExtend (.inl h) r) * BMat (fun x : H => (Sum.inl ∘ x : W)) =
      BMat (Prod.map (id : W → W) (fun e : E => (Sum.inl ∘ e : F))) *
        BMat (sparseDecode (m := m) (l := l) (Q := Q) h) * BMat (fun x : H => (x,r)) := by
  have hh : sparseExtend (.inl h) r ∘ (fun x : H => (Sum.inl ∘ x : W)) =
      (Prod.map (id : W → W) (fun e : E => (Sum.inl ∘ e : F)) ∘ sparseDecode h) ∘
      (fun x : H => (x,r)) := funext (sparseExtend_restrict h r)
  have hb := congrArg (fun f : H → W × F => BMat f) hh
  simpa only [bmat_comp] using hb

end NoncommutingTargetRates
