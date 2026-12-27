import NcLayerSlice

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker
variable {U Q : Type} [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q]

variable {m l : ℕ}
local notation "W" => Fin m → U ⊕ Q
local notation "R" => Register m l Q
local notation "V" => Space m (U ⊕ Q) Unit
local notation "B" => BMat (manyIn Q : Space m U Unit → V)
local notation "H" => Space m U R
local notation "S" => Sparse m l U Q

scoped notation "LocalSlice" => (fun (l : ℕ) {U Q : Type} {m : ℕ}
    [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q] (u : U)
    (F : CPTPMap (Fin m → U ⊕ Q) (Space m (U ⊕ Q) Unit)) =>
  SliceCP (BMat (manyIn Q : Space m U Unit → Space m (U ⊕ Q) Unit))
    (CPTPMap.comp F (DecodeChannel Q m l u)))

def sparseSafe (l : ℕ) (F : CPTPMap W V) : Prop :=
  ∀ X : Sq W, (∀ a b, l < (sparseMask a).card ∨ l < (sparseMask b).card → X a b = 0) →
    B * Bᴴ * F.apply X = F.apply X

theorem local_slice_tp (u : U) (F : CPTPMap W V) (hf : sparseSafe l F) :
    QCert.channel (LocalSlice l u F).toLinearMap := by
  apply slice_channel
  intro A
  rw [CPTPMap.comp_apply]
  exact hf _ (decode_support u A)

theorem local_slice_reverse (u : U) (F : CPTPMap W V) (hf : sparseSafe l F) (X : Sq S) :
    ManyInset Q ((LocalSlice l u F).apply
      (BMat (sparseEncode u : S → H) * X * (BMat (sparseEncode u : S → H))ᴴ)) =
      F.apply (BMat (Subtype.val : S → W) * X * (BMat (Subtype.val : S → W))ᴴ) := by
  have hh : ∀ A, B * Bᴴ * (F.comp (DecodeChannel Q m l u)).apply A =
      (F.comp (DecodeChannel Q m l u)).apply A := by
    intro A
    rw [CPTPMap.comp_apply]
    exact hf _ (decode_support u A)
  refine (slice_back B _ hh (BMat (sparseEncode u : S → H) * X *
    (BMat (sparseEncode u : S → H))ᴴ)).trans ?_
  rw [CPTPMap.comp_apply,decode_reverse]

end NoncommutingTargetRates
