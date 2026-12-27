import NcLayerLocal

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped Matrix.Norms.Operator MatrixOrder ComplexOrder Kronecker
variable {U Q : Type} [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q]

variable {m l : ℕ}
local notation "W" => Fin m → U ⊕ Q
local notation "R" => Register m l Q
local notation "V" => Space m (U ⊕ Q) Unit
local notation "B" => BMat (manyIn Q : Space m U Unit → V)
local notation "H" => Space m U R
local notation "S" => Sparse m l U Q


variable {G E : Type} [Fintype G] [DecidableEq G] [Fintype E] {P : Matrix G G ℝ}

scoped notation "DecodeGrid" => (fun (l : ℕ) {U Q : Type} {m : ℕ}
    [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q] (u : U)
    (F : CPTPMap (Fin m → U ⊕ Q) (Space m (U ⊕ Q) Unit)) =>
    SuperMat m U (Register m l Q) Unit (CPMap.toLinearMap (LocalSlice l u F)))

theorem decode_grid_channel (u : U) (F : CPTPMap W V) (hf : sparseSafe l F) :
    QCert.channel (ActionMap (DecodeGrid l u F)) := by
  rw [action_recover]
  exact local_slice_tp u F hf

theorem local_balance (u : U) (γ : ℝ)
    (hinv : IsUnit P.det) (p : G → E → ℝ) (F : G → E → CPTPMap W V)
    (hf : ∀ i j, sparseSafe l (F i j)) (i : G) (X : Sq S) :
    let Z := BMat (sparseEncode u : S → H) * X * (BMat (sparseEncode u : S → H))ᴴ
    let A := fun v j => DecodeGrid l u (F v j)
    (∑ t, (P i t : ℂ) • ActionMap (FloorMix Q u γ (P⁻¹ t) p A) (ManyInset Q Z)) +
      ∑ j, (p i j : ℂ) • (F i j).apply
        (BMat (Subtype.val : S → W) * X * (BMat (Subtype.val : S → W))ᴴ) =
        ActionMap (FloorSuper m U Q R γ) (ManyInset Q Z) := by
  intro Z A
  have ht (j : E) : ManyInset Q (ActionMap (A i j) Z) =
      (F i j).apply (BMat (Subtype.val : S → W) * X * (BMat (Subtype.val : S → W))ᴴ) := by
    unfold A
    rw [action_recover]
    exact local_slice_reverse u _ (hf i j) X
  simpa only [ht] using row_balance Q u γ hinv p A i Z

theorem local_layer (u : U) {γ a : ℝ}
    (hg : 0 < γ) (hg' : γ ≤ 1/2) (hm : 16 ≤ a*m) (hr : -Real.log (1-γ) ≤ a/8)
    (hd : ‖P - 1‖ ≤ Real.exp (-a*m)) (p : G → E → ℝ)
    (hp : ∀ i, (∑ j, P i j) + ∑ k, p i k = 1) (h₀ : ∀ i j, 0 ≤ p i j)
    (F : G → E → CPTPMap W V) (hs : ∀ i j, sparseSafe l (F i j))
    (hf : ∀ i j, 0 < p i j →
      Nu (FloorRate (U ⊕ Q) γ) (DecodeGrid l u (F i j)) ≤ Real.exp (a*m/4)) (t : G) :
    let C := ActionMap (FloorMix Q u γ (P⁻¹ t) p (fun i j => DecodeGrid l u (F i j)))
    QCert.channel C ∧
    (1/2:ℝ) • choiOnPairs (ActionMap (FloorSuper m U Q R γ)) ≤ choiOnPairs C ∧
    ∀ D : Sq (U ⊕ Q), D*D = D → D * FloorP U Q = FloorP U Q →
    ∀ Z, ManySpace m R D * Z = Z → ManySpace m Unit D * C Z = C Z := by
  let A := fun i j => DecodeGrid l u (F i j)
  obtain ⟨hl,hc,_⟩ := layer_channel Q u hg hg' hm hr hd p hp h₀ A
    (fun i j => decode_grid_channel u _ (hs i j)) hf t
  exact ⟨hc,hl,fun _ hv hu _ hz =>
    layer_carries _ hc (layer_support Q u γ (P⁻¹ t) p A) hv hu hz⟩

end NoncommutingTargetRates
