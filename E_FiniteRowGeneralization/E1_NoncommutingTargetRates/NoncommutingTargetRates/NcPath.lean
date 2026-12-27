import NcPathReady

namespace NoncommutingTargetRates
open Finset Matrix BlockDiagMemory Real QCert QuantumCommon

variable {m l g h : ℕ} {D I O R U Q : Type}
    [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype R] [DecidableEq R] [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    {M B H E : ℝ}
variable {T : Type} [Preorder T] {n k : ℕ} {a ε s : ℝ}
    {γ : T → ℝ} {b t z : T}
local notation "W" => Fin m → U ⊕ Q
local notation "JReg" => Register m l Q
local notation "V" => Space m (U ⊕ Q) Unit
local notation "Emb" => BMat (manyIn Q : Space m U Unit → V)
local notation "HIn" => Space m U JReg

open scoped Kronecker Matrix.Norms.Operator MatrixOrder ComplexOrder
variable [Fintype T] {G J : Type} [Fintype G] [DecidableEq G] [Fintype J]
    {P : Matrix G G ℝ}

theorem path_layer [Nonempty D] (v : PathReady T D m l g h a ε γ b s)
    (z : T) (f : PathFrame D U Q) (hd : ‖P - 1‖ ≤ exp (-a*m)) (p : G → J → ℝ)
    (hp : ∀ i, (∑ j, P i j) + ∑ k, p i k = 1) (h₀ : ∀ i j, 0 ≤ p i j)
    (A : G → J → Super m D Unit Unit) (F : G → J → CPTPMap W V)
    (hs : ∀ i j, sparseSafe l (F i j))
    (ha : ∀ i j, 0 < p i j → PathForm D m l g γ z (A i j))
    (hf : ∀ i j, 0 < p i j → PathAligned f (A i j) (F i j)) (r : G) :
    let C := ActionMap (FloorMix Q f.u (γ z) (P⁻¹ r) p (fun i j => DecodeGrid l f.u (F i j)))
    QCert.channel C ∧
    (1/2:ℝ) • choiOnPairs (ActionMap (FloorSuper m U Q JReg (γ z))) ≤ choiOnPairs C ∧
    ∀ Y : Sq (U ⊕ Q), Y*Y = Y → Y * FloorP U Q = FloorP U Q →
      ∀ Z, ManySpace m JReg Y * Z = Z → ManySpace m Unit Y * C Z = C Z :=
  local_layer f.u (v.choice.pos z) (v.choice.half z).le v.large (v.choice.adj z).le
    hd p hp h₀ F hs (fun i j hij => v.cost z f _ _ (ha i j hij) (hf i j hij)) r

theorem PathReady.branch (v : PathReady T D m l g h a ε γ b s)
    (hzt : z < t) (f : PathFrame D U Q) (Y : CPTPMap V (Space m (U ⊕ Q) JReg))
    (hw : KrausDegree g Y.toCPMap)
    (hd : ‖P - 1‖ ≤ exp (-a*m)) (p : G → J → ℝ)
    (hp : ∀ i, (∑ j, P i j) + ∑ k, p i k = 1) (h₀ : ∀ i j, 0 ≤ p i j)
    (A : G → J → Super m D Unit Unit) (F : G → J → CPTPMap W V)
    (ha : ∀ i j, 0 < p i j → PathForm D m l g γ z (A i j))
    (hf : ∀ i j, 0 < p i j → PathAligned f (A i j) (F i j)) (r : G) :
    PathForm D m l g γ t
      (PathUp f Y (FloorMix Q f.u (γ z) (P⁻¹ r) p (fun i j => DecodeGrid l f.u (F i j)))) := by
  have he := (rep_small (v.choice.half z).le (v.choice.adj z).le v.large).1
  obtain ⟨_,hq,hr,_⟩ := rep_weights hd he p hp
  have hq' : ∑ i, |P⁻¹ r i| ≤ 3 := (hq r).trans (by norm_num)
  have hr' (i : G) : ∑ j, |p i j| ≤ 1 := by
    simp only [abs_of_nonneg (h₀ i _)]
    exact (hr i).trans (he.trans (by norm_num))
  exact PathForm.aligned hzt f Y hw (P⁻¹ r) p A F hq' hr'
    (fun i j hij => ha i j (lt_of_le_of_ne (h₀ i j) hij.symm))
    (fun i j hij => hf i j (lt_of_le_of_ne (h₀ i j) hij.symm))

end NoncommutingTargetRates
