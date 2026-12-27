import NxGroupSolve
import NcPath

namespace NoncommutingTargetRates
open Matrix Finset
open scoped Classical Matrix.Norms.Operator
variable {T : Type} [Preorder T] [Fintype T] [DecidableEq T]
    {p : T → (Unit ⊕ T) → ℝ} {e : ℝ}
open BlockDiagMemory Real QCert QuantumCommon
open scoped MatrixOrder ComplexOrder Kronecker
variable {m l g h : ℕ} {D U Q : Type}
    [Fintype D] [DecidableEq D] [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    {a ε s : ℝ} {γ : T → ℝ} {b r : T}
local notation "W" => Fin m → U ⊕ Q
local notation "JReg" => Register m l Q
local notation "V" => Space m (U ⊕ Q) Unit
local notation "E" => Space m D Unit

omit [Fintype T] [DecidableEq T] in
theorem group_path (B : T → Super m D Unit Unit) (low : GroupBelow r → Super m D Unit Unit)
    (hb : ∀ i : GroupRows r, PathForm D m l g γ r (B i.val))
    (hl : ∀ j, PathForm D m l g γ r (low j))
    (i : GroupRows r) (k : GroupRest r) :
    PathForm D m l g γ r (GroupTail r B low i k) := by
  rcases k with _ | j
  · exact hb i
  · exact hl j

omit [Fintype T] [DecidableEq T] in
theorem group_plain (B : T → CPTPMap E E) (hb : ∀ i, KrausDegree g (B i).toCPMap)
    (i : GroupRows r) :
    PathForm D m l g γ r (SuperMat m D Unit Unit (B i.val).toLinearMap) :=
  .plain r (B i.val) (hb i.val)

theorem PathReady.group_branch (v : PathReady T D m l g h a ε γ b s)
    (hp : ∀ i j, 0 ≤ p i j) (hs : ∀ i, ∑ j, p i j = 1)
    (ht : ∀ i j, Rep p i j ≠ 0 → j ≤ i) (hd : ‖Rep p - 1‖ ≤ exp (-a*m))
    (r : T) (f : PathFrame D U Q)
    (B : T → Super m D Unit Unit) (low : GroupBelow r → Super m D Unit Unit)
    (hb : ∀ i : GroupRows r, PathForm D m l g γ r (B i.val))
    (hl : ∀ j, PathForm D m l g γ r (low j))
    (F : GroupRows r → GroupRest r → CPTPMap W V)
    (hf : ∀ i j, 0 < GroupWeight p r i j → PathAligned f (GroupTail r B low i j) (F i j))
    (Y : CPTPMap V (Space m (U ⊕ Q) JReg)) (hw : KrausDegree g Y.toCPMap)
    (i : GroupRows r) (t : T) (hit : i.val < t) :
    PathForm D m l g γ t
      (PathUp f Y (FloorMix Q f.u (γ r) ((GroupRep p r)⁻¹ i) (GroupWeight p r)
        (fun j k => DecodeGrid l f.u (F j k)))) :=
  v.branch (lt_of_le_of_lt i.property.2 hit) f Y hw ((group_norm p r).trans hd)
    (GroupWeight p r) (group_total hs ht r) (group_nonneg hp r) (GroupTail r B low) F
    (fun j k _ => group_path B low hb hl j k) hf i

theorem PathReady.group_layer [Nonempty D] (v : PathReady T D m l g h a ε γ b s)
    (hp : ∀ i j, 0 ≤ p i j) (hs : ∀ i, ∑ j, p i j = 1)
    (ht : ∀ i j, Rep p i j ≠ 0 → j ≤ i) (hd : ‖Rep p - 1‖ ≤ exp (-a*m))
    (r : T) (f : PathFrame D U Q)
    (B : T → Super m D Unit Unit) (low : GroupBelow r → Super m D Unit Unit)
    (hb : ∀ i : GroupRows r, PathForm D m l g γ r (B i.val))
    (hl : ∀ j, PathForm D m l g γ r (low j))
    (F : GroupRows r → GroupRest r → CPTPMap W V)
    (hf : ∀ i j, 0 < GroupWeight p r i j → PathAligned f (GroupTail r B low i j) (F i j))
    (hsafe : ∀ i j, sparseSafe l (F i j)) (i : GroupRows r) :
    let C := ActionMap (FloorMix Q f.u (γ r) ((GroupRep p r)⁻¹ i) (GroupWeight p r)
        (fun j k => DecodeGrid l f.u (F j k)))
    QCert.channel C ∧
    (1/2:ℝ) • choiOnPairs (ActionMap (FloorSuper m U Q JReg (γ r))) ≤ choiOnPairs C ∧
    ∀ Y : Sq (U ⊕ Q), Y*Y = Y → Y * FloorP U Q = FloorP U Q →
      ∀ Z, ManySpace m JReg Y * Z = Z → ManySpace m Unit Y * C Z = C Z :=
  path_layer v r f ((group_norm p r).trans hd) (GroupWeight p r) (group_total hs ht r)
    (group_nonneg hp r) (GroupTail r B low) F hsafe
    (fun j k _ => group_path B low hb hl j k) hf i

end NoncommutingTargetRates
