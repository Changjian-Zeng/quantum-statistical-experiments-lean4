import NcPathAlign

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

structure PathReady (T D : Type) [Preorder T] [Fintype T] [Fintype D] (m l g h : ℕ)
    (a ε : ℝ) (γ : T → ℝ) (b : T) (s : ℝ) : Prop where
  choice : ChoiceData T D h a ε γ b s
  count : Fintype.card T ≤ h
  positive : 0 < a
  large : 16 ≤ a*m
  bound : 6^h * exp (m*((2*(h:ℝ)+3)*ChoiceGap h a)) ≤ exp (a*m/4)
  order : l ≤ g
  degree : (g:ℝ) ≤ m*s

omit [DecidableEq D] in
theorem choice_ready [Fintype T] (c : ChoiceData T D h a ε γ b s)
    (ha : 0 < a) (ht : Fintype.card T ≤ h) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ l g : ℕ, l ≤ g → (g:ℝ) ≤ m*s →
      PathReady T D m l g h a ε γ b s := by
  filter_upwards [choice_path_exp h ha (show 0 < (6:ℝ)^h by positivity),
    Filter.eventually_ge_atTop ⌈16 / a⌉₊] with m he hm
  intro l g hl hg
  have hh := (div_le_iff₀' ha).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hm))
  exact ⟨c,ht,ha,hh,he,hl,hg⟩

theorem PathReady.cost [Fintype T] [Nonempty D]
    (v : PathReady T D m l g h a ε γ b s)
    (z : T) (f : PathFrame D U Q) (A : Super m D Unit Unit) (F : CPTPMap W V)
    (hp : PathForm D m l g γ z A) (hf : PathAligned f A F) :
    Nu (FloorRate (U ⊕ Q) (γ z)) (DecodeGrid l f.u F) ≤ exp (a*m/4) := by
  have ht := (path_rank_le z).trans v.count
  have hl := (Nat.cast_le.mpr v.order).trans v.degree
  have hu := path_root_exp v.choice v.positive ht v.choice.cap_pos.le le_rfl le_rfl
    hl v.degree v.order f hp
  rw [path_down_grid f l A F hf] at hu
  exact hu.trans v.bound

end NoncommutingTargetRates
