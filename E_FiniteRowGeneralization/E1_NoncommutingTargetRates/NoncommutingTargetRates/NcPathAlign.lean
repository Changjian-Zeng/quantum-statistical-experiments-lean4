import NcPathCut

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

theorem path_aligned_cost [Nonempty D] [Fintype T] (c : ChoiceData T D h a ε γ b s)
    (ha : 0 < a) (ht : Fintype.card T ≤ h) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ {U Q ι κ : Type} [Fintype U] [DecidableEq U] [Fintype Q]
      [DecidableEq Q] {l g : ℕ} {δ ρ : ℝ}, 0 ≤ δ → δ ≤ ρ → ρ ≤ s →
      (l:ℝ) ≤ m*δ → (g:ℝ) ≤ m*ρ → l ≤ g →
      ∀ (z : T) (f : PathFrame D U Q) (p : ι → κ → ℝ) (A : ι → κ → Super m D Unit Unit)
      (F : ι → κ → CPTPMap (Fin m → U ⊕ Q) (Space m (U ⊕ Q) Unit)),
      (∀ i j, 0 < p i j → PathForm D m l g γ z (A i j)) →
      (∀ i j, 0 < p i j → PathAligned f (A i j) (F i j)) →
      ∀ i j, 0 < p i j →
        Nu (FloorRate (U ⊕ Q) (γ z)) (DecodeGrid l f.u (F i j)) ≤ exp (a*m/4) := by
  filter_upwards [path_report_cost c ha ht] with m hm
  intro U Q ι κ _ _ _ _ l g δ ρ hd hq hr hl hg ho z f p A F hp hf i j hij
  have hu := congrArg (fun G => Nu (FloorRate (U ⊕ Q) (γ z)) G)
    (path_down_grid f l _ _ (hf i j hij))
  exact hu.ge.trans (hm hd hq hr hl hg ho z f p A hp i j hij)

theorem path_mix_eq {ι κ : Type} [Fintype ι] [Fintype κ]
    (f : PathFrame D U Q) (γ : ℝ) (q : ι → ℝ) (p : ι → κ → ℝ)
    (A : ι → κ → Super m D Unit Unit) (F : ι → κ → CPTPMap W V)
    (hf : ∀ i j, p i j ≠ 0 → PathAligned f (A i j) (F i j)) :
    FloorMix Q f.u γ q p (fun i j => PathDown l f (A i j)) =
      FloorMix Q f.u γ q p (fun i j => DecodeGrid l f.u (F i j)) := by
  rw [floor_mix_apply,floor_mix_apply]
  refine sum_congr rfl fun i _ => ?_
  refine congrArg ((q i:ℂ) • ·) (congrArg (FloorSuper m U Q JReg γ - ·) ?_)
  refine sum_congr rfl fun j _ => ?_
  by_cases h : p i j = 0
  · rw [h,Complex.ofReal_zero,zero_smul,zero_smul]
  exact congrArg (fun G => (p i j:ℂ) • ExtendSlots (LiftSlot Q f.u) G)
    (path_down_grid f l _ _ (hf i j h))

theorem PathForm.aligned {ι κ : Type} [Fintype ι] [Fintype κ] {r : T}
    (hrt : r < t) (f : PathFrame D U Q)
    (Y : CPTPMap V (Space m (U ⊕ Q) JReg)) (hw : KrausDegree g Y.toCPMap)
    (q : ι → ℝ) (p : ι → κ → ℝ)
    (A : ι → κ → Super m D Unit Unit) (F : ι → κ → CPTPMap W V)
    (hq : ∑ i, |q i| ≤ 3) (hp : ∀ i, ∑ j, |p i j| ≤ 1)
    (sub : ∀ i j, p i j ≠ 0 → PathForm D m l g γ r (A i j))
    (hf : ∀ i j, p i j ≠ 0 → PathAligned f (A i j) (F i j)) :
    PathForm D m l g γ t
      (PathUp f Y (FloorMix Q f.u (γ r) q p (fun i j => DecodeGrid l f.u (F i j)))) := by
  rw [← path_mix_eq f (γ r) q p A F hf]
  exact PathForm.branch hrt f Y hw q p A hq hp sub

end NoncommutingTargetRates
