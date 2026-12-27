import PeakHomomorphism
import CharacterRestriction

noncomputable section
namespace PacketSystems.PeakExtension
open JointGrid CongruentForms QuantumCommon PacketSystems.Lift OrderFamily PositiveCharacters Real
open scoped Classical
set_option maxHeartbeats 1000000
variable {T : Type} {F : System T → ℝ}

theorem uniform_compare (h : ∀ A B, F (A+B) = max (F A) (F B))
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    F (state (weight T x hx)) ≤ F (state (weight T y hy)) := by
  have aux (n : ℕ) (hn : 0 < (n:ℝ)*y) :
      F (state (weight T (n*y) hn)) = F (state (weight T y hy)) := by
    induction n with
    | zero => simp at hn
    | succ n ih =>
      rcases n.eq_zero_or_pos with e | pos
      · subst n
        simp
      have g := mul_pos (Nat.cast_pos.mpr pos : (0:ℝ) < n) hy
      simp only [show ((n+1:ℕ) : ℝ) * y = n*y+y by push_cast;ring]
      rw [scalar_sum T g hy,h,ih g,max_self]
  obtain ⟨n,hn⟩ := exists_nat_gt (x/y)
  have v := (div_lt_iff₀ hy).mp hn
  have d := sub_pos.mpr v
  have e := scalar_sum T hx d
  have u : x + (n*y-x) = n*y := by ring
  simp only [u] at e
  rw [← aux n (hx.trans v),e,h]
  exact le_max_left _ _

theorem uniform_peak (h : ∀ A B, F (A+B) = max (F A) (F B)) (hu : F 1 = 1)
    {x : ℝ} (hx : 0 < x) : F (state (weight T x hx)) = 1 := by
  have g := le_antisymm (uniform_compare h hx one_pos) (uniform_compare h one_pos hx)
  rwa [weight_one,hu] at g

theorem scalar_peak (h : ∀ A B, F (A+B) = max (F A) (F B)) (hu : F 1 = 1)
    (hm : ∀ A B, F (A*B) = F A * F B) : DegreeZero (scalarRead F) := by
  intro a ha x hx
  have q : Strict (fun _ : T => a) := fun _ => ha
  change scalarRead F ((fun _ : T => a) * x) = _
  rw [scalar_value F (strict_prod q hx),scalar_value F hx,← ray_mul _ _ q hx,hm]
  exact (congrArg (· * F (state (ray x hx))) (uniform_peak h hu ha)).trans (one_mul _)

theorem scalar_maximum (h : ∀ A B, F (A+B) = max (F A) (F B))
    (ho : ∀ A B, reaches A B → F A ≤ F B) : Tropical (scalarRead F) := by
  intro x hx y hy
  have p : Strict (x+y) := fun i => add_pos (hx i) (hy i)
  rw [scalar_value F hx,scalar_value F hy,scalar_value F p,← h]
  exact ho _ _ (ray_fold hx hy)

theorem packet_join (h : ∀ A B, F (A+B) = max (F A) (F B)) (hp : ∀ A, 0 < F A)
    (X Y : Packet T) : packetRead F (X.sum Y) = max (packetRead F X) (packetRead F Y) := by
  cases isEmpty_or_nonempty X.D with
  | inl z => rw [packet_sum_left,packet_zero F X,max_eq_right (packet_nonneg hp _)]
  | inr nx =>
    cases isEmpty_or_nonempty Y.D with
    | inl z => rw [packet_sum_right,packet_zero F Y,max_eq_left (packet_nonneg hp _)]
    | inr ny =>
      rw [packet_value F (X.sum Y) (nx.map Sum.inl),packet_value F X nx,packet_value F Y ny]
      exact h (state ⟨X,nx⟩) (state ⟨Y,ny⟩)

end PacketSystems.PeakExtension
