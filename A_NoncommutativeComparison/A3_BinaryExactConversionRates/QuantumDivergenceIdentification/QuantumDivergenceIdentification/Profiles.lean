import NestRateGauge
import DivergenceBarycenter

noncomputable section
namespace QuantumDivergenceIdentification
open DivergenceBarycenter NestOrder Set
open scoped ENNReal

inductive Region where
  | T | S | L | R | J | N | O

abbrev Profile := Prop × Prop × Prop × Prop × Prop

def valid (a : Profile) : Prop :=
  (a.1 → a.2.1 ∧ a.2.2.1) ∧
  (a.2.1 ∨ a.2.2.1 → a.2.2.2.1) ∧
  (a.2.2.2.1 → a.2.2.2.2)

def belongs (a : Profile) : Region → Prop
  | .T => a.1
  | .S => a.2.1 ∧ a.2.2.1
  | .L => a.2.1
  | .R => a.2.2.1
  | .J => a.2.2.2.1
  | .N => a.2.2.2.2
  | .O => True

open scoped Classical in
def shape (a : Profile) : Region :=
  if a.1 then .T else if a.2.1 then (if a.2.2.1 then .S else .L)
  else if a.2.2.1 then .R else if a.2.2.2.1 then .J else if a.2.2.2.2 then .N else .O

theorem profile_iff {a b : Profile} (ha : valid a) (hb : valid b) :
    a ≤ b ↔ belongs b (shape a) := by
  change ((a.1 → b.1) ∧ (a.2.1 → b.2.1) ∧ (a.2.2.1 → b.2.2.1) ∧
    (a.2.2.2.1 → b.2.2.2.1) ∧ (a.2.2.2.2 → b.2.2.2.2)) ↔ _
  unfold valid at *
  unfold shape
  split_ifs <;> simp only [belongs] <;> grind

variable {A : Type*} [AddCommMonoid A] {P : Law A} (p : Process P)
    {W : Type*} (place : W → A) (labels : W → Profile)

theorem finite_down {f : A → ℝ≥0∞} (h : Gauge P f) {x y : A}
    (hx : f x ≠ ⊤) (e : y ∈ p.domain x) : f y ≠ ⊤ := by
  obtain ⟨n,hn⟩ := e
  apply ne_top_of_le_ne_top _ (h.mono hn)
  rw [h.many]
  exact ENNReal.mul_ne_top (by simp) hx

theorem principal (onto : Function.Surjective place)
    (desc : ∀ x y, place y ∈ p.domain (place x) ↔ labels x ≤ labels y)
    {f : A → ℝ≥0∞} (h : Gauge P f) :
    ∃ x, ∀ y, f (place y) ≠ ⊤ ↔ labels x ≤ labels y := by
  let B := labels '' {x | f (place x) ≠ ⊤}
  have ne : B.Nonempty := by
    obtain ⟨x,hx⟩ := onto 0
    exact ⟨_,x,by simp [hx,h.empty],rfl⟩
  obtain ⟨a,⟨x,hx,rfl⟩,ha⟩ := B.toFinite.exists_minimalFor id B ne
  refine ⟨x,fun y => ⟨fun hy => ?_,fun g => finite_down p h hx ((desc x y).mpr g)⟩⟩
  obtain ⟨z,hz⟩ := onto (place x + place y)
  have hz' : labels z ∈ B := by
    refine ⟨z,?_,rfl⟩
    rw [mem_ofPred_eq,hz,h.sum,ENNReal.add_ne_top]
    exact ⟨hx,hy⟩
  have ex : place x ∈ p.domain (place z) := by
    have g := (p.unit (place z)).property
    change place z ∈ p.domain (place z) at g
    exact ((p.factors _ _ _).mp (by rwa [← hz] : place x + place y ∈ p.domain (place z))).1
  have ey : place y ∈ p.domain (place z) := ((p.factors _ _ _).mp
    (by rw [← hz]; exact (p.unit _).property : place x + place y ∈ p.domain (place z))).2
  exact le_trans (ha hz' ((desc z x).mp ex)) ((desc z y).mp ey)

theorem realize (u : A) : ∃ f, Gauge P f ∧ ∀ x, f x ≠ ⊤ ↔ x ∈ p.domain u := by
  let g : p.domain u → ℝ≥0∞ := fun _ => 0
  have hg : Gauge (p.moves u) g := ⟨rfl,fun _ _ => (add_zero _).symm,fun _ => le_rfl⟩
  refine ⟨fill p u g,fill_gauge hg,fun x => ?_⟩
  by_cases hx : x ∈ p.domain u
  · simp [fill_in g hx,g,hx]
  · simp [fill_out g hx,hx]

end QuantumDivergenceIdentification
