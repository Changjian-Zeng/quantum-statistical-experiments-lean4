import RowLift

noncomputable section
namespace RowCompare
open QuantumCommon RowLists ListSpectrum
open scoped Classical ENNReal
set_option maxHeartbeats 2200000
variable {T : Type} {X : Table T}

structure Stable (X : Table T) (f : Table T → ℝ)  : Prop extends Normalized X f where
  bound : ∀ A B Y Z, ∀ (ha : A ∈ domain X) (hb : B ∈ domain X)
    (hy : Y ∈ domain X) (hz : Z ∈ domain X), ∀ C D : System X,
    lift X Y hy = C * lift X A ha + D → lift X Z hz = C * lift X B hb + D →
      f A ≤ f B → f Y ≤ f Z ∧ f Z - f Y ≤ f B - f A

variable [Fintype T] {hx : shared X}

structure View (X : Table T) (hx : shared X) where
  dir : Direction (System X)
  src : dir.U = lift X X (domain_origin hx)
  ext : reaches ≤ dir.R
  test : Tests (sample dir)

variable (v : View X hx)

def location (Y : Table T) (hy : Y ∈ domain X) : Sector v.dir :=
  ⟨lift X Y hy,v.ext _ _ (lift_min hy),by
    obtain ⟨n,h⟩ := lift_bound hx hy
    exact ⟨n,by rw [v.src]; exact v.ext _ _ h⟩⟩

def evaluate (Y : Table T) : ℝ :=
  if hy : Y ∈ domain X then v.test.val (location v Y hy) else 0

theorem eval_eq {Y : Table T} (hy : Y ∈ domain X) :
    evaluate v Y = v.test.val (location v Y hy) := by
  rw [evaluate,dite_eq_left hy]

theorem eval_normal : Normalized X (evaluate v) := by
  constructor
  · rw [eval_eq v (domain_origin hx)]
    have e : location v X (domain_origin hx) = sample v.dir := sector_eq v.src.symm
    rw [e]
    exact v.test.property.2.1
  · intro Y hy
    rw [eval_eq v hy]
    exact v.test.property.1.pos _
  · intro Y hy Z hz h
    rw [eval_eq v hy,eval_eq v hz]
    exact sector_mono v.test (v.ext _ _ (show reaches (lift X Y hy) (lift X Z hz) from h))
  intro Y hy Z hz
  have e : location v (tensor Y Z) (domain_tensor hx hy hz) =
      combine (location v Y hy) (location v Z hz) := sector_eq (lift_prod hx hy hz)
  rw [eval_eq v (domain_tensor hx hy hz),e,sector_add,eval_eq v hy,eval_eq v hz]

theorem eval_stable : Stable X (evaluate v) := by
  refine ⟨eval_normal v,?_⟩
  intro A B Y Z ha hb hy hz C D hu hv
  rw [eval_eq v ha,eval_eq v hb,eval_eq v hy,eval_eq v hz]
  exact mix_mono v.test (location v A ha) (location v B hb) (location v Y hy)
    (location v Z hz) (c := C) (d := D) hu hv

theorem separate_word {f : Table T → ℝ} (h : shared X) (hf : Normalized X f)
    {Y : Table T} (hy : Y ∈ domain X) {n m : ℕ} (gap : (n:ℝ) < m * f Y) :
    ∃ v : View X h, (n:ℝ) ≤ m * evaluate v Y := by
  have neg := bad_pair h hf hy gap
  obtain ⟨D,src,ext,ne⟩ := direction (reaches_law X) (lift_min (domain_origin h))
    (lift_bound h hy) neg
  obtain ⟨g⟩ := sector_test D
  let v : View X h := ⟨D,src,ext,g⟩
  have b := (D.complete _ _).resolve_left ne
  rw [← src] at b
  have k := sector_mono g (a := n • sample D) (b := m • location v Y hy) b
  rw [g.property.1.scale,g.property.1.scale,g.property.2.1,mul_one] at k
  exact ⟨v,by rw [eval_eq v hy]; exact k⟩

end RowCompare

#print axioms RowCompare.Stable
#print axioms RowCompare.View
#print axioms RowCompare.location
#print axioms RowCompare.evaluate
#print axioms RowCompare.eval_eq
#print axioms RowCompare.eval_normal
#print axioms RowCompare.eval_stable
#print axioms RowCompare.separate_word
