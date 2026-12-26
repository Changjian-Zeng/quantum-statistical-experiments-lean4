import RowCuts
import RowView
import SpectralPublic

noncomputable section
namespace RowCompare
open QuantumCommon RowLists ListSpectrum
open scoped Classical ENNReal
set_option maxHeartbeats 2200000
variable {T : Type} {X : Table T}

theorem rational_gap {a b : ℝ} (ha : 0 ≤ a) (h : a < b) :
    ∃ n m : ℕ, 0 < m ∧ m*a < n ∧ (n:ℝ) < m*b := by
  obtain ⟨r,hr⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
  let m := r+1
  let n := ⌊(m:ℝ)*a⌋₊+1
  refine ⟨n,m,Nat.succ_pos _,?_,?_⟩
  · simpa [n] using Nat.lt_floor_add_one ((m:ℝ)*a)
  have e := (div_lt_iff₀ (by positivity)).mp hr
  have k : 1 < (b-a) * (m:ℝ) := by simpa [m] using e
  have g := Nat.floor_le (show 0 ≤ (m:ℝ)*a by positivity)
  unfold n
  push_cast
  linarith

variable [Fintype T] {Y : Table T} (hx : shared X) (hy : Y ∈ domain X)
include hx hy

theorem attain_view {f : Table T → ℝ} (hf : Normalized X f) (hv : 0 < f Y) :
    ∃ v : View X hx, f Y ≤ evaluate v Y := by
  let u := lift X X (domain_origin hx)
  let z := lift X Y hy
  have h : ¬ Breach (cancel reaches) u z (f Y) := by
    rintro ⟨n,m,_,lt,e⟩
    exact bad_pair hx hf hy lt e
  obtain ⟨S,k,e,ne,t⟩ := total_cut (cancel_law (reaches_law X))
    (cancel_base (lift_min (domain_origin hx))) h
  have ext : reaches ≤ S := fun _ _ h => e _ _ (cancel_base h)
  have unit : S 1 u := ext _ _ (lift_min _)
  obtain ⟨j,hj⟩ := lift_bound hx hy
  have neg : ¬ S (z^(1:ℕ)) (u^(0:ℕ)) := fun l =>
    ne ⟨0,1,Nat.zero_lt_one,by simpa using hv,l⟩
  have strict := strict_direction k unit (y := z) ⟨j,ext _ _ hj⟩ neg
  let D : Direction (System X) := ⟨S,u,k,t,unit,strict⟩
  obtain ⟨g⟩ := sector_test D
  let v : View X hx := ⟨D,rfl,ext,g⟩
  refine ⟨v,?_⟩
  by_contra! lt
  obtain ⟨n,m,hm,a,b⟩ := rational_gap ((eval_normal v).pos _ hy) lt
  have le := (t (z^m) (u^n)).resolve_left fun h => ne ⟨n,m,hm,b,h⟩
  have bound := sector_mono g (a := n • sample D) (b := m • location v Y hy) le
  rw [g.property.1.scale,g.property.1.scale,g.property.2.1,mul_one] at bound
  rw [eval_eq v hy] at a
  exact a.not_ge bound

theorem optimal_view (hn : ¬ constant Y) :
    ∃ v : View X hx, 0 < evaluate v Y ∧ IsGreatest (values X Y) (evaluate v Y) ∧
      testRate X Y = (ENNReal.ofReal (evaluate v Y))⁻¹ := by
  obtain ⟨_,pos,⟨⟨_,f,hf,rfl⟩,ub⟩,eq⟩ := maximum_value hx hy hn
  obtain ⟨v,hv⟩ := attain_view hx hy hf pos
  have mem : evaluate v Y ∈ values X Y := ⟨hy,evaluate v,eval_normal v,rfl⟩
  have h := le_antisymm (ub mem) hv
  exact ⟨v,pos.trans_le hv,⟨mem,fun _ g => (ub g).trans hv⟩,by rw [h]; exact eq⟩

end RowCompare

#print axioms RowCompare.rational_gap
#print axioms RowCompare.attain_view
#print axioms RowCompare.optimal_view
