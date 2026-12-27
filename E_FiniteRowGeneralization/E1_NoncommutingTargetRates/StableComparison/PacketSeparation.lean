import RowCuts

noncomputable section
namespace PacketSystems
open RowCompare ListSpectrum
set_option maxHeartbeats 1500000

variable {M : Type*} [Products M] {R : M → M → Prop} {u x : M}

structure Scale (R : M → M → Prop) (u : M) where
  d : Direction M
  origin : d.U = u
  ext : R ≤ d.R
  g : Tests (sample d)

def Scale.lift (s : Scale R u) (x : M) (p : R 1 x) (q : ∃ n : ℕ, R x (u^n)) : Sector s.d :=
  ⟨x,s.ext _ _ p,by
    obtain ⟨n,e⟩ := q
    exact ⟨n,by rw [s.origin]; exact s.ext _ _ e⟩⟩

theorem rational_inside {a b : ℝ} (ha : 0 ≤ a) (h : a < b) :
    ∃ n m : ℕ, 0 < m ∧ m*a < n ∧ (n:ℝ) < m*b := by
  obtain ⟨t,ht⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
  let m := t+1
  let n := ⌊(m:ℝ)*a⌋₊+1
  refine ⟨n,m,Nat.succ_pos _,?_,?_⟩
  · simpa [n] using Nat.lt_floor_add_one ((m:ℝ)*a)
  have e := (div_lt_iff₀ (by positivity)).mp ht
  have k : 1 < (b-a) * (m:ℝ) := by simpa [m] using e
  have g := Nat.floor_le (show 0 ≤ (m:ℝ)*a by positivity)
  unfold n
  push_cast
  linarith

theorem scale_separate (l : RowCompare.Compatible R) (unit : R 1 u)
    (p : R 1 x) (q : ∃ n : ℕ, R x (u^n)) {v : ℝ} (hv : 0 < v)
    (avoid : ¬ Breach (cancel R) u x v) :
    ∃ s : Scale R u, v ≤ s.g.val (s.lift x p q) := by
  obtain ⟨S,k,e,ne,t⟩ := total_cut (cancel_law l) (cancel_base unit) avoid
  have ext : R ≤ S := fun _ _ h => e _ _ (cancel_base h)
  have pu : S 1 u := ext _ _ unit
  have neg : ¬ S (x^(1:ℕ)) (u^(0:ℕ)) := fun r =>
    ne ⟨0,1,one_pos,by simpa using hv,r⟩
  have strict := strict_direction k pu (y := x) (q.imp (fun _ h => ext _ _ h)) neg
  let D : Direction M := ⟨S,u,k,t,pu,strict⟩
  obtain ⟨g⟩ := sector_test D
  let s : Scale R u := ⟨D,rfl,ext,g⟩
  refine ⟨s,?_⟩
  by_contra! lt
  obtain ⟨n,m,hm,a,b⟩ := rational_inside (s.g.property.1.pos _) lt
  have le := (t (x^m) (u^n)).resolve_left fun h => ne ⟨n,m,hm,b,h⟩
  have bound := sector_mono s.g (a := n • sample s.d) (b := m • s.lift x p q) le
  rw [s.g.property.1.scale,s.g.property.1.scale,s.g.property.2.1,mul_one] at bound
  exact a.not_ge bound
end PacketSystems
