import NestRateChain

noncomputable section
namespace NestOrder
open scoped ENNReal
open Set
set_option maxHeartbeats 1400000
variable {M : Type*} [AddCommMonoid M]

variable {P : Law M} {x y u : M} {m n : ℕ}

structure Basis (P : Law M) (u : M)  : Prop extends Order P where
  zero : ∀ x, P x 0
  bound : ∀ x, ∃ n : ℕ, P (n • u) x
  strict : ∀ n : ℕ, 0 < n → ¬ P 0 (n • u)
  total : ∀ x y, P x y ∨ P y x

def cuts (P : Law M) (u x : M) : Set ℝ :=
  {s | ∃ m n : ℕ, 0 < n ∧ P (n • x) (m • u) ∧ s = (m:ℝ)/n}

def val (P : Law M) (u x : M) := sSup (cuts P u x)

variable (v : Basis P u)
include v

theorem Basis.at_zero (x : M) : 0 ∈ cuts P u x :=
  ⟨0,1,one_pos,by simpa using v.zero x,by simp⟩

theorem Basis.compare (e : P (m • u) (n • u)) : n ≤ m := by
  by_contra! h
  apply v.strict (n-m) (by omega)
  apply v.cut (z:=m • u)
  rwa [zero_add,← add_smul, Nat.sub_add_cancel h.le]

theorem Basis.top (h : P (m • u) (n • x)) (p : 0 < n) : (m:ℝ)/n ∈ upperBounds (cuts P u x) := by
  rintro _ ⟨a,b,q,g,rfl⟩
  have t := v.trans (v.many h b) (by
    simpa only [smul_smul, Nat.mul_comm n b] using (show P (n • b • x) (n • a • u) from v.many g n) :
      P (b • n • x) (n • a • u))
  rw [smul_smul,smul_smul] at t
  apply (div_le_div_iff₀ (by positivity : 0 < (b:ℝ)) (by positivity : 0 < (n:ℝ))).mpr
  rw [mul_comm _ (n:ℝ),mul_comm _ (b:ℝ)]
  exact_mod_cast v.compare t

theorem Basis.upper (p : 0 < n) (h : P (m • u) (n • x)) : val P u x ≤ (m:ℝ)/n :=
  csSup_le ⟨_,v.at_zero x⟩ (v.top h p)

theorem Basis.bdd (x : M) : BddAbove (cuts P u x) := by
  obtain ⟨m,h⟩ := v.bound x
  exact ⟨_,v.top (n:=1) (by simpa using h) one_pos⟩

theorem Basis.lower (p : 0 < n) (h : P (n • x) (m • u)) : (m:ℝ)/n ≤ val P u x :=
  le_csSup (v.bdd x) ⟨m,n,p,h,rfl⟩

theorem Basis.mono (e : P x y) : val P u y ≤ val P u x := by
  apply csSup_le ⟨_,v.at_zero y⟩
  rintro _ ⟨a,b,p,h,rfl⟩
  exact v.lower p (v.trans (v.many e b) h)

theorem Basis.one : val P u u = 1 := by
  have h := le_antisymm (v.upper (m:=1) (n:=1) one_pos (v.refl _))
    (v.lower one_pos (v.refl _))
  simpa using h

theorem Basis.bounds (x : M) (_p : 0 < n) :
    ∃ a : ℕ, P (n • x) (a • u) ∧ P ((a+1) • u) (n • x) := by
  classical
  obtain ⟨m,h⟩ := v.bound (n • x)
  have b : ∃ t : ℕ, ¬P (n • x) ((t+1) • u) :=
    ⟨m,fun f => by have g := v.compare (v.trans h f); omega⟩
  refine ⟨Nat.find b,?_,(v.total _ _).resolve_left (Nat.find_spec b)⟩
  by_cases q : Nat.find b = 0
  · rw [q,zero_smul]; exact v.zero _
  have e := not_not.mp (Nat.find_min b (show Nat.find b-1 < Nat.find b by omega))
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find b)] at e

theorem Basis.sum (x y : M) : val P u (x+y) = val P u x + val P u y := by
  have near (n : ℕ) (p : 0 < n) :
      |val P u (x+y) - (val P u x + val P u y)| ≤ 2 / n := by
    obtain ⟨a,f,g⟩ := v.bounds x p
    obtain ⟨b,h,i⟩ := v.bounds y p
    have lo := v.join f h
    have hi := v.join g i
    rw [← smul_add,← add_smul] at lo
    rw [← add_smul,← smul_add] at hi
    have H := v.upper p hi
    have L := v.lower p lo
    have X := v.upper p g
    have Y := v.upper p i
    simp only [Nat.cast_add,Nat.cast_one,add_div] at H L X Y
    rw [abs_le]
    have k : 2 / (n:ℝ) = 1 / (n:ℝ) + 1 / (n:ℝ) := by ring
    constructor <;> linarith [v.lower p f,v.lower p h]
  by_contra h
  have l := abs_pos.mpr (sub_ne_zero.mpr h)
  obtain ⟨n,p⟩ := exists_nat_gt (2 / |val P u (x+y) - (val P u x + val P u y)|)
  have q : 0 < (n:ℝ) := (by positivity : 0 < 2 / |val P u (x+y) - (val P u x + val P u y)|).trans p
  exact (near n (by exact_mod_cast q)).not_gt ((div_lt_iff₀ q).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ l).mp p))

end NestOrder
#print axioms NestOrder.Basis
#print axioms NestOrder.cuts
#print axioms NestOrder.val
#print axioms NestOrder.Basis.at_zero
#print axioms NestOrder.Basis.compare
#print axioms NestOrder.Basis.top
#print axioms NestOrder.Basis.upper
#print axioms NestOrder.Basis.bdd
#print axioms NestOrder.Basis.lower
#print axioms NestOrder.Basis.mono
#print axioms NestOrder.Basis.one
#print axioms NestOrder.Basis.bounds
#print axioms NestOrder.Basis.sum
