import SpinPanel

noncomputable section
namespace SpinLattice
open Real QuantumCommon SpinGrouped
set_option maxHeartbeats 1500000
abbrev Block (n : ℕ) := Fin (n/2+1)
abbrev Level {n : ℕ} (b : Block n) := Fin (n-2*b.val+1)
variable {n m : ℕ} {p q c s L : ℝ}

def retained (p L : ℝ) (x : spinSpace n) :=
  rate p x ≤ (n:ℝ)*L+4*log ((n:ℝ)+1)

structure Cut (n : ℕ) (p L : ℝ) where
  count : Block n → ℕ
  point : ∀ b, Fin (count b) ↪ Level (n:=n) b
  valid : ∀ b i, retained p L (place (n:=n) b (point b i))

namespace Cut
variable (e : Cut n p L) (f : Cut n q L)

def tail (b : Block n) :=
  {i : Level (n:=n) b // retained p L (place b i) ∧ i ∉ Set.range (e.point b)}

instance finite_tail (b : Block n) : Fintype (e.tail b) := by
  classical
  unfold tail
  infer_instance

abbrev Part (b : Block n) := Columns e.count e.tail b
abbrev Domain := Σ b, e.Part b

def key (b : Block n) : e.Part b ↪ Level (n:=n) b where
  toFun := Sum.elim (e.point b) (fun i => i.val)
  inj' := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl ((e.point b).injective h)
    · exact False.elim (j.property.2 ⟨i,h⟩)
    · exact False.elim (i.property.2 ⟨j,Eq.symm h⟩)
    · exact congrArg Sum.inr (Subtype.ext h)

def embed : e.Domain ↪ spinSpace n where
  toFun x := ⟨x.1,e.key x.1 x.2⟩
  inj' := by
    rintro ⟨b,i⟩ ⟨a,j⟩ h
    obtain ⟨rfl,h⟩ := Sigma.mk.inj h
    exact congrArg (Sigma.mk b) ((e.key b).injective (eq_of_heq h))

theorem mem (x : e.Domain) : retained p L (e.embed x) := by
  rcases x with ⟨b,i|i⟩
  · exact e.valid b i
  · exact i.property.1

theorem covers (x : spinSpace n) (h : retained p L x) : x ∈ Set.range e.embed := by
  classical
  rcases x with ⟨b,i⟩
  by_cases g : i ∈ Set.range (e.point b)
  · obtain ⟨j,rfl⟩ := g
    exact ⟨⟨b,.inl j⟩,rfl⟩
  · exact ⟨⟨b,.inr ⟨i,h,g⟩⟩,rfl⟩

def corner (c s : ℝ) (b : Block n) (i : Fin (e.count b)) (j : Fin (f.count b)) :=
  spinTurn c s n (place b (e.point b i)) (place b (f.point b j))

def core (c s : ℝ) := component e.tail f.tail (e.corner f c s)

theorem separate (x : e.Domain) (y : f.Domain)
    (h : spinTurn c s n (e.embed x) (f.embed y) ≠ e.core f c s x y) :
    ∃ (b : Block n) (i j : Level (n:=n) b),
      e.embed x = place b i ∧ f.embed y = place b j ∧ e.core f c s x y = 0 ∧
      (i ∉ Set.range (e.point b) ∨ j ∉ Set.range (f.point b)) := by
  rcases x with ⟨b,i⟩
  rcases y with ⟨a,j⟩
  by_cases t : a = b
  · subst a
    refine ⟨b,e.key b i,f.key b j,rfl,rfl,?_⟩
    rcases i with i|i <;> rcases j with j|j
    · exact False.elim (h (by simp [core,component,entries,padded]; rfl))
    · exact ⟨by simp [core,component,entries,padded],Or.inr j.property.2⟩
    · exact ⟨by simp [core,component,entries,padded],Or.inl i.property.2⟩
    · exact ⟨by simp [core,component,entries,padded],Or.inl i.property.2⟩
  · apply False.elim
    apply h
    simp [core,component,entries,t]
    unfold spinTurn
    apply Matrix.blockDiagonal'_apply_ne
    exact Ne.symm t

end Cut
end SpinLattice
