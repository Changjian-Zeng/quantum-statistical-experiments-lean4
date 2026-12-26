import SpinCut

noncomputable section
namespace SpinLattice
open QuantumCommon SpinGrouped Real
set_option maxHeartbeats 1300000

/-- Enumerate a finite interval in descending order, allowing empty intervals. -/
theorem finite_slice (H : ℕ) (S : Fin (H+1) → Prop)
    (conv : ∀ i j k, i ≤ j → j ≤ k → S i → S k → S j) :
    ∃ (M u : ℕ) (f : Fin M ↪ Fin (H+1)),
      (∀ j, j ∈ Set.range f ↔ S j) ∧ u ≤ H ∧ M ≤ u+1 ∧
      ∀ i, (f i).val = u-i.val := by
  classical
  let A := Finset.univ.filter S
  have mem (j) : j ∈ A ↔ S j := by simp [A]
  by_cases h : A.Nonempty
  · let l := A.min' h
    let u := A.max' h
    have hl : l ∈ A := Finset.min'_mem A h
    have hu : u ∈ A := Finset.max'_mem A h
    have le : l.val ≤ u.val := Finset.le_max' A l hl
    let M := u.val+1-l.val
    have e : M+l.val = u.val+1 := Nat.sub_add_cancel (by omega)
    let f : Fin M ↪ Fin (H+1) := {
      toFun := fun i => ⟨u.val-i.val,by omega⟩
      inj' := by
        intro i j eq
        have g := congrArg Fin.val eq
        dsimp only at g
        omega }
    refine ⟨M,u.val,f,?_,by omega,by omega,fun i => rfl⟩
    intro j
    constructor
    · rintro ⟨i,rfl⟩
      apply conv l (f i) u _ _ ((mem l).mp hl) ((mem u).mp hu)
      · change l.val ≤ u.val-i.val
        omega
      · change u.val-i.val ≤ u.val
        omega
    · intro hj
      have ma := (mem j).mpr hj
      have lo : l.val ≤ j.val := Finset.min'_le A j ma
      have hi : j.val ≤ u.val := Finset.le_max' A j ma
      refine ⟨⟨u.val-j.val,by omega⟩,Fin.ext ?_⟩
      change u.val-(u.val-j.val) = j.val
      omega
  · let f : Fin 0 ↪ Fin (H+1) := ⟨Fin.elim0,fun i => Fin.elim0 i⟩
    refine ⟨0,0,f,?_,by omega,by omega,fun i => Fin.elim0 i⟩
    intro j
    exact ⟨fun ⟨i,_⟩ => Fin.elim0 i,fun hj => (h ⟨j,(mem j).mpr hj⟩).elim⟩

variable {n : ℕ} {p L : ℝ}

def slice (p L : ℝ) (P : Block n → Prop) (x₀ x₁ : ℝ)
    (b : Block n) (i : Level (n:=n) b) : Prop :=
  P b ∧ x₀ < (i.val:ℝ)/((n-2*b.val:ℕ):ℝ) ∧
  (i.val:ℝ)/((n-2*b.val:ℕ):ℝ) < x₁ ∧ retained p L (place b i)

theorem slice_convex (p L : ℝ) (P : Block n → Prop) (x₀ x₁ : ℝ)
    (b : Block n) (i j k : Level (n:=n) b) (h : i ≤ j) (g : j ≤ k)
    (u : slice p L P x₀ x₁ b i) (v : slice p L P x₀ x₁ b k) :
    slice p L P x₀ x₁ b j := by
  have a : (i.val:ℝ) ≤ j.val := Nat.cast_le.mpr h
  have z : (j.val:ℝ) ≤ k.val := Nat.cast_le.mpr g
  refine ⟨u.1,u.2.1.trans_le (div_le_div_of_nonneg_right a (by positivity)),
    lt_of_le_of_lt (div_le_div_of_nonneg_right z (by positivity)) v.2.2.1,?_⟩
  have t := u.2.2.2
  have s := v.2.2.2
  simp only [retained,rate,place] at t s ⊢
  rcases le_total 0 (spinSlope p) with e|e
  · exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left z e)).trans s
  · exact (add_le_add le_rfl (mul_le_mul_of_nonpos_left a e)).trans t

theorem interval_cut (n : ℕ) (p L : ℝ) (P : Block n → Prop) (x₀ x₁ : ℝ) :
    ∃ (e : Cut n p L) (start : Block n → ℕ),
      (∀ (b : Block n) (i : Level (n:=n) b), i ∈ Set.range (e.point b) ↔
        P b ∧ x₀ < (i.val:ℝ)/((n-2*b.val:ℕ):ℝ) ∧
        (i.val:ℝ)/((n-2*b.val:ℕ):ℝ) < x₁ ∧ retained p L (place b i)) ∧
      (∀ b, start b ≤ n-2*b.val) ∧ (∀ b, e.count b ≤ start b+1) ∧
      ∀ b i, (e.point b i).val = start b-i.val := by
  have data := fun (b : Block n) =>
    finite_slice (n-2*b.val) (slice p L P x₀ x₁ b) (slice_convex p L P x₀ x₁ b)
  choose M u f hf using data
  let e : Cut n p L := {
    count := M
    point := f
    valid := fun b i => (((hf b).1 (f b i)).mp ⟨i,rfl⟩).2.2.2 }
  exact ⟨e,u,fun b => (hf b).1,fun b => (hf b).2.1,
    fun b => (hf b).2.2.1,fun b => (hf b).2.2.2⟩

theorem shifted_bounds {k w u : ℕ} (e : Cut n p L) (b : Block n) (z : ℤ)
    (hm : 0 < e.count b) (hu : u ≤ n-2*b.val) (hl : e.count b ≤ u+1)
    (order : ∀ i, (e.point b i).val = u-i.val)
    (moves : ∀ i, (w:ℤ) ≤ ((e.point b i).val:ℤ)+z ∧ ((e.point b i).val:ℤ)+z+w ≤ k) :
    ∃ D : Bounds (n-2*b.val) k (e.count b) w,
      ⇑(e.point b) = D.line.src ∧ (D.stop:ℤ)-D.start = z := by
  have f := moves ⟨0,hm⟩
  have g := moves ⟨e.count b-1,by omega⟩
  rw [order] at f g
  dsimp only at f g
  have hs : (e.count b:ℤ)+w ≤ (u:ℤ)+z+1 := by omega
  have ht : (u:ℤ)+z+w ≤ k := by omega
  have hp : 0 ≤ (u:ℤ)+z := by omega
  refine ⟨Bounds.shifted _ _ _ _ _ _ hu hl hs ht hp,?_,Bounds.shift_eq _ _ _ _ _ _ hu hl hs ht hp⟩
  exact funext fun i => Fin.ext (order i)

theorem slice_bounds {k w u : ℕ} (e : Cut n p L) (b : Block n) (z : ℤ)
    {P : Block n → Prop} {x₀ x₁ : ℝ}
    (hm : 0 < e.count b) (hu : u ≤ n-2*b.val) (hl : e.count b ≤ u+1)
    (order : ∀ i, (e.point b i).val = u-i.val)
    (mem : ∀ i, i ∈ Set.range (e.point b) ↔ slice p L P x₀ x₁ b i)
    (moves : ∀ i : Level (n:=n) b, slice p L P x₀ x₁ b i →
      (w:ℤ) ≤ (i.val:ℤ)+z ∧ (i.val:ℤ)+z+w ≤ k) :
    ∃ D : Bounds (n-2*b.val) k (e.count b) w,
      ⇑(e.point b) = D.line.src ∧ (D.stop:ℤ)-D.start = z :=
  shifted_bounds e b z hm hu hl order (fun i => moves _ ((mem _).mp ⟨i,rfl⟩))

end SpinLattice
