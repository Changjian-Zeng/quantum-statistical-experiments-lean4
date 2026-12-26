import PairPeak

noncomputable section
namespace SpinPair
open Real QuantumCommon SpinGrouped SpinLattice
set_option maxHeartbeats 1500000

variable {n m : ℕ} {p q c s L κ ε β C r x y σ ρ T μ : ℝ}

abbrev Slot (n : ℕ) (k : Block n) := Σ t : ℕ, Fin t ↪ Level (n:=n) k

def cutSlot (e : Cut n p L) (r σ : ℝ) (k : Block n) : Slot n k :=
  if |blockFraction (n:=n) k-r| < σ then ⟨e.count k,e.point k⟩
  else ⟨0,⟨Fin.elim0,fun i => Fin.elim0 i⟩⟩

def trim (e : Cut n p L) (r σ : ℝ) : Cut n p L where
  count k := (cutSlot e r σ k).1
  point k := (cutSlot e r σ k).2
  valid k := by
    show ∀ i, retained p L (place (n:=n) k ((cutSlot e r σ k).2 i))
    unfold cutSlot
    by_cases u : |blockFraction (n:=n) k-r| < σ
    · rw [ite_eq_left u]; exact e.valid k
    · rw [ite_eq_right u]; exact fun i => Fin.elim0 i

theorem included {e g : Cut n p L} (h : σ ≤ ρ) (he : Inner e r x ρ)
    (hg : Inner g r x σ) (k : Block n) :
    Set.range (g.point k) ⊆ Set.range ((trim e r σ).point k) := by
  intro i hi
  obtain ⟨u,v,w⟩ := (hg k i).mp hi
  change i ∈ Set.range (cutSlot e r σ k).2
  rw [cutSlot,ite_eq_left u]
  exact (he k i).mpr ⟨u.trans_le h,v.trans_le h,w⟩

theorem trim_far {e g : Cut n p L} {f h : Cut n q L} (le : σ ≤ ρ)
    (he : Inner e r x ρ) (hg : Inner g r x σ) (hf : Inner f r y ρ) (hh : Inner h r y σ)
    (u : g.Outside h c s C β m) : (trim e r σ).Outside (trim f r σ) c s C β m := by
  intro k i j hi hj d
  apply u k i j hi hj
  exact d.imp (fun a t => a (included le he hg k t)) (fun a t => a (included le hf hh k t))

def Good (p L T μ : ℝ) (e : Cut n p L) : Prop :=
  ∀ k (i : Fin (e.count k)), (i.val:ℝ) < T → weight p (place k (e.point k i)) ≤ μ

theorem trim_good {e : Cut n p L}
    (h : ∀ k (i : Fin (e.count k)), |blockFraction (n:=n) k-r| < σ →
      (i.val:ℝ) < T → weight p (place k (e.point k i)) ≤ μ) :
    Good p L T μ (trim e r σ) := by
  intro k
  change ∀ i : Fin (cutSlot e r σ k).1, (i.val:ℝ) < T →
    weight p (place k ((cutSlot e r σ k).2 i)) ≤ μ
  rw [cutSlot]
  by_cases u : |blockFraction (n:=n) k-r| < σ
  · rw [ite_eq_left u]; exact fun i => h k i u
  · rw [ite_eq_right u]; exact fun i => Fin.elim0 i

def onSlot (n m : ℕ) (k : Block n) (p q c s κ ε β C : ℝ) (e f : Slot n k) :=
  let d := ((n-m:ℕ):ℝ)
  Panel p q c s κ ε n d (share β C d e.1) (share β C d f.1) m
    (weight p ∘ (place (n:=n) k ∘ e.2)) (weight q ∘ (place (n:=n) k ∘ f.2))
    (fun i j => spinTurn c s n (place k (e.2 i)) (place k (f.2 j)))

theorem trim_near {e : Cut n p L} {f : Cut n q L} (h : e.Near f c s κ ε β C m)
    (r σ : ℝ) : (trim e r σ).Near (trim f r σ) c s κ ε β C m := by
  intro k
  change onSlot n m k p q c s κ ε β C (cutSlot e r σ k) (cutSlot f r σ k)
  unfold cutSlot
  split
  · exact h k
  exact Or.inl ⟨fun i => Fin.elim0 i,by simp [share],by simp [share]⟩

end SpinPair
