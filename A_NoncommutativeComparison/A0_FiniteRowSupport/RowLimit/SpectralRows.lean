import SpectralLetters

noncomputable section
namespace ListSpectrum
open QuantumCommon RowLists
open scoped ENNReal Classical
set_option maxHeartbeats 1200000
variable {T : Type}

def shared (X : Table T) : Prop := ∃ a, ∀ i, X.row i a ≠ 0

def constant (X : Table T) : Prop := ∀ i j, X.row i = X.row j

def ordered (X Y : Table T) : Prop :=
  (∀ i j, X.row i = X.row j → Y.row i = Y.row j) ∧
  (∀ i j, contains (X.row i) (X.row j) → contains (Y.row i) (Y.row j))

theorem shared_iff [Fintype T] {X Y : Table T} (h : shared X) :
    point Y ∈ cone (point X) ↔ ordered X Y ∧ shared Y := by
  rw [cone_iff]
  obtain ⟨a,ha⟩ := h
  constructor
  · rintro ⟨e,f,g⟩
    obtain ⟨b,hb⟩ := g a
    exact ⟨⟨e,f⟩,b,fun i => hb (ha i)⟩
  rintro ⟨⟨e,f⟩,b,hb⟩
  exact ⟨e,f,fun _ => ⟨b,fun i _ => hb i⟩⟩

theorem constant_zero {Y : Table T} (h : shared Y) (k : constant Y) : point Y ≤ 0 := by
  change kernel (vac T).row Y.row
  obtain ⟨a,ha⟩ := h
  cases isEmpty_or_nonempty T with
  | inl h =>
    refine ⟨fun b _ => if b = a then 1 else 0,fun b _ => by dsimp; split <;> simp,
      fun _ => by simp, fun t => isEmptyElim t⟩
  | inr h =>
    obtain ⟨t⟩ := h
    refine ⟨fun b _ => Y.row t b,fun b _ => Y.nonneg t b,fun _ => Y.norm t,?_⟩
    intro i b
    change ∑ _ : Unit, Y.row t b * 1 = Y.row i b
    simp [k t i]

def restrict (X : Table T) (L : Set T) : Table L where
  I := X.I
  row i := X.row i
  nonneg i := X.nonneg i
  norm i := X.norm i

theorem shared_restrict (X : Table T) (j : Family (fun i => diagLaw (X.row i))) :
    shared (restrict X j.val) := by
  obtain ⟨a,ha⟩ := (letters_iff _ _).mp j.property.1
  exact ⟨a,fun i => ha i.property⟩

def listValue [Fintype T] (X Y : Table T) (h : shared X) : ℝ≥0∞ :=
  if k : ordered X Y ∧ shared Y then
    if constant Y then ∞
    else (envelope (origin (point X)) ⟨point Y,(shared_iff h).mpr k⟩)⁻¹
  else 0

theorem one_list [Fintype T] (X Y : Table T) (h : shared X) :
    capacity (point X) (point Y) = listValue X Y h := by
  unfold listValue
  split
  next k =>
    split
    · exact zero_top base (constant_zero k.2 ‹_›)
    exact inside_inverse ((shared_iff h).mpr k)
  next k => exact outside_zero (fun e => k ((shared_iff h).mp e))

end ListSpectrum

#print axioms ListSpectrum.shared
#print axioms ListSpectrum.constant
#print axioms ListSpectrum.ordered
#print axioms ListSpectrum.shared_iff
#print axioms ListSpectrum.constant_zero
#print axioms ListSpectrum.restrict
#print axioms ListSpectrum.shared_restrict
#print axioms ListSpectrum.listValue
#print axioms ListSpectrum.one_list
