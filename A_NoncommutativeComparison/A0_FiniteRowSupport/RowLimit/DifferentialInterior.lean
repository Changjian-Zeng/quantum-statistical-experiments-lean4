import DifferentialLaw

noncomputable section
namespace RowDifferential
open QuantumCommon RowLists ListSpectrum RowSpectrum RowCompare Real RowMask RowTransform
open PositiveCharacters (Strict)
open scoped Classical
set_option maxHeartbeats 2400000
variable {T J : Type} [Fintype J] {X : Table T} {i : T} {D : RowCompare.System X → ℝ}


def projectAt (X : Table T) (i j : T) :=
  if X.row j = X.row i then i else representative X j

theorem project_row (X : Table T) (i j : T) :
    X.row (projectAt X i j) = X.row j := by
  unfold projectAt
  split
  next h => exact h.symm
  exact representative_row X j

theorem project_eq {j k : T} (h : X.row j = X.row k) :
    projectAt X i j = projectAt X i k := by
  unfold projectAt
  rw [h,representative_eq h]

def restrictAt (X : Table T) (i : T) (x : T → ℝ) (hx : Strict x) : Letter X where
  x j := x (projectAt X i j)
  nn _ := (hx _).le
  equal _ _ e := congrArg x (project_eq e)
  inc _ _ _ _ := (hx _).ne'

theorem restrict_center (X : Table T) (i : T) (x : T → ℝ) (hx : Strict x) :
    (restrictAt X i x hx).x i = x i := by simp [restrictAt,projectAt]

def interior (i : T) (D : RowCompare.System X → ℝ) (x : T → ℝ) :=
  if hx : Strict x then entry D (restrictAt X i x hx) else 0

theorem interior_eq (i : T) (D : RowCompare.System X → ℝ) (v : Letter X) (hv : Strict v.x) :
    interior i D v.x = entry D v := by
  rw [interior,dite_eq_left hv]
  exact congrArg (entry D) (Letter.ext fun j => v.equal _ _ (project_row X i j))

theorem Law.product (h : Law i D) : PositiveCharacters.Leibniz (interior i D) i := by
  intro x hx y hy
  have hp : Strict (x*y) := fun j => mul_pos (hx j) (hy j)
  unfold interior
  rw [dite_eq_left hp,dite_eq_left hx,dite_eq_left hy]
  have e := h.entry_mul (restrictAt X i x hx) (restrictAt X i y hy)
  rw [restrict_center,restrict_center] at e
  exact e

theorem Law.homogeneous (h : Law i D) :
    PositiveCharacters.DegreeOne (interior i D) := by
  intro a ha x hx
  let c : T → ℝ := fun _ => a
  have hc : Strict c := fun _ => ha
  have hz : interior i D c = 0 := by
    rw [interior,dite_eq_left hc]
    exact h.constant a ha _ fun _ => rfl
  change interior i D (c*x) = a * interior i D x
  rw [h.product c hc x hx,hz,mul_zero,add_zero]

theorem Law.sub (h : Law i D) : PositiveCharacters.Sub (interior i D) := by
  intro x hx y hy
  have hp : Strict (x+y) := fun j => add_pos (hx j) (hy j)
  unfold interior
  rw [dite_eq_left hp,dite_eq_left hx,dite_eq_left hy]
  exact h.entry_sub _ _

theorem Law.full [Fintype T] (h : Law i D) :
    ∃ a : T → ℝ, (∀ j, 0 ≤ a j) ∧ a i = 0 ∧ ∀ v : Letter X, Strict v.x →
      entry D v = v.x i * ∑ j, a j * (log (v.x i) - log (v.x j)) := by
  obtain ⟨a,p,z,e⟩ := PositiveCharacters.drift_form h.product h.homogeneous h.sub
  refine ⟨a,p,z,fun v hv => ?_⟩
  rw [← interior_eq i D v hv]
  exact e _ hv

end RowDifferential
