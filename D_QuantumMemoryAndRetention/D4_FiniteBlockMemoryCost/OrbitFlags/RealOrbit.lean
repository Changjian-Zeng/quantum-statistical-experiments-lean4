import QuantumCommon.Core

noncomputable section
namespace LieMemory
open Matrix Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

abbrev Space (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

variable {d : ℕ}

def action (X : Space d) : Space d →ₗ[ℝ] Space d where
  toFun Y := Complex.I • (X*Y - Y*X)
  map_add' := by
    intro U V
    rw [Matrix.mul_add, Matrix.add_mul, add_sub_add_comm, smul_add]
  map_smul' := by
    intro r Y
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_comm, RingHom.id_apply]

theorem action_hermitian {X Y : Space d} (h : X.IsHermitian) (k : Y.IsHermitian) :
    (action X Y).IsHermitian := by
  change (Complex.I • (X*Y - Y*X))ᴴ = _
  rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
      h.eq, k.eq, Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]
  rfl

def ClosedUnderAction (V : Submodule ℝ (Space d)) :=
  ∀ X ∈ V, ∀ Y ∈ V, action X Y ∈ V

def hull (S : Set (Space d)) : Submodule ℝ (Space d) where
  carrier := {X | ∀ V : Submodule ℝ (Space d), ClosedUnderAction V → S ⊆ V → X ∈ V}
  add_mem' hx hy V hV i := V.add_mem (hx V hV i) (hy V hV i)
  zero_mem' V _ _ := V.zero_mem
  smul_mem' r _ hx V hV i := V.smul_mem r (hx V hV i)

theorem hull_includes (S : Set (Space d)) : S ⊆ hull S :=
  fun _ hx _ _ i => i hx

theorem hull_closed (S : Set (Space d)) : ClosedUnderAction (hull S) :=
  fun X hx Y hy V hv i => hv X (hx V hv i) Y (hy V hv i)

def hermitianPart (d : ℕ) : Submodule ℝ (Space d) where
  carrier := {X | X.IsHermitian}
  add_mem' hx hy := IsHermitian.add hx hy
  zero_mem' := isHermitian_zero
  smul_mem' _ _ hx := IsHermitian.smul hx (by simp [IsSelfAdjoint])

theorem hull_hermitian {S : Set (Space d)} (h : ∀ X ∈ S, X.IsHermitian) :
    hull S ≤ hermitianPart d :=
  fun _ hx => hx (hermitianPart d) (fun _ ha _ hb => action_hermitian ha hb) (fun _ => h _)

def orbit (V : Submodule ℝ (Space d)) (Z : Space d) := V.map (action Z)

def degree (V : Submodule ℝ (Space d)) (Z : Space d) := finrank ℝ (orbit V Z)

def peak (V : Submodule ℝ (Space d)) := sSup (degree V '' (V : Set (Space d)))

theorem bounded (V : Submodule ℝ (Space d)) : BddAbove (degree V '' (V : Set (Space d))) := by
  refine ⟨finrank ℝ V, ?_⟩
  rintro _ ⟨x,_,rfl⟩
  exact Submodule.finrank_map_le _ _

theorem attained (V : Submodule ℝ (Space d)) : ∃ Z ∈ V, degree V Z = peak V :=
  Nat.sSup_mem (s := degree V '' (V : Set (Space d))) ⟨_,0,V.zero_mem,rfl⟩ (bounded V)

theorem degree_le {V : Submodule ℝ (Space d)} {Z : Space d} (hz : Z ∈ V) :
    degree V Z ≤ peak V := le_csSup (bounded V) ⟨Z,hz,rfl⟩

theorem peak_zero_iff (V : Submodule ℝ (Space d)) :
    peak V = 0 ↔ ∀ X ∈ V, ∀ Y ∈ V, X*Y = Y*X := by
  constructor
  · intro hp X hx Y hy
    have e := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero ((degree_le hx).trans_eq hp))
    have m : action X Y ∈ orbit V X := ⟨Y,hy,rfl⟩
    rw [e,Submodule.mem_bot] at m
    exact sub_eq_zero.mp ((smul_eq_zero.mp m).resolve_left Complex.I_ne_zero)
  · intro h
    obtain ⟨Z,hz,e⟩ := attained V
    rw [← e, degree, Submodule.finrank_eq_zero]
    apply le_bot_iff.mp
    rintro _ ⟨Y,hy,rfl⟩
    rw [Submodule.mem_bot]
    change Complex.I • (Z*Y - Y*Z) = 0
    rw [h Z hz Y hy, sub_self, smul_zero]

def anchor (X : Space d) : Space d := cfc Real.log X

def direction (X Y : Space d) : Space d :=
  let U := cfc (fun x : ℝ => x ^ (-(1:ℝ)/2)) X
  cfc Real.log (U * Y * U)

def generators {h : ℕ} (X : Fin h → Space d) (a : Fin h) :=
  insert (anchor (X a)) (Set.range (fun j => direction (X a) (X j)))

def exponent {h : ℕ} (X : Fin h → Space d) (a : Fin h) :=
  peak (hull (generators X a)) / 2

theorem generated_hermitian {h : ℕ} (X : Fin h → Space d) (a : Fin h) :
    hull (generators X a) ≤ hermitianPart d := by
  apply hull_hermitian
  rintro _ (rfl|⟨j,rfl⟩)
  · exact cfc_predicate Real.log _
  · exact cfc_predicate Real.log _

end LieMemory
