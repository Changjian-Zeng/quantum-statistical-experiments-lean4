import AngleTilt

noncomputable section
namespace FlagAngles
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagMixture
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1550000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ}

/-- A single real slope is tested with a finite list of qubit pairs.
The same instrument serves the two rows at every starting label. -/
structure Local (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) (s : ℝ) where
  J : Type
  [finite : Fintype J]
  [dec : DecidableEq J]
  R : Type
  [branches : Fintype R]
  a : J → ℝ
  u : J → Bool → ℂ
  v : J → Bool → ℂ
  K : J → J → R → Matrix (Bool × O) (I × Bool) ℂ
  move : J → J → R → ℝ
  pos : ∀ j, 0 < a j
  mass : ∑ j, a j = 1
  unitL : ∀ j, rayInner (u j) (u j) = 1
  unitR : ∀ j, rayInner (v j) (v j) = 1
  nz : ∀ j, rayInner (u j) (v j) ≠ 0
  tp : ∀ j, ∑ k, ∑ r, (K j k r)ᴴ * K j k r = 1
  rangeL : ∀ j k r, lands U (u k) (K j k r * input X u j * (K j k r)ᴴ)
  rangeR : ∀ j k r, lands V (v k) (K j k r * input Y v j * (K j k r)ᴴ)
  left : Fit a (input X u) (output U u) K move s
  right : Fit a (input Y v) (output V v) K move (s-1)

attribute [instance] Local.finite Local.dec Local.branches

def Table.trial (p : Table X Y U V) (s : ℝ) : Local X Y U V s :=
  ⟨p.J,p.R,p.weight s,p.u,p.v,p.K,p.move,p.weight_pos s,p.weight_sum s,
    p.unitL,p.unitR,p.nz,p.left.tp,row_lands p.left p.ha p.unitL,
    row_lands p.right p.hb p.unitR,p.left_fit s,p.right_fit s⟩

theorem table_iff (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1) (tu : U.trace = 1) (tv : V.trace = 1) :
    HasPureReturn X Y U V ↔ Nonempty (Table X Y U V) :=
  ⟨fun h => table_of_pure h hx hy tx ty tu tv,fun h => h.elim assemble⟩

theorem exact_trials (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1) (tu : U.trace = 1) (tv : V.trace = 1)
    (h : HasPureReturn X Y U V) : ∀ s, Nonempty (Local X Y U V s) :=
  fun s => (table_of_pure h hx hy tx ty tu tv).map (fun p => p.trial s)

theorem path_tables (hx : X.PosSemidef) (hy : Y.PosSemidef) (e : Exclusive X Y)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1) :
    Extended (Pure X Y) U V ↔ ∀ d : ℝ, 0 < d → d < 1 → Nonempty (Table X Y (blend d U V) V) := by
  rw [path_iff hx e tx ty hu hv tu tv]
  exact forall_congr' fun d => forall_congr' fun _ => forall_congr' fun _ =>
    table_iff hx hy tx ty (by simp only [blend,trace_add,trace_smul,tu,tv,
      ← add_smul,sub_add_cancel,one_smul]) tv

theorem crossing_trials (hx : X.PosSemidef) (hy : Y.PosSemidef) (e : ¬ Nested X Y)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1)
    (h : Extended (Pure X Y) U V) :
    ∀ d : ℝ, 0 < d → d < 1 → ∀ s, Nonempty (Local X Y (blend d U V) V s) := by
  intro d hd hd'
  have p := (crossing hx e tx ty hu hv tu tv).mp h d hd hd'
  exact exact_trials hx hy tx ty (by simp only [blend,trace_add,trace_smul,tu,tv,
    ← add_smul,sub_add_cancel,one_smul]) tv p

end FlagAngles
