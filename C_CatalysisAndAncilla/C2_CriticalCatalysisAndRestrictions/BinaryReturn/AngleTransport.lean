import AngleSupport

noncomputable section
namespace AngleExtension
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagAngles FlagMixture FlagPowers Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1750000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  {X Y : Matrix I I ℂ} {S T U V G H : Matrix O O ℂ} {s C : ℝ}

variable {R D : Type} [Fintype R] [Fintype D]

omit [Fintype R] in
theorem single_action (hx : X.PosSemidef) {x : Bool → ℂ} {u : R → Bool → ℂ}
    (K : R → Unit → Matrix (Bool × O) (I × Bool) ℂ)
    (A : R → Matrix O O ℂ)
    (hu : ∀ r, rayInner (u r) (u r) = 1)
    (k : ∀ r, branch X x (K r ()) = ray (u r) ⊗ₖ A r)
    (y : Bool → ℂ) (v : R → Bool → ℂ)
    (L : D → Matrix (R × Unit × Bool × O) (I × Bool) ℂ)
    (act : let M := stack (placed (stripped X x K u) v)
      applyFamily L (column X y * (column X y)ᴴ) = M * Mᴴ) (r : R) :
    applyFamily (FlagPowers.take L r) (X ⊗ₖ ray y) = ray (v r) ⊗ₖ A r := by
  let F := rayOut O (v r) * (rayOut O (u r))ᴴ
  have e : applyFamily (FlagPowers.take L r) (X ⊗ₖ ray y) =
      F * branch X x (K r ()) * Fᴴ := by
    dsimp only at act
    rw [← column_state hx,take_action L _ _ act r,Fintype.sum_unique]
    simp only [placed,stripped,F,branch,conjTranspose_mul,Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc (column X x) (column X x)ᴴ,column_state hx]
  have p : F * rayOut O (u r) = rayOut O (v r) := by
    rw [show F = rayOut O (v r) * (rayOut O (u r))ᴴ from rfl,Matrix.mul_assoc,rayOut_inner,hu,
      one_smul,Matrix.mul_one]
  rw [e,k,← FlagAngles.expand,← Matrix.mul_assoc,← Matrix.mul_assoc,p,Matrix.mul_assoc,
    ← conjTranspose_mul,p,FlagAngles.expand]

theorem transported (hx : X.PosSemidef) (hy : Y.PosSemidef) (tx : X.trace = 1) (tv : V.trace = 1)
    (x y : Bool → ℂ) (u v : R → Bool → ℂ) (K : R → Matrix (Bool × O) (I × Bool) ℂ)
    (l : rayInner x x = 1) (r : rayInner y y = 1)
    (hu : ∀ j, rayInner (u j) (u j) = 1) (hv : ∀ j, rayInner (v j) (v j) = 1)
    (tp : ∑ j, (K j)ᴴ * K j = 1)
    (i : ∀ j, lands S (u j) (branch X x (K j))) (j : ∀ k, lands T (v k) (branch Y y (K k)))
    (A B : R → Matrix O O ℂ)
    (a : ∀ k, branch X x (K k) = ray (u k) ⊗ₖ A k)
    (b : ∀ k, branch Y y (K k) = ray (v k) ⊗ₖ B k)
    (c : Disk) (src : Disk) (dst : R → Disk)
    (f : src.val = rayInner x y) (g : ∀ k, (dst k).val = rayInner (u k) (v k)) :
    ∃ L : R → Unit × (Unit ⊕ I × Bool) → Matrix (Bool × O) (I × Bool) ℂ,
      (∑ k, ∑ t, (L k t)ᴴ * L k t = 1) ∧
      (∀ k, applyFamily (L k) (X ⊗ₖ ray north) = ray north ⊗ₖ A k) ∧
      (∀ k, applyFamily (L k) (Y ⊗ₖ ray (south (c * src).val)) =
        ray (south (c * dst k).val) ⊗ₖ B k) := by
  classical
  have no : Nonempty O := by
    by_contra h
    let _ : IsEmpty O := ⟨fun i => h ⟨i⟩⟩
    simp [Matrix.trace] at tv
  obtain ⟨o⟩ := no
  have nr : Nonempty R := by
    by_contra h
    let _ : IsEmpty R := ⟨fun i => h ⟨i⟩⟩
    have z := congrArg (fun P => (column X x)ᴴ * P * column X x) tp
    simp only [Finset.univ_eq_empty,Finset.sum_empty,Matrix.mul_zero,Matrix.zero_mul,
      Matrix.mul_one,column_pair,l,one_smul,(CFC.sqrt_nonneg X).posSemidef.isHermitian.eq,
      CFC.sqrt_mul_sqrt_self X hx.nonneg] at z
    rw [← z,trace_zero] at tx
    exact zero_ne_one tx
  obtain ⟨k₀⟩ := nr
  let K' := fun k (_ : Unit) => K k
  have t : ∑ k, ∑ m, (K' k m)ᴴ * K' k m = 1 := by simpa [K'] using tp
  let w := fun _ : R => north
  let z := fun k : R => south (c*dst k).val
  let y' := south (c*src).val
  have h₁ (k) : rayInner (w k) (w k) = 1 := north_unit
  have h₂ (k) : rayInner (z k) (z k) = 1 := south_unit (c*dst k).small
  have h₃ : rayInner y' y' = 1 := south_unit (c*src).small
  have p := restore hx x K' u hu (fun k _ => i k)
  have q := restore hy y K' v hv (fun k _ => j k)
  obtain ⟨L,ht,ha,hb⟩ := joint_frame _ _ _ _
    (transport X X _ t _ _ _ _ north north u u w w 1 p p
      (by rw [north_unit,l,one_mul]) (fun k => by rw [hu k,h₁ k,one_mul]))
    (transport Y Y _ t _ _ _ _ y' y' v v z z 1 q q
      (by rw [h₃,r,one_mul]) (fun k => by rw [hv k,h₂ k,one_mul]))
    (transport X Y _ t _ _ _ _ north y' u v w z c.val p q
      (by rw [← f]; exact FlagPowers.pair _) (fun k => by rw [← g k]; exact FlagPowers.pair _))
    (k₀,(),false,o)
  exact ⟨FlagPowers.take L,take_tp L ht,single_action hx K' A hu a north w L ha,
    single_action hy K' B hv b y' z L hb⟩

end AngleExtension
