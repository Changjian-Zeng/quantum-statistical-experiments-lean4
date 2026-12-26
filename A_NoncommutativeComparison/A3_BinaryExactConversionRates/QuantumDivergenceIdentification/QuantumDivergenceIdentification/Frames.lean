import QuantumDivergenceIdentification.BlockPowers

noncomputable section
namespace QuantumDivergenceIdentification
open DivergenceBarycenter NestOrder Set
open scoped ENNReal

open Matrix QuantumCommon QCert BlockDiagMemory NestTensor
open scoped Kronecker MatrixOrder ComplexOrder

open WordFixed Real
set_option maxHeartbeats 1300000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : Sq I} {B : Sq J}

open JointGrid
structure Frame where
  D : Type
  [fd : Fintype D]
  [dd : DecidableEq D]
  val : Fin 2 → ℝ → Sq D
  pos : ∀ i s, (val i s).PosDef

attribute [instance] Frame.fd Frame.dd

def Frame.prod (x y : Frame) : Frame where
  D := x.D × y.D
  val := fun i t => x.val i t ⊗ₖ y.val i t
  pos := fun i t => positive_kron (x.pos i t) (y.pos i t)

def Frame.scaled (x : Frame) (r : ℝ) : Frame where
  D := x.D
  val := fun i t => exp (-t*r) • x.val i t
  pos := fun i t => (x.pos i t).smul (exp_pos _)

def Frame.sum (x y : Frame) : Frame where
  D := x.D ⊕ y.D
  val := fun i t => blk (x.val i t) (y.val i t)
  pos := fun i t => positive_sum (x.pos i t) (y.pos i t)

def frame {Z : Fin 2 → Sq I} (hz : ∀ i, IsQuantumState (Z i)) (u : Charts Z) : Frame :=
  ⟨u.F,u.form,chart_definite u hz⟩

def Iso (x y : Frame) : Prop :=
  ∃ U : Matrix x.D y.D ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
    ∀ i t, x.val i t * U = U * y.val i t

theorem restore_iso {Z : Fin 2 → Sq I} (hz : ∀ i, IsQuantumState (Z i))
    (u : Charts Z) (y : Frame) (H : Matrix I y.D ℂ)
    (hi : Hᴴ * H = 1)
    (hc : CommonProj (binFlagProj (Z 0)) (binFlagProj (Z 1)) (H * Hᴴ))
    (h : ∀ i t, y.val i t = Hᴴ * atAnglePower (Z i) (-2*t) * H) :
    Iso (frame hz u) y := by
  have eq : u.H * u.Hᴴ = H * Hᴴ := by
    have a := meet_pull (V := (1 : Sq I)) (binFlagProj_effect _).1.1 (binFlagProj_effect _).1.1
      (binFlagProj_effect _).1.1 (binFlagProj_effect _).1.1 u.common hc (by simp) (by simp)
    simpa using a
  let U := u.Hᴴ * H
  have l : u.H * U = H := by
    unfold U
    rw [← Matrix.mul_assoc,eq,Matrix.mul_assoc,hi,Matrix.mul_one]
  have r : U * Hᴴ = u.Hᴴ := by
    unfold U
    rw [Matrix.mul_assoc,← eq,← Matrix.mul_assoc,u.hi,Matrix.one_mul]
  refine ⟨U,?_,?_,fun i t => ?_⟩
  · change Uᴴ * U = _
    rw [show Uᴴ = Hᴴ * u.H by simp [U],Matrix.mul_assoc,l,hi]
  · change U * Uᴴ = (1 : Sq u.F)
    rw [show Uᴴ = Hᴴ * u.H by simp [U],← Matrix.mul_assoc,r,u.hi]
  · change u.form i t * U = U * y.val i t
    rw [u.form_restore hz,h,Matrix.mul_assoc _ u.H,l,← Matrix.mul_assoc U,
      ← Matrix.mul_assoc U,r]

variable {X : Fin 2 → Sq I} {Y : Fin 2 → Sq J}
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : Charts X) (v : Charts Y)

theorem tensor_frame (w : Charts (fun i => X i ⊗ₖ Y i)) :
    Iso (frame (tensor_state hx hy) w) ((frame hx u).prod (frame hy v)) := by
  refine restore_iso _ w _ (u.H ⊗ₖ v.H) ?_ ?_ ?_
  · change (u.H ⊗ₖ v.H)ᴴ * (u.H ⊗ₖ v.H) = (1 : Sq (u.F × v.F))
    rw [conjTranspose_kronecker,← mul_kronecker_mul,u.hi,v.hi,one_kronecker_one]
  · change CommonProj _ _ ((u.H ⊗ₖ v.H) * (u.H ⊗ₖ v.H)ᴴ)
    rw [conjTranspose_kronecker,← mul_kronecker_mul,
      projection_kron (hx 0).1 (hy 0).1,projection_kron (hx 1).1 (hy 1).1]
    exact u.common.kron v.common (arcOrbitProj_idem _) (arcOrbitProj_idem _)
      (arcOrbitProj_idem _) (arcOrbitProj_idem _)
  · intro i t
    change u.form i t ⊗ₖ v.form i t =
      (u.H ⊗ₖ v.H)ᴴ * atAnglePower (X i ⊗ₖ Y i) (-2*t) * (u.H ⊗ₖ v.H)
    rw [u.form_restore hx,v.form_restore hy,conjTranspose_kronecker,
      power_kron (hx i).1 (hy i).1,← mul_kronecker_mul,← mul_kronecker_mul]

end QuantumDivergenceIdentification
