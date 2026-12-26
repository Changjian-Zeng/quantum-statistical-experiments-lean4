import BaseTensor

noncomputable section
namespace AnchorLift
open Matrix QuantumCommon QCert BlockDiagMemory WordFixed JointGrid RegularBridge
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1500000

variable {I : Type} [Fintype I] [DecidableEq I] {Z : Fin 2 → Sq I}

theorem faithful_restore (hz : ∀ i, IsQuantumState (Z i))
    (e : LinearMap.range (Z 0).mulVecLin = LinearMap.range (Z 1).mulVecLin)
    (u : Charts Z) (i : Fin 2) : u.H * u.form i (-1) * u.Hᴴ = Z i := by
  have hit (j : Fin 2) : binFlagProj (Z j) * Z i = Z i := by
    have d : LinearMap.range (Z i).mulVecLin = LinearMap.range (Z j).mulVecLin := by
      fin_cases i <;> fin_cases j <;> first | rfl | exact e | exact e.symm
    apply Matrix.ext_of_mulVec_single
    intro k
    rw [← Matrix.mulVec_mulVec]
    apply arcOrbitProj_fix
    rw [← d]
    exact ⟨Pi.single k 1,rfl⟩
  have a := meet_columns u.common (hit 0) (hit 1)
  have b : Z i * (u.H * u.Hᴴ) = Z i := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, (hz i).1.isHermitian.eq]
      using congrArg Matrix.conjTranspose a
  obtain ⟨U,fu,x,P,p⟩ := atAngle_spectrum (hz i).1
  have d : atAnglePower (Z i) (-2 * -1) = Z i := by
    rw [p.power (hz i).1]
    simpa only [atAngleEval, show (-2 : ℝ) * -1 / 2 = 1 by norm_num, Real.rpow_one] using p.expand
  rw [u.form_restore hz,d, ← Matrix.mul_assoc,← Matrix.mul_assoc,a,Matrix.mul_assoc,b]

theorem faithful_pair (hz : ∀ i, IsQuantumState (Z i))
    (e : LinearMap.range (Z 0).mulVecLin = LinearMap.range (Z 1).mulVecLin) :
    ∃ X : JointGrid.Packet (Fin 2), (∀ i, IsQuantumState (X.val i)) ∧
      Exact Z X.val ∧ Exact X.val Z := by
  obtain ⟨u⟩ := charts_exist Z
  let X : JointGrid.Packet (Fin 2) :=
    { D := u.F
      val := fun i => u.form i (-1)
      hp := fun i => chart_definite u hz i (-1) }
  have restore (i : Fin 2) : u.H * X.val i * u.Hᴴ = Z i := faithful_restore hz e u i
  have states (i : Fin 2) : IsQuantumState (X.val i) := by
    apply unembed u.hi
    rw [restore]
    exact hz i
  refine ⟨X,states,?_,?_⟩
  · have c : (1 - u.Hᴴ * (u.Hᴴ)ᴴ).PosSemidef := by
      rw [conjTranspose_conjTranspose, u.hi, sub_self]
      exact PosSemidef.zero
    obtain ⟨Φ,hΦ⟩ := binChannel_fill c (states 0)
    refine ⟨Φ,fun i => ?_⟩
    obtain ⟨w,t⟩ := binChannel_intersection u.hi (by rw [u.hi]; simp) (X.val i)
    rw [← restore i,hΦ,w,t,sub_self,zero_smul,add_zero,conjTranspose_one,Matrix.one_mul,
      Matrix.mul_one]
  · have g : ∑ _ : Unit, u.Hᴴ * u.H = 1 := by rw [Fintype.sum_unique,u.hi]
    refine ⟨kraus_channel (fun _ : Unit => u.H) g,fun i => ?_⟩
    rw [kraus_channel_apply,Fintype.sum_unique,restore]

end AnchorLift
#print axioms AnchorLift.faithful_restore
#print axioms AnchorLift.faithful_pair
