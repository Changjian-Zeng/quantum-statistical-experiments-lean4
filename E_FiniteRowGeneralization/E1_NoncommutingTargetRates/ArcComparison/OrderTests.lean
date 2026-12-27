import ScaleLaw
import FlagChannel

noncomputable section
namespace OrderFamily
open Matrix QuantumCommon QCert BlockDiagMemory Real Filter Topology
open JointGrid JointLift CongruentForms RegularBridge
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1600000

variable {L D : Type} [Fintype D] [DecidableEq D]
variable {f : Packet L → ℝ}

def Forward (f : Packet L → ℝ) : Prop :=
  ∀ X Y : Packet L, Exact X.val Y.val → f X ≤ f Y

def Backward (f : Packet L → ℝ) : Prop :=
  ∀ X Y : Packet L, Exact X.val Y.val → f Y ≤ f X

theorem unitary_step (X Y : Packet L) (U : Matrix Y.D X.D ℂ)
    (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1) (e : ∀ i, U * X.val i = Y.val i * U) :
    Exact X.val Y.val := by
  let K := fun _ : Unit => U
  have hk : ∑ i, (K i)ᴴ * K i = 1 := by simpa [K] using hu
  refine ⟨kraus_channel K hk,fun i => ?_⟩
  simp only [kraus_channel_apply,K,Fintype.sum_unique,e i,Matrix.mul_assoc,hv,Matrix.mul_one]

theorem unitary_value (dir : Forward f ∨ Backward f) (X Y : Packet L)
    (U : Matrix Y.D X.D ℂ) (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1)
    (e : ∀ i, U * X.val i = Y.val i * U) : f X = f Y := by
  have p := unitary_step X Y U hu hv e
  have q : Exact Y.val X.val := by
    refine unitary_step Y X Uᴴ (by rw [conjTranspose_conjTranspose,hv])
      (by rw [conjTranspose_conjTranspose,hu]) (fun i => ?_)
    have a := congrArg Matrix.conjTranspose (e i)
    rw [conjTranspose_mul,conjTranspose_mul,(X.hp i).isHermitian.eq,(Y.hp i).isHermitian.eq] at a
    exact a.symm
  rcases dir with d|d
  · exact le_antisymm (d X Y p) (d Y X q)
  exact le_antisymm (d Y X q) (d X Y p)

theorem fold_step {X Y Z : L → Sq D}
    (hx : ∀ i, (X i).PosDef) (hy : ∀ i, (Y i).PosDef) (hz : ∀ i, (Z i).PosDef)
    (he : ∀ i, X i + Y i = Z i) :
    Exact ((packetOf X hx).sum (packetOf Y hy)).val (packetOf Z hz).val := by
  refine ⟨foldChannel D,fun i => ?_⟩
  change (foldChannel D).apply (fromBlocks (X i) 0 0 (Y i)) = Z i
  rw [fold_apply]
  exact he i

variable [Fintype L] {c : L → ℝ}

structure Reading (c : L → ℝ) (f : Packet L → ℝ) : Prop where
  nn : ∀ X, 0 ≤ f X
  pos : ∀ X, Nonempty X.D → 0 < f X
  mul : ∀ X Y, f (X.prod Y) = f X * f Y
  scalar : ∀ x, f (scalarInput x) = exp (∑ i, x i * c i)

structure Lower (c : L → ℝ) (f : Packet L → ℝ) : Prop extends Reading c f where
  add : ∀ X Y, f (X.sum Y) = f X + f Y
  mono : Forward f

structure Upper (c : L → ℝ) (f : Packet L → ℝ) : Prop extends Reading c f where
  add : ∀ X Y, f (X.sum Y) = f X + f Y
  mono : Backward f

structure Peak (c : L → ℝ) (f : Packet L → ℝ) : Prop extends Reading c f where
  join : ∀ X Y, f (X.sum Y) = max (f X) (f Y)
  mono : Backward f

theorem Reading.scale (r : Reading c f) (dir : Forward f ∨ Backward f)
    {X : L → Sq D} (hx : ∀ i, (X i).PosDef)
    (a : L → ℝ) (ha : ∀ i, 0 < a i) :
    f (packetOf (fun i => a i • X i) (fun i => (hx i).smul (ha i))) =
      exp (∑ i, log (a i) * c i) * f (packetOf X hx) := by
  rw [← r.scalar (fun i => log (a i)),← r.mul]
  let e := Equiv.punitProd D
  refine unitary_value dir _ _ (permute e) (permute_iso e) (permute_coiso e) (fun i => ?_)
  change permute e * (a i • X i) = ((exp (log (a i)) • (1:Sq Unit)) ⊗ₖ X i) * permute e
  have aeq : (a i • (1:Sq Unit)) ⊗ₖ X i = permute e * (a i • X i) * (permute e)ᴴ := by
    rw [permute_sandwich,smul_kronecker]
    ext ⟨u,j⟩ ⟨v,k⟩ : 1
    rw [submatrix_apply,Matrix.smul_apply,Matrix.smul_apply,kronecker_apply,
      Subsingleton.elim u v,Matrix.one_apply_eq,one_mul]
    rfl
  rw [exp_log (ha i),aeq,Matrix.mul_assoc _ (permute e)ᴴ,permute_iso,Matrix.mul_one]

theorem Reading.uniform (r : Reading c f) (dir : Forward f ∨ Backward f)
    {X : L → Sq D} (hx : ∀ i, (X i).PosDef) {t : ℝ} (ht : 0 < t) :
    f (packetOf (fun i => t • X i) (fun i => (hx i).smul ht)) =
      t ^ (∑ i, c i) * f (packetOf X hx) := by
  rw [r.scale dir hx (fun _ => t) (fun _ => ht),← Finset.mul_sum,← rpow_def_of_pos ht]

omit [Fintype D] [DecidableEq D] in
theorem thick_difference {A B : Sq D} (hb : B.PosDef) (h : A ≤ B)
    {t : ℝ} (ht : 0 < t) : ((1+t) • B - A).PosDef := by
  have k := (hb.smul ht).add_posSemidef (Matrix.le_iff.mp h)
  rw [add_smul,one_smul]
  convert k using 1
  abel

theorem Lower.ordinary (r : Lower c f) (hc : ∀ i, 0 ≤ c i) (hs : ∑ i, c i = 1) :
    Ordinary c f := by
  refine ⟨hc,by rw [hs]; exact one_pos,r.pos,r.add,r.mul,r.scalar,
    unitary_value (.inl r.mono),?_⟩
  intro E fe de X Y hx hy h
  have lim : Tendsto (fun t : ℝ => (1+t) * f (packetOf Y hy)) (𝓝[>] 0)
      (𝓝 (f (packetOf Y hy))) := by
    have a : Tendsto (fun t : ℝ => (1+t) * f (packetOf Y hy)) (𝓝 0)
        (𝓝 ((1+0) * f (packetOf Y hy))) :=
      ((tendsto_const_nhds (x := (1:ℝ))).add tendsto_id).mul_const _
    simpa using a.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < 1+t := add_pos one_pos ht
  let Z := fun i => (1+t) • Y i - X i
  have hz : ∀ i, (Z i).PosDef := fun i => thick_difference (hy i) (h i) ht
  have he := fold_step hx hz (fun i => (hy i).smul hp) (fun i => by dsimp [Z]; abel)
  have a := r.mono _ _ he
  rw [r.add,r.uniform (.inl r.mono) hy hp,hs,rpow_one] at a
  exact le_trans (le_add_of_nonneg_right (r.nn _)) a

end OrderFamily
