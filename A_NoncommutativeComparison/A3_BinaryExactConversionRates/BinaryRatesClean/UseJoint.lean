import JointDelivery

noncomputable section
namespace ConsumerJD
open Matrix QuantumCommon QCert BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 2800000

def source (i : Fin 2) : Sq (Fin 2) := letterState i
def col (i : Fin 2) : Matrix (Fin 2) (Fin 1) ℂ :=
  Matrix.of fun k _ => if i = k then 1 else 0

theorem columnState (i : Fin 2) :
    col i * (1 : Sq (Fin 1)) * (col i)ᴴ = source i := by
  ext x y : 1
  fin_cases i <;> fin_cases x <;> fin_cases y <;>
    simp [source,letterState,col,Matrix.mul_apply]

theorem pair (i j : Fin 2) :
    (col i)ᴴ * col j = if i = j then (1 : Sq (Fin 1)) else 0 := by
  ext x y : 1
  fin_cases i <;> fin_cases j <;>
    simp [col,Matrix.mul_apply,Matrix.one_apply,Subsingleton.elim x y]

theorem distinct (i j : Fin 2) (h : i ≠ j) :
    ¬ LinearMap.range (source i).mulVecLin ≤ LinearMap.range (source j).mulVecLin := by
  intro e
  obtain ⟨v,hv⟩ := e (LinearMap.mem_range_self (source i).mulVecLin (fun _ => (1:ℂ)))
  have hh := congrFun hv i
  fin_cases i <;> fin_cases j <;> simp [source,letterState, mulVec,dotProduct] at hh h

variable {G : Type} [Fintype G] [DecidableEq G] {Y : Fin 2 → Sq G}

theorem packet {H : Type} [Fintype H] [DecidableEq H] {Z : Fin 2 → Sq H}
    (hy : ∀ i, IsQuantumState (Y i)) (h : Exact Z source) :
    JdRepairSpectrum Z Y := by
  let A := assemble (δ := fun _ : Fin 2 => Fin 1) col
  have eq (i : Fin 2) : columns A i = col i := rfl
  refine ⟨Fin 2,Fin 2,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,fun _ => Fin 1,fun _ => inferInstance,fun _ => inferInstance,
    A,fun _ _ => 1,source,fun _ _ => 0,fun _ => 0,?_,?_,?_,letter_state,fcLetters Y hy,
    ?_,?_,?_,?_,?_⟩
  · have ht : diagonal (fun _ : Fin 1 => (1:ℂ)) = 1 := diagonal_one
    simpa only [eq,ht,columnState] using h
  · intro i
    rw [eq,pair,ite_eq_left rfl]
  · intro i x
    exact zero_le_one
  · exact fun _ => le_rfl
  · simp
  · intro e
    have ht : (Aᴴ*A) ⟨0,e.1⟩ ⟨1,e.2⟩ = 0 := by
      change ((col 0)ᴴ * col 1) e.1 e.2 = 0
      rw [pair,ite_eq_right (by decide)]
      rfl
    simp [ht]
  · simp
  · intro i e
    have hh : vecProj (0 : Fin 2 → ℂ) = 0 := by ext; simp [vecProj_apply]
    rw [hh,smul_zero]
    exact (letter_state i).1.nonneg


theorem raw (hy : ∀ i, IsQuantumState (Y i)) (k : ℕ) (hk : 0 < k) :
    JdRaw source Y 1 k k 0 1 1 := by
  have hs : IsQuantumState (1 : Sq (Fin 1)) := ⟨PosSemidef.one, by simp⟩
  refine ⟨Fin 2,(Fin k → G),Fin 0,Fin 0,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,
    fun _ => Fin 1,fun _ => inferInstance,fun _ => inferInstance,col,fun _ => 1,
    fun _ => 0,fcBlock Y k,fun _ => 0,fun _ => hs,fcBlock_state hy k,?_,exact_id _,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [columnState]
    exact (jdOne source).1
  · simp [pair]
  · intro i
    exact Subsingleton.elim _ _
  · simp
  · intro y
    simp [pair,jdGramSize]
  · intro i
    simp [JdWeight]
  · intro i
    simpa only [Finset.univ_eq_empty,Finset.sum_empty,one_smul] using
      (fcBlock_state hy k i).1.nonneg
  · intro i
    have he : columns (winPsiStack
        (fun _ : Fin 0 => (0 : Matrix (Fin k → G) (Σ _ : Fin 2, Fin k → Fin 1) ℂ))) i = 0 := rfl
    simp only [he,conjTranspose_zero,Matrix.zero_mul,sub_zero]
    exact PosSemidef.one
  · intro i
    let hem : IsEmpty (Fin k → Fin 0) := by
      have h : 0 < k := by omega
      exact ⟨fun g => Fin.elim0 (g ⟨0,h⟩)⟩
    exact Subsingleton.elim _ _
  · intro i j
    exact Subsingleton.elim _ _


/-- An orthogonal input checks every physical interface. The shared
subspace is empty, and only the packet branch needs to do useful work. -/
theorem delivered (hy : ∀ i, IsQuantumState (Y i)) {r : ℝ} (hr : 0 ≤ r) (hl : r < 1) :
    (∃ x y : ℕ, 0 < x ∧ plainBlocks source Y x y ∧ r < (y:ℝ)/x) ∧
      EventuallyFloor (plainBlocks source Y) r := by
  obtain ⟨a,ha,h⟩ := jdPhysical (Z := source) letter_state
    (distinct 0 1 (by decide)) (distinct 1 0 (by decide))
  obtain ⟨d,_,h'⟩ := h 0 le_rfl zero_lt_one
  refine h' (N := 1) (K := 1) (c := 1) (L := 1) hy le_rfl le_rfl le_rfl hr ?_ ?_
  · simpa using (mul_lt_mul_of_pos_right hl ha)
  intro m
  refine ⟨m,le_rfl,?_,?_⟩
  · simpa only [Nat.mul_one,one_pow,one_mul] using raw hy (4^m) (by positivity)
  intro v Λ n R t ht
  refine ⟨t,1,Nat.one_pos,by simp,packet (fcBlock_state hy _) ?_⟩
  have hv : 0 < n := by unfold n; omega
  have hh : ∀ i, IsQuantumState (R i) :=
    fun i => jdGram_ray_state ((jdGram_rays (ρ := 0) le_rfl zero_lt_one).1 i)
  exact exact_trans jdSwap (exact_trans (exact_drop _ _ (fun i => (fcBlock_state hh 1 i).2))
    (exact_trans (discard_power source (fun i => (letter_state i).2)
      (show 1 ≤ t*n from Nat.mul_pos ht hv)) (jdOne source).1))


/-- Unnormalized background. Rescaling by a positive constant has
no effect on its relative matrix inequality. -/
def background : Sq (Fin 2) := !![4, 2; 2, 2]
def proj : Sq (Fin 2) := !![1, 0; 0, 0]

theorem conjTwo : starRingEnd ℂ 2 = 2 := by
  rw [show (2:ℂ) = 1 + 1 by norm_num,map_add,map_one]

theorem positive : 0 ≤ background := by
  let D : Sq (Fin 2) := !![2, 0; 1, 1]
  have hh : background = D * Dᴴ := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> norm_num [background,D,conjTwo,Matrix.mul_apply,Fin.sum_univ_two]
  rw [hh]
  exact (posSemidef_self_mul_conjTranspose D).nonneg

theorem noncommuting : proj * background ≠ background * proj := by
  intro e
  have h := congrArg (fun M : Sq (Fin 2) => M 0 1) e
  norm_num [proj,background,Matrix.mul_apply,Fin.sum_univ_two] at h

theorem sharp (c : ℝ) : JdWeight background proj c ↔ 2 ≤ c := by
  constructor
  · intro h
    have he := (sub_nonneg.mpr h).posSemidef.dotProduct_mulVec_nonneg ![1,-1]
    have ht := (Complex.nonneg_iff.mp he).1
    norm_num [proj,background,dotProduct,mulVec,vecMul,Matrix.mul_apply,Fin.sum_univ_two,
      Complex.real_smul] at ht
    linarith
  · intro h
    apply jdWeight_mono positive _ h
    let W : Sq (Fin 2) := !![2, 2; 0, 0]
    have he : (2:ℝ) • background - proj * background * projᴴ = Wᴴ * W := by
      ext i j : 1
      fin_cases i <;> fin_cases j <;>
        norm_num [proj,background,W,vecMul,dotProduct,conjTwo,Matrix.mul_apply,Fin.sum_univ_two,Complex.real_smul]
    exact sub_nonneg.mp (he.symm ▸ (posSemidef_conjTranspose_mul_self W).nonneg)

theorem filtered (k : ℕ) (hk : 0 < k) (d : ℕ) :
    ∃ l : ℕ, (2^l)^2 ≤ 4*k ∧ ∃ T, JdFilter (tensorPowerMat proj k)
      (tensorPowerMat background k) T (((2:ℝ)⁻¹)^d) ((9*(sqrt 2+1))^(2*d*2^l)) := by
  obtain ⟨l,hl,he⟩ := jdPeak_depth k hk
  have hs : (sqrt 2)^2 = 2 := sq_sqrt (by norm_num)
  refine ⟨l,he,jdFilter_tensor positive hk hl ?_ ?_ ?_ ((sharp _).mpr hs.ge) d⟩
  · nlinarith [sqrt_nonneg 2]
  · unfold Matrix.IsHermitian
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [proj]
  · ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [proj,Matrix.mul_apply,Fin.sum_univ_two]


def rho : Sq (Fin 2) := (6:ℝ)⁻¹ • background

def frame (i : Fin 2) : Matrix (Fin 3) (Fin 2) ℂ :=
  if i = 0 then !![1,0; 0,1; 0,0] else !![1,0; 0,0; 0,1]

def mixed (i : Fin 2) : Sq (Fin 3) := frame i * rho * (frame i)ᴴ

theorem isometry (i : Fin 2) : (frame i)ᴴ * frame i = 1 := by
  ext a b : 1
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    norm_num [frame,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]

theorem common (i j : Fin 2) : frame i * col 0 = frame j * col 0 := by
  ext a b : 1
  fin_cases i <;> fin_cases j <;> fin_cases a <;>
    norm_num [frame,col,Matrix.mul_apply,Fin.sum_univ_two]

theorem privatePart :
    (jdGramCut (col 0))ᴴ * ((frame 0)ᴴ * frame 1) * jdGramCut (col 0) = 0 := by
  have hp : (frame 0)ᴴ * frame 1 = proj := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> norm_num [frame,proj,Matrix.mul_apply,Fin.sum_univ_succ]
  have hq : jdGramCut (col 0) = !![0,0;0,1] := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      norm_num [jdGramCut,col,Matrix.mul_apply,Matrix.one_apply]
  have hz : proj * !![(0:ℂ),0;0,1] = 0 := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> norm_num [proj,Matrix.mul_apply,Fin.sum_univ_two]
  rw [hp,hq,Matrix.mul_assoc,hz,Matrix.mul_zero]

theorem rhoState : IsQuantumState rho := by
  refine ⟨(smul_nonneg (by norm_num : (0:ℝ) ≤ (6:ℝ)⁻¹) positive).posSemidef,?_⟩
  norm_num [rho,background,trace,Fin.sum_univ_two,Complex.real_smul]

theorem mixedState (i : Fin 2) : IsQuantumState (mixed i) :=
  fcEmbed_state (V := frame i) (isometry i) rhoState

theorem singleWeight : JdWeight rho (col 0 * (col 0)ᴴ) ((sqrt 2)^2) := by
  have hp : col 0 * (col 0)ᴴ = proj := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> norm_num [proj,col,Matrix.mul_apply]
  unfold JdWeight rho
  rw [hp,Matrix.mul_smul,Matrix.smul_mul,smul_comm ((sqrt 2)^2)]
  exact smul_le_smul_of_nonneg_left ((sharp _).mpr (sq_sqrt (by norm_num : (0:ℝ) ≤ 2)).ge)
    (by norm_num)

theorem separated (i j : Fin 2) (h : i ≠ j) :
    ¬ LinearMap.range (mixed i).mulVecLin ≤ LinearMap.range (mixed j).mulVecLin := by
  intro e
  obtain ⟨v,hv⟩ := e (LinearMap.mem_range_self (mixed i).mulVecLin (fun _ => (1:ℂ)))
  have hh := congrFun hv i.succ
  have es (i : Fin 2) : mixed i = (6:ℝ)⁻¹ • (frame i * background * (frame i)ᴴ) := by
    rw [mixed,rho,Matrix.mul_smul,Matrix.smul_mul]
  change ((mixed j) *ᵥ v) i.succ = ((mixed i) *ᵥ (fun _ => (1:ℂ))) i.succ at hh
  rw [es,es,smul_mulVec,smul_mulVec, ← mulVec_mulVec,← mulVec_mulVec] at hh
  fin_cases i <;> fin_cases j <;> simp at h <;>
    norm_num [frame,background,mulVec,dotProduct,Matrix.mul_apply,vecMul,
      Fin.sum_univ_succ,Complex.real_smul] at hh

theorem mixedRaw (k : ℕ) : JdRaw mixed mixed 1 k k 0 (sqrt 2) 1 := by
  let L := fun _ : Fin 1 => jdGramWordCols (δ := fun _ => Fin 2) frame k
  let D := fun i => jdGramTensor (frame i) k
  let J := jdGramTensor (col 0) k
  let V := columns (winPsiStack L)
  have hcol (i : Fin 2) : V i = winPsiStack (fun _ : Fin 1 => D i) := rfl
  have hv (i : Fin 2) : (V i)ᴴ * V i = 1 := by
    rw [hcol,winPsiStack_gram]
    simp [D,jdGram_tensor_iso (isometry i)]
  have hj : Jᴴ * J = 1 := jdGram_tensor_iso (by simp [pair]) k
  refine ⟨Fin 3,(Fin k → Fin 3),Fin 1,Fin 1,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    fun _ => Fin 2,fun _ => inferInstance,fun _ => inferInstance,
    frame,fun _ => rho,fun _ => col 0,fcBlock mixed k,L,fun _ => rhoState,
    fcBlock_state mixedState k,(jdOne mixed).1,exact_id _,isometry,?_,common,
    ?_,fun _ => singleWeight,?_,?_,?_,?_⟩
  · simp [pair]
  · intro y
    rw [privatePart]
    simp [jdGramSize]
  · intro i
    simp only [Fin.sum_univ_one,one_smul]
    change D i * jdGramTensor rho k * (D i)ᴴ ≤ jdGramTensor (mixed i) k
    unfold D
    rw [jdGram_tensor_star,jdGram_tensor_mul,jdGram_tensor_mul]
    exact le_rfl
  · intro i
    change (1 - (V i)ᴴ * V i).PosSemidef
    rw [hv,sub_self]
    exact PosSemidef.zero
  · intro i
    change (V i * J)ᴴ * (V i * J) = 1
    rw [conjTranspose_mul, ← Matrix.mul_assoc,Matrix.mul_assoc Jᴴ, hv,
      Matrix.mul_one,hj]
  · intro i j
    change V i * J = V j * J
    ext x y : 1
    exact congrArg (fun M => M x.1 y) (jdGram_tensor_agree (common i j) k)

/-- The unfiltered success map is identity in the input coordinates.
The private part is not orthogonal to the shared part in the state metric. -/
theorem mixedDelivered {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) :
    EventuallyFloor (plainBlocks mixed mixed) r := by
  obtain ⟨a,ha,he⟩ := fcSample_detect mixedState (separated 0 1 (by decide))
    (separated 1 0 (by decide))
  obtain ⟨d,hd⟩ := jdFilter_angle (ρ := 0) le_rfl zero_lt_one
  have hk : 1 ≤ sqrt 2 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sqrt_nonneg 2]
  obtain ⟨hz,_⟩ := jdGram_rays (ρ := 0) le_rfl zero_lt_one
  refine jdFourth_rate (N := 1) (d := d) (K := 9*(sqrt 2+1)) (c := 1) (L := 1)
    mixedState mixedState hz ha he le_rfl le_rfl (by linarith) hr ?_ ?_
  · simpa using mul_lt_mul_of_pos_right hu ha
  intro m
  refine ⟨m,le_rfl,?_,?_⟩
  · simpa only [Nat.mul_one,one_pow,one_mul,mul_one] using
      jdRaw_compressed (l := m) le_rfl zero_lt_one hk (by positivity) le_rfl hd (mixedRaw (4^m))
  · intro n hn c _
    refine ⟨1,Nat.one_pos,?_⟩
    apply exact_trans jdSwap
    exact exact_trans (exact_drop _ _ (fun i => (fcBlock_state
      (fun i => jdGram_ray_state (hz i)) 1 i).2))
      (discard_power mixed (fun i => (mixedState i).2) (Nat.mul_le_mul_left _ hn.le))


def tilt : Sq (Fin 2) := !![(2:ℂ)⁻¹,2⁻¹;2⁻¹,2⁻¹]

theorem singular :
    tilt.IsHermitian ∧ tilt*tilt = tilt ∧ 0 ≤ proj ∧
    ¬ LinearMap.range (tilt*proj*tiltᴴ).mulVecLin ≤ LinearMap.range proj.mulVecLin := by
  have hp : 0 ≤ proj := by
    have he : proj = letterState (0:Fin 2) := by
      ext i j : 1
      fin_cases i <;> fin_cases j <;> simp [proj,letterState]
    rw [he]
    exact (letter_state _).1.nonneg
  refine ⟨?_,?_,hp,?_⟩
  · unfold Matrix.IsHermitian
    ext i j : 1
    fin_cases i <;> fin_cases j <;> norm_num [tilt,conjTwo]
  · ext i j : 1
    fin_cases i <;> fin_cases j <;>
      norm_num [tilt,Matrix.mul_apply,Fin.sum_univ_two]
  · rw [← jdInitial_cost_iff hp]
    rintro ⟨K,_,h⟩
    have ht := (sub_nonneg.mpr h).posSemidef.dotProduct_mulVec_nonneg ![0,1]
    have hu := (Complex.nonneg_iff.mp ht).1
    norm_num [proj,tilt,dotProduct,mulVec,vecMul,Matrix.mul_apply,Fin.sum_univ_two,
      Complex.real_smul,conjTwo] at hu

end ConsumerJD

#print axioms ConsumerJD.source
#print axioms ConsumerJD.col
#print axioms ConsumerJD.columnState
#print axioms ConsumerJD.pair
#print axioms ConsumerJD.distinct
#print axioms ConsumerJD.packet
#print axioms ConsumerJD.raw
#print axioms ConsumerJD.delivered
#print axioms ConsumerJD.background
#print axioms ConsumerJD.proj
#print axioms ConsumerJD.conjTwo
#print axioms ConsumerJD.positive
#print axioms ConsumerJD.noncommuting
#print axioms ConsumerJD.sharp
#print axioms ConsumerJD.filtered
#print axioms ConsumerJD.rho
#print axioms ConsumerJD.frame
#print axioms ConsumerJD.mixed
#print axioms ConsumerJD.isometry
#print axioms ConsumerJD.common
#print axioms ConsumerJD.privatePart
#print axioms ConsumerJD.rhoState
#print axioms ConsumerJD.mixedState
#print axioms ConsumerJD.singleWeight
#print axioms ConsumerJD.separated
#print axioms ConsumerJD.mixedRaw
#print axioms ConsumerJD.mixedDelivered
#print axioms ConsumerJD.tilt
#print axioms ConsumerJD.singular
