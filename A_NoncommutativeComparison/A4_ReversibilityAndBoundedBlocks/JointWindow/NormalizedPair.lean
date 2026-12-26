import ReflectedPair
noncomputable section
namespace LieMemory
open Matrix MeasureTheory AddCircle Filter
open scoped ComplexConjugate MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {d : ℕ} {a b : ℝ} {W G H J K : BoundaryCircle → Space d}

theorem unique_centered (u : CircleFactor W G H a b) (v : CircleFactor W J K a b)
    (eg : diskMatrix G 0 = 1) (ej : diskMatrix J 0 = 1) :
    (∀ᵐ t ∂circleLaw, J t = G t) ∧ ∀ z, diskMatrix J z = diskMatrix G z := by
  have hh : ∀ᵐ t ∂circleLaw, (G t)ᴴ * G t = (J t)ᴴ * J t := by
    filter_upwards [u.weight,v.weight] with t h k
    exact h.trans k.symm
  obtain ⟨U,_,eq⟩ := boundary_uniqueness u.regular.1 u.regular.2 v.regular.1
    v.regular.2 hh u.unit v.unit
  have e := disk_zero_left u.forward U eq
  rw [ej,eg,Matrix.mul_one] at e
  have he : ∀ᵐ t ∂circleLaw, J t = G t := by
    filter_upwards [eq] with t h
    rw [h,← e,Matrix.one_mul]
  exact ⟨he,disk_congr he⟩

theorem normalize_right (h : CircleWeight W a b) (hw : mirrorWeight W) :
    ∃ G H, CircleFactor W G H a b ∧ DiskPair G H a b ∧
      diskMatrix G 0 = 1 ∧ diskMatrix H 0 = 1 ∧
      (∀ᵐ t ∂circleLaw, reflectedField H t = G t) ∧
      ∀ z, (diskMatrix H (-conj z))ᴴ = diskMatrix G z := by
  obtain ⟨G,H,u,p⟩ := right_disk_factor h
  obtain ⟨U,hu,hc,he⟩ := reflected_unitary u hw
  let L := diskMatrix G 0
  let R := diskMatrix H 0
  obtain ⟨hl,hr⟩ := p.unit 0 (by simp)
  have inv : R = Lᴴ := (center_unitary L R U hl hr hu hc).2.2
  let J := fun t => R * G t
  let K := fun t => H t * L
  have fj : CircleAnalytic J := fourier_matrix_left R G u.forward.1 u.forward.2
  have fk : CircleAnalytic K := fourier_matrix_right L H u.backward.1 u.backward.2
  have ei : ∀ᵐ t ∂circleLaw, J t * K t = 1 ∧ K t * J t = 1 := by
    filter_upwards [u.unit] with t ht
    unfold J K
    change L * R = 1 at hl
    change R * L = 1 at hr
    constructor
    · rw [Matrix.mul_assoc,← Matrix.mul_assoc (G t),ht.1,Matrix.one_mul,hr]
    rw [Matrix.mul_assoc,← Matrix.mul_assoc L,hl,Matrix.one_mul,ht.2]
  have ew : ∀ᵐ t ∂circleLaw, (J t)ᴴ * J t = W t := by
    filter_upwards [u.weight] with t ht
    have hrr : Rᴴ * R = 1 := by rw [inv,conjTranspose_conjTranspose,← inv]; exact hl
    unfold J
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Rᴴ,hrr,Matrix.one_mul,ht]
  have hb : ∀ᵐ t ∂circleLaw, ∀ i j, ‖J t i j‖ ≤ Real.sqrt |b| ∧
      ‖K t i j‖ ≤ Real.sqrt a⁻¹ := by
    filter_upwards [ei,ew,h.lower,h.upper] with t hi eg lo up
    exact boundary_norms h.positive lo up hi.1 eg
  have q : CircleFactor W J K a b := ⟨fj,fk,fun i j => hb.mono fun _ ht => (ht i j).1,
    fun i j => hb.mono fun _ ht => (ht i j).2,ei,ew⟩
  have r := disk_pair fj fk q.bounded q.inverseBound ei
  have e0 : diskMatrix J 0 = 1 :=
    (disk_zero_left u.forward R (J := J) (Eventually.of_forall fun _ => rfl)).trans hr
  have e1 := (r.unit 0 (by simp)).1
  rw [e0,Matrix.one_mul] at e1
  have hm : ∀ᵐ t ∂circleLaw, reflectedField K t = J t := by
    filter_upwards [he] with t ht
    exact normalize_mirror L R U (G t) (H (mirrorPoint t)) hl hr hu hc ht
  refine ⟨J,K,q,r,e0,e1,hm,fun z => ?_⟩
  rw [← reflected_series]
  exact disk_congr hm z

theorem mirrorWeight.transpose (hw : mirrorWeight W) : mirrorWeight (fun t => (W t)ᵀ) := by
  filter_upwards [mirror_preserving.quasiMeasurePreserving.ae hw] with t ht
  rw [← transpose_mul]
  simpa only [mirror_involution,transpose_one] using congrArg Matrix.transpose ht

theorem normalize_left (h : CircleWeight W a b) (hw : mirrorWeight W) :
    ∃ G H, CircleFactor (fun t => (W t)ᵀ) (fun t => (G t)ᵀ) (fun t => (H t)ᵀ) a b ∧
      DiskPair G H a b ∧ diskMatrix G 0 = 1 ∧ diskMatrix H 0 = 1 ∧
      (∀ᵐ t ∂circleLaw, G t * H t = 1 ∧ H t * G t = 1 ∧ G t * (G t)ᴴ = W t) ∧
      ∀ z, (diskMatrix H (-conj z))ᴴ = diskMatrix G z := by
  obtain ⟨G,H,u,_,eg,eh,_,he⟩ := normalize_right h.transpose hw.transpose
  let J := fun t => (G t)ᵀ
  let K := fun t => (H t)ᵀ
  have fj : CircleAnalytic J := ⟨fun i j => u.forward.1 j i, fun i j => u.forward.2 j i⟩
  have fk : CircleAnalytic K := ⟨fun i j => u.backward.1 j i, fun i j => u.backward.2 j i⟩
  have w : ∀ᵐ t ∂circleLaw, J t * K t = 1 ∧ K t * J t = 1 ∧ J t * (J t)ᴴ = W t := by
    filter_upwards [u.unit,u.weight] with t hi hg
    unfold J K
    have eq : ((G t)ᵀ)ᴴ = ((G t)ᴴ)ᵀ := rfl
    rw [eq,← transpose_mul,← transpose_mul,← transpose_mul,hi.1,hi.2,hg,
      transpose_one,transpose_transpose]
    exact ⟨rfl,rfl,rfl⟩
  have p : DiskPair J K a b := disk_pair fj fk (fun i j => u.bounded j i)
    (fun i j => u.inverseBound j i) (w.mono fun _ ht => ⟨ht.1,ht.2.1⟩)
  have ej (z) : diskMatrix J z = (diskMatrix G z)ᵀ := rfl
  have ek (z) : diskMatrix K z = (diskMatrix H z)ᵀ := rfl
  refine ⟨J,K,u,p,by rw [ej,eg,transpose_one],by rw [ek,eh,transpose_one],w,fun z => ?_⟩
  rw [ej,ek,← he]
  rfl

end LieMemory
