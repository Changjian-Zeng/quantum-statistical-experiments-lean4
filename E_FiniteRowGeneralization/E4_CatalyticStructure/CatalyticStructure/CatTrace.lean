import NoncommutingTargetRates

namespace CatalyticStructure

open Matrix Finset BlockDiagMemory QuantumCommon QCert CentralTargetRates NoncommutingTargetRates
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator

scoped notation "TraceN" => (fun {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
  (X : Matrix A B ℂ) => Complex.re (Matrix.trace (CFC.sqrt (Xᴴ * X))))

scoped notation "ColWord" => (fun {n : ℕ} {T I : Type} (L : T → Sq I) (w : Fin n → T) =>
  SlotTensor (fun j => L (w j)))

def TraceComplete {T I O : Type} [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O] (L : T → Sq I) (R : T → Sq O) : Prop :=
  ∀ (n : ℕ) (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (C : (Fin n → T) → Matrix A B ℂ),
    TraceN (∑ w, C w ⊗ₖ ColWord R w) ≤ TraceN (∑ w, C w ⊗ₖ ColWord L w)

variable {A B C D : Type} [Fintype A] [Fintype B] [DecidableEq B]
    [Fintype C] [Fintype D] [DecidableEq D]

theorem trace_n_nonneg (X : Matrix A B ℂ) : 0 ≤ TraceN X :=
  (Complex.nonneg_iff.mp (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Xᴴ * X))).trace_nonneg).1

theorem trace_n_pos {X : Matrix A B ℂ} (h : X ≠ 0) : 0 < TraceN X := by
  apply (trace_n_nonneg X).lt_of_ne
  intro he
  have hp := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Xᴴ * X))
  have ht := hp.trace_eq_zero_iff.mp
    (Complex.ext he.symm (Complex.nonneg_iff.mp hp.trace_nonneg).2.symm)
  have hs := CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self X).nonneg
  rw [ht,Matrix.zero_mul] at hs
  exact h (conjTranspose_mul_self_eq_zero.mp hs.symm)

theorem trace_n_zero : TraceN (0 : Matrix A B ℂ) = 0 := by
  simp

theorem trace_n_tensor (X : Matrix A B ℂ) (Y : Matrix C D ℂ) :
    TraceN (X ⊗ₖ Y) = TraceN X * TraceN Y := by
  have hx := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Xᴴ * X))
  have hy := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Yᴴ * Y))
  have hs := CFC.sqrt_mul_self _ (hx.kronecker hy).nonneg
  rw [← mul_kronecker_mul,CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self X).nonneg,
    CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self Y).nonneg] at hs
  dsimp only
  rw [conjTranspose_kronecker,← mul_kronecker_mul,hs,trace_kronecker,Complex.mul_re,
    ← (Complex.nonneg_iff.mp hx.trace_nonneg).2,zero_mul,sub_zero]

variable [DecidableEq A]

theorem trace_n_pad (X : Matrix A B ℂ) {P : Matrix C A ℂ} {Q : Matrix D B ℂ}
    (hp : Pᴴ * P = 1) (hq : Qᴴ * Q = 1) :
    TraceN (P * X * Qᴴ) = TraceN X := by
  have hx := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Xᴴ * X))
  have hs := CFC.sqrt_mul_self _ (hx.mul_mul_conjTranspose_same Q).nonneg
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ Qᴴ Q,hq,Matrix.mul_one,
    Matrix.mul_assoc Q,CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self X).nonneg] at hs
  dsimp only
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc Q Xᴴ Pᴴ,Matrix.mul_assoc _ Pᴴ P,hp,Matrix.mul_one,
    Matrix.mul_assoc Q,hs,trace_mul_cycle,hq,Matrix.one_mul]

end CatalyticStructure

namespace CatalyticStructure

open Matrix Finset BlockDiagMemory QuantumCommon QCert CentralTargetRates NoncommutingTargetRates
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]

omit [DecidableEq A] [Fintype D] in
theorem trace_contr_mul {V : Matrix A B ℂ} {W : Matrix B D ℂ}
    (hv : LoewnerLE (Vᴴ * V) 1) (hw : LoewnerLE (Wᴴ * W) 1) :
    LoewnerLE ((V * W)ᴴ * (V * W)) 1 := by
  have h := loewnerLE_conjTranspose_mul_mul hv Wᴴ
  rw [conjTranspose_conjTranspose,Matrix.mul_one] at h
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Wᴴ]
  exact loewnerLE_trans h hw

theorem trace_n_dual (X : Sq A) :
    ∃ U : Sq A, Uᴴ * U = 1 ∧ TraceN X = (U * X).trace.re := by
  obtain ⟨U,hu,hx⟩ := exists_unitary_polar_decomp X
  have ha : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hu
  refine ⟨Uᴴ,?_,?_⟩
  · rw [conjTranspose_conjTranspose]
    exact mem_unitaryGroup_iff.mp hu
  · exact congrArg (fun Y : Sq A => Y.trace.re) (show CFC.sqrt (Xᴴ * X) = Uᴴ * X from by
      calc
        _ = Uᴴ * (U * CFC.sqrt (Xᴴ * X)) := by rw [← Matrix.mul_assoc,ha,Matrix.one_mul]
        _ = Uᴴ * X := by rw [← hx])

theorem trace_n_bound (X : Sq A) {W : Sq A} (hw : LoewnerLE (Wᴴ * W) 1) :
    (W * X).trace.re ≤ TraceN X := by
  obtain ⟨U,hu,hx⟩ := exists_unitary_polar_decomp X
  have ha : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hu
  have hh := trace_contr_mul (W := U) hw (by rw [ha]; exact loewnerLE_refl _)
  have ht := norm_trace_contraction_mul_psd_le hh
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Xᴴ * X)))
  rw [Matrix.mul_assoc,← hx] at ht
  exact (Complex.re_le_norm _).trans ht

theorem trace_n_right (X : Sq A) {P : Sq A} (h : Pᴴ = P) (h' : P * P = P) :
    TraceN (X * P) ≤ TraceN X := by
  obtain ⟨U,hu,hx⟩ := trace_n_dual (X * P)
  have hp : LoewnerLE (Pᴴ * P) 1 := by
    rw [LoewnerLE,h,h']
    have ht := posSemidef_conjTranspose_mul_self (1 - P)
    rwa [conjTranspose_sub,conjTranspose_one,h,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_sub,Matrix.mul_one,h',sub_self,sub_zero] at ht
  rw [hx,← Matrix.mul_assoc,trace_mul_cycle]
  exact trace_n_bound X (trace_contr_mul hp (by rw [hu]; exact loewnerLE_refl _))

theorem trace_n_channel (F : CPTPMap A B) (X : Sq A) :
    TraceN (F.apply X) ≤ TraceN X := by
  obtain ⟨W,hw,hx⟩ := trace_n_dual (F.apply X)
  let V := KCol F.toCPMap
  let H := (1 : Sq (Fin F.krausLen)) ⊗ₖ W
  have hv : Vᴴ * V = 1 := (column_gram _).trans F.trace_preserving
  have hh : Hᴴ * H = 1 := by
    dsimp only [H]
    rw [conjTranspose_kronecker,← mul_kronecker_mul,conjTranspose_one,Matrix.one_mul,
      hw,one_kronecker_one]
  have hv' : LoewnerLE (Vᴴᴴ * Vᴴ) 1 := by
    apply contraction_conjTranspose_mul_self
    rw [conjTranspose_conjTranspose,hv]
    exact loewnerLE_refl _
  have hb := trace_contr_mul (V := Vᴴ * H) (W := V)
    (trace_contr_mul hv' (by rw [hh]; exact loewnerLE_refl _))
    (by rw [hv]; exact loewnerLE_refl _)
  have he : Vᴴ * H * V = ∑ r, (F.kraus r)ᴴ * W * F.kraus r := by
    ext i j
    simp [V,H,Matrix.mul_apply,Fintype.sum_prod_type,kroneckerMap_apply,Matrix.one_apply,
      ite_mul,mul_ite]
  rw [he] at hb
  have ht := trace_n_bound X hb
  rw [hx]
  suffices h : (W * F.apply X).trace =
      ((∑ r, (F.kraus r)ᴴ * W * F.kraus r) * X).trace by rw [h]; exact ht
  simp only [CPTPMap.apply,CPMap.apply,Matrix.mul_sum,Matrix.sum_mul,Matrix.trace_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Matrix.mul_assoc,trace_mul_cycle]
  simp only [Matrix.mul_assoc]

end CatalyticStructure

namespace CatalyticStructure

open Matrix Finset BlockDiagMemory QuantumCommon QCert CentralTargetRates NoncommutingTargetRates
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {T I O K : Type} [Fintype I] [Fintype O] [Fintype K]
  [DecidableEq I] [DecidableEq O] [DecidableEq K]

def TraceLaw (M J : Sq K) (P : Sq O) (F : CPTPMap (I × K) (O × K)) (L : Sq I) (R : Sq O) :
    Prop :=
  ∀ (Z : Sq K) (z : ℂ), Z * J = z • (M * J) →
    F.apply (L ⊗ₖ Z) * (P ⊗ₖ J) = z • (R ⊗ₖ (M * J))

def TraceRun (M J : Sq K) (P : Sq O) (L : T → Sq I) (R : T → Sq O) : Prop :=
  ∃ F : CPTPMap (I × K) (O × K), ∀ i, TraceLaw M J P F (L i) (R i)

variable {M J : Sq K} {P : Sq O} {E : Sq I} {L : T → Sq I} {R : T → Sq O}

theorem trace_run (F : CPTPMap (I × K) (O × K))
    (hl : ∀ i, L i * E = L i)
    (hs : ∀ k, (E ⊗ₖ J) * (F.kraus k)ᴴ * (P ⊗ₖ J) =
      (E ⊗ₖ (1 : Sq K)) * (F.kraus k)ᴴ * (P ⊗ₖ J))
    (hc : ∀ i, F.apply (L i ⊗ₖ M) * (P ⊗ₖ J) = R i ⊗ₖ (M * J)) :
    TraceRun M J P L R := by
  refine ⟨F,fun i Z z hz => ?_⟩
  have h (Y : Sq K) (k : Fin F.krausLen) :
      (L i ⊗ₖ Y) * (F.kraus k)ᴴ * (P ⊗ₖ J) =
      (L i ⊗ₖ (Y * J)) * (F.kraus k)ᴴ * (P ⊗ₖ J) := by
    have e := congrArg (fun A => (L i ⊗ₖ Y) * A) (hs k).symm
    simpa only [← Matrix.mul_assoc,← mul_kronecker_mul,hl,Matrix.mul_one] using e
  rw [← hc i]
  simp only [CPTPMap.apply,CPMap.apply,Matrix.sum_mul,Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_assoc (F.kraus k),Matrix.mul_assoc (F.kraus k),
    Matrix.mul_assoc (F.kraus k) (L i ⊗ₖ M),Matrix.mul_assoc (F.kraus k),
    h Z,h M,hz,kronecker_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul]

theorem trace_bypass (M J : Sq K) (L : T → Sq I) : TraceRun M J 1 L L := by
  refine ⟨CPTPMap.id _,fun i Z z hz => ?_⟩
  rw [CPTPMap.id_apply,← mul_kronecker_mul,Matrix.mul_one,hz,kronecker_smul]

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem TraceRun.reindex (h : TraceRun M J P L R) (e : A ≃ I) (f : B ≃ O) :
    TraceRun M J (P.submatrix f f) (fun i => (L i).submatrix e e)
      (fun i => (R i).submatrix f f) := by
  obtain ⟨F,hf⟩ := h
  let a := Equiv.prodCongr e (Equiv.refl K)
  let b := Equiv.prodCongr f (Equiv.refl K)
  refine ⟨relabel a b F, fun i Z z hz => ?_⟩
  change (relabel a b F).apply ((L i ⊗ₖ Z).submatrix a a) * ((P ⊗ₖ J).submatrix b b) =
    z • ((R i ⊗ₖ (M * J)).submatrix b b)
  rw [relabel_apply,submatrix_mul_equiv,hf i Z z hz]
  rfl

theorem TraceRun.sum [Fintype T] (h : TraceRun M J P L R) :
    TraceRun M J P (fun _ : Unit => ∑ i, L i) (fun _ : Unit => ∑ i, R i) := by
  obtain ⟨F,hf⟩ := h
  refine ⟨F,fun _ Z z hz => ?_⟩
  have e {H : Type} (A : T → Sq H) (B : Sq K) :
      (∑ i, A i) ⊗ₖ B = ∑ i, A i ⊗ₖ B := by
    ext i j
    simp only [kroneckerMap_apply,Matrix.sum_apply,Finset.sum_mul]
  rw [e,e]
  change F.toLinearMap _ * _ = _
  rw [map_sum,Matrix.sum_mul,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => hf i Z z hz

end CatalyticStructure

namespace CatalyticStructure

open Matrix Finset BlockDiagMemory QuantumCommon QCert CentralTargetRates NoncommutingTargetRates
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator

scoped notation "TraceSlice" => (fun {A K : Type} (X : Sq (A × K)) (b c : A) =>
  Matrix.submatrix X (Prod.mk b) (Prod.mk c))

def traceSwap (A I K : Type) : A × I × K ≃ I × A × K where
  toFun x := (x.2.1,x.1,x.2.2)
  invFun x := (x.2.1,x.1,x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable {A I O K : Type} [Fintype A] [Fintype I] [Fintype O] [Fintype K]
  [DecidableEq A] [DecidableEq I] [DecidableEq O] [DecidableEq K]

omit [DecidableEq A] [DecidableEq K] in
theorem trace_slice_mul (X : Sq (A × K)) (P : Sq A) (J : Sq K) (b c : A) :
    TraceSlice (X * (P ⊗ₖ J)) b c = (∑ d, P d c • TraceSlice X b d) * J := by
  rw [Matrix.sum_mul]
  ext i j
  simp only [submatrix_apply,Matrix.sum_apply,Matrix.mul_apply,
    Fintype.sum_prod_type,kroneckerMap_apply,Matrix.smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

omit [Fintype A] [Fintype K] [DecidableEq A] [DecidableEq K] in
theorem trace_slice_tensor (P : Sq A) (J : Sq K) (b c : A) :
    TraceSlice (P ⊗ₖ J) b c = P b c • J := rfl

theorem trace_slice_pass (F : CPTPMap I O) (X : Sq (A × I)) (b c : A) :
    TraceSlice ((kronChannel (CPTPMap.id A) F).apply X) b c = F.apply (TraceSlice X b c) := by
  unfold CPTPMap.id kronChannel CPTPMap.apply CPMap.apply
  dsimp only
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply,Fintype.sum_prod_type,Fintype.sum_unique,
    conjTranspose_kronecker,conjTranspose_one]
  ext i j
  simp [submatrix_apply,Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    kroneckerMap_apply,Matrix.one_apply,ite_mul,mul_ite]

theorem trace_slice_wire (F : CPTPMap (I × K) (O × K)) (M J : Sq K) (Q : Sq O)
    (X : Sq (A × K)) (P S : Sq A) (Y : Sq I) (R : Sq O)
    (hx : X * (P ⊗ₖ J) = S ⊗ₖ (M * J)) (hf : TraceLaw M J Q F Y R) :
    (kronChannel (CPTPMap.id A) F).apply
      ((Y ⊗ₖ X).submatrix (traceSwap A I K) (traceSwap A I K)) * (P ⊗ₖ (Q ⊗ₖ J)) =
      S ⊗ₖ (R ⊗ₖ (M * J)) := by
  suffices h : ∀ b c, TraceSlice ((kronChannel (CPTPMap.id A) F).apply
      ((Y ⊗ₖ X).submatrix (traceSwap A I K) (traceSwap A I K)) * (P ⊗ₖ (Q ⊗ₖ J))) b c =
      TraceSlice (S ⊗ₖ (R ⊗ₖ (M * J))) b c by
    ext ⟨b,i⟩ ⟨c,j⟩
    exact congrArg (fun H : Sq (O × K) => H i j) (h b c)
  intro b c
  have he : (∑ d, P d c • TraceSlice X b d) * J = S b c • (M * J) := by
    rw [← trace_slice_mul,hx,trace_slice_tensor]
  have ht := hf _ _ he
  rw [trace_slice_mul,trace_slice_tensor]
  have hh : Y ⊗ₖ (∑ d, P d c • TraceSlice X b d) =
      ∑ d, P d c • TraceSlice ((Y ⊗ₖ X).submatrix (traceSwap A I K) (traceSwap A I K)) b d := by
    ext i j
    simp only [kroneckerMap_apply,Matrix.sum_apply,Finset.mul_sum,traceSwap,Equiv.coe_fn_mk]
    exact Finset.sum_congr rfl fun d _ => mul_left_comm _ _ _
  rw [hh] at ht
  change F.toLinearMap _ * _ = _ at ht
  rw [map_sum] at ht
  simp only [trace_slice_pass,map_smul] at ht ⊢
  exact ht

end CatalyticStructure
