import CatTrace
import CatColumns
import CatRates
import CatSupport

namespace CatalyticStructure

open Matrix Finset BlockDiagMemory QuantumCommon QCert CentralTargetRates NoncommutingTargetRates
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {T I O K : Type} [Fintype I] [Fintype O] [Fintype K]
  [DecidableEq I] [DecidableEq O] [DecidableEq K]

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {M J : Sq K} {P : Sq O} {Q : Sq B} {L : T → Sq I} {R : T → Sq O}
  {Y : T → Sq A} {S : T → Sq B}

theorem TraceRun.tensor (h : TraceRun M J P L R) (g : TraceRun M J Q Y S) :
    TraceRun M J (P ⊗ₖ Q) (fun i => L i ⊗ₖ Y i) (fun i => R i ⊗ₖ S i) := by
  obtain ⟨F,hf⟩ := h
  obtain ⟨G,hg⟩ := g
  let e := (Equiv.prodAssoc I A K).trans (traceSwap I A K)
  let a := traceSwap O A K
  let b := Equiv.prodAssoc O B K
  let H := relabel e a (kronChannel (CPTPMap.id A) F)
  let H' := relabel (Equiv.refl (O × A × K)) b (kronChannel (CPTPMap.id O) G)
  refine ⟨H'.comp H,fun i Z z hz => ?_⟩
  have hr : H.apply ((L i ⊗ₖ Y i) ⊗ₖ Z) =
      (Y i ⊗ₖ F.apply (L i ⊗ₖ Z)).submatrix a a := by
    have ht : (L i ⊗ₖ Y i) ⊗ₖ Z = (Y i ⊗ₖ (L i ⊗ₖ Z)).submatrix e e := by
      ext ⟨⟨u,v⟩,w⟩ ⟨⟨u',v'⟩,w'⟩
      change L i u u' * Y i v v' * Z w w' = Y i v v' * (L i u u' * Z w w')
      ring
    rw [ht]
    unfold H
    rw [relabel_apply,kron_apply,CPTPMap.id_apply]
  have hp : (P ⊗ₖ Q) ⊗ₖ J = (P ⊗ₖ (Q ⊗ₖ J)).submatrix b b := by
    ext ⟨⟨u,v⟩,w⟩ ⟨⟨u',v'⟩,w'⟩
    exact mul_assoc (P u u') (Q v v') (J w w')
  have hs : F.apply (L i ⊗ₖ Z) * (P ⊗ₖ J) = (z • R i) ⊗ₖ (M * J) := by
    rw [hf i Z z hz,smul_kronecker]
  have hu := trace_slice_wire G M J Q _ _ _ _ _ hs (hg i)
  have hh (D : Sq (O × A × K)) : H'.apply D =
      ((kronChannel (CPTPMap.id O) G).apply D).submatrix b b :=
    relabel_apply (Equiv.refl _) b _ D
  rw [CPTPMap.comp_apply,hr,hp,hh,submatrix_mul_equiv,hu,smul_kronecker]
  ext ⟨⟨u,v⟩,w⟩ ⟨⟨u',v'⟩,w'⟩
  exact congrArg (fun x : ℂ => z * x)
    (mul_assoc (R i u u') (S i v v') ((M * J) w w')).symm

theorem TraceRun.select {U : Type} (h : TraceRun M J P L R) (f : U → T) :
    TraceRun M J P (fun i => L (f i)) (fun i => R (f i)) := by
  obtain ⟨F,hf⟩ := h
  exact ⟨F,fun i => hf (f i)⟩

theorem trace_empty_word (M J : Sq K) (L : T → Sq I) (R : T → Sq O) :
    TraceRun M J (SlotTensor (fun _ : Fin 0 => P))
      (fun w : Fin 0 → T => ColWord L w) (fun w : Fin 0 → T => ColWord R w) := by
  let e := Equiv.ofUnique (Fin 0 → O) (Fin 0 → I)
  have h := (trace_bypass M J (fun w : Fin 0 → T => ColWord L w)).reindex (Equiv.refl _) e
  rw [submatrix_one_equiv] at h
  have hp : SlotTensor (fun _ : Fin 0 => P) = 1 := by
    ext i j
    simp [Matrix.one_apply,Subsingleton.elim i j]
  have hr : (fun w : Fin 0 → T => ColWord R w) =
      fun w : Fin 0 → T => (ColWord L w).submatrix e e := by
    funext w
    ext i j
    simp
  rw [hp,hr]
  exact h

theorem TraceRun.words (h : TraceRun M J P L R) (n : ℕ) :
    TraceRun M J (SlotTensor (fun _ : Fin n => P))
      (fun w : Fin n → T => ColWord L w) (fun w : Fin n → T => ColWord R w) := by
  induction n with
  | zero => exact trace_empty_word _ _ _ _
  | succ n ih =>
    have ht := (h.select (fun w : Fin (n+1) → T => w 0)).tensor
      (ih.select (fun w : Fin (n+1) → T => fun i => w i.succ))
    simp only [slot_tensor_succ]
    exact ht.reindex (stepWord I n) (stepWord O n)

end CatalyticStructure

namespace CatalyticStructure

open Matrix Finset BlockDiagMemory QuantumCommon QCert CentralTargetRates NoncommutingTargetRates
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {T I O K : Type} [Fintype I] [Fintype O] [Fintype K]
  [DecidableEq I] [DecidableEq O] [DecidableEq K]

variable {M J : Sq K} {P : Sq O} {L : T → Sq I} {R : T → Sq O}

theorem TraceRun.bound (h : TraceRun M J P L R)
    (hj : Jᴴ = J) (hjj : J * J = J) (hp : Pᴴ = P) (hpp : P * P = P) (i : T) :
    TraceN (R i) * TraceN (M * J) ≤ TraceN (L i) * TraceN M := by
  obtain ⟨F,hf⟩ := h
  have he := hf i M 1 (one_smul ℂ (M * J)).symm
  rw [one_smul] at he
  rw [← trace_n_tensor,← trace_n_tensor,← he]
  refine (trace_n_right _ ?_ ?_).trans (trace_n_channel _ _)
  · rw [conjTranspose_kronecker,hp,hj]
  · rw [← mul_kronecker_mul,hpp,hjj]

theorem TraceRun.repeat_bound (h : TraceRun M J P L R)
    (hj : Jᴴ = J) (hjj : J * J = J) (hp : Pᴴ = P) (hpp : P * P = P) (i : T) (a : ℕ)
    {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {Q : Sq B} {X : T → Sq A} {Y : T → Sq B}
    (g : TraceRun M J Q X Y) (hq : Qᴴ = Q) (hqq : Q * Q = Q) :
    TraceN (Y i) * TraceN (R i) ^ a * TraceN (M * J) ≤
      TraceN (X i) * TraceN (L i) ^ a * TraceN M := by
  induction a generalizing A B with
  | zero => simpa only [pow_zero,mul_one] using g.bound hj hjj hq hqq i
  | succ a ih =>
    have he := ih (g.tensor h) (by rw [conjTranspose_kronecker,hq,hp])
      (by rw [← mul_kronecker_mul,hqq,hpp])
    simpa only [trace_n_tensor,pow_succ',mul_assoc] using he

theorem TraceRun.power_bound (h : TraceRun M J P L R)
    (hj : Jᴴ = J) (hjj : J * J = J) (hp : Pᴴ = P) (hpp : P * P = P) (i : T) (a : ℕ) :
    TraceN (R i) ^ a * TraceN (M * J) ≤ TraceN (L i) ^ a * TraceN M := by
  have hu : TraceN (1 : Sq Unit) = 1 := by
    simp
  have he := h.repeat_bound hj hjj hp hpp i a
    (trace_bypass M J (fun _ : T => (1 : Sq Unit))) conjTranspose_one (Matrix.one_mul _)
  rwa [hu,one_mul,one_mul] at he

theorem TraceRun.contract (h : TraceRun M J P L R)
    (hj : Jᴴ = J) (hjj : J * J = J) (hm : M * J ≠ 0)
    (hp : Pᴴ = P) (hpp : P * P = P) (i : T) :
    TraceN (R i) ≤ TraceN (L i) := by
  by_contra! ht
  have hx := trace_n_nonneg (L i)
  have hy := hx.trans_lt ht
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hx hy.le)
    ((div_lt_one hy).mpr ht)).mul_const (TraceN M)
  rw [zero_mul] at hl
  obtain ⟨a,ha⟩ := (hl.eventually_lt_const (trace_n_pos hm)).exists
  dsimp only at ha
  rw [div_pow,div_mul_eq_mul_div,div_lt_iff₀ (pow_pos hy a),mul_comm (TraceN (M * J))] at ha
  exact ha.not_ge (h.power_bound hj hjj hp hpp i a)

end CatalyticStructure

namespace CatalyticStructure

open Matrix Finset BlockDiagMemory QuantumCommon QCert CentralTargetRates NoncommutingTargetRates
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {T I O K : Type} [Fintype I] [Fintype O] [Fintype K]
  [DecidableEq I] [DecidableEq O] [DecidableEq K]

variable {M J : Sq K} {Q : Sq O} {E : Sq I} {L : T → Sq I} {R : T → Sq O}
    [Fintype T] [DecidableEq T]

omit [DecidableEq T] in
theorem TraceRun.square (h : TraceRun M J Q L R)
    (hj : Jᴴ = J) (hjj : J * J = J) (hm : M * J ≠ 0)
    (hq : Qᴴ = Q) (hqq : Q * Q = Q) (n : ℕ)
    {A : Type} [Fintype A] [DecidableEq A] (C : (Fin n → T) → Sq A) :
    TraceN (∑ w, C w ⊗ₖ ColWord R w) ≤ TraceN (∑ w, C w ⊗ₖ ColWord L w) := by
  have g := ((trace_bypass M J C).tensor (h.words n)).sum
  refine g.contract hj hjj hm ?_ ?_ ()
  · simp only [conjTranspose_kronecker,conjTranspose_one,slot_tensor_star,hq]
  · simp only [← mul_kronecker_mul,Matrix.one_mul,slot_tensor_mul,hqq]

omit [DecidableEq T] in
theorem trace_coeff_pad {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq D] {P : Matrix D A ℂ} {V : Matrix D B ℂ}
    (hp : Pᴴ * P = 1) (hv : Vᴴ * V = 1) (n : ℕ)
    (C : (Fin n → T) → Matrix A B ℂ) (L : T → Sq I) :
    TraceN (∑ w, (P * C w * Vᴴ) ⊗ₖ ColWord L w) =
      TraceN (∑ w, C w ⊗ₖ ColWord L w) := by
  let H : Sq (Fin n → I) := 1
  have ha : (P ⊗ₖ H)ᴴ * (P ⊗ₖ H) = 1 := by
    rw [conjTranspose_kronecker,← mul_kronecker_mul,hp]
    simp only [H,conjTranspose_one,Matrix.one_mul,one_kronecker_one]
  have hb : (V ⊗ₖ H)ᴴ * (V ⊗ₖ H) = 1 := by
    rw [conjTranspose_kronecker,← mul_kronecker_mul,hv]
    simp only [H,conjTranspose_one,Matrix.one_mul,one_kronecker_one]
  rw [← trace_n_pad (∑ w, C w ⊗ₖ ColWord L w) ha hb]
  simp only [Matrix.mul_sum,Matrix.sum_mul,conjTranspose_kronecker,← mul_kronecker_mul,H,
    conjTranspose_one,Matrix.one_mul,Matrix.mul_one]

theorem TraceRun.complete (h : TraceRun M J Q L R)
    (hj : Jᴴ = J) (hjj : J * J = J) (hm : M * J ≠ 0)
    (hq : Qᴴ = Q) (hqq : Q * Q = Q) : TraceComplete L R := by
  intro n A B _ _ _ _ C
  let P := BMat (Sum.inl : A → A ⊕ B)
  let V := BMat (Sum.inr : B → A ⊕ B)
  have hp : Pᴴ * P = 1 := bmat_gram Sum.inl_injective
  have hv : Vᴴ * V = 1 := bmat_gram Sum.inr_injective
  rw [← trace_coeff_pad hp hv n C R,← trace_coeff_pad hp hv n C L]
  exact h.square hj hjj hm hq hqq n (fun w => P * C w * Vᴴ)

theorem trace_complete (U : CPTPMap (I × K) (O × K))
    (hj : Jᴴ = J) (hjj : J * J = J) (hm : M * J ≠ 0)
    (hq : Qᴴ = Q) (hqq : Q * Q = Q) (hl : ∀ i, L i * E = L i)
    (hs : ∀ k, (E ⊗ₖ J) * (U.kraus k)ᴴ * (Q ⊗ₖ J) =
      (E ⊗ₖ (1 : Sq K)) * (U.kraus k)ᴴ * (Q ⊗ₖ J))
    (hc : ∀ i, U.apply (L i ⊗ₖ M) * (Q ⊗ₖ J) = R i ⊗ₖ (M * J)) :
    TraceComplete L R :=
  (trace_run U hl hs hc).complete hj hjj hm hq hqq

theorem trace_complete_zero (L : T → Sq I) (hr : ∀ i, R i = 0) :
    TraceComplete L R := by
  intro n A B _ _ _ _ C
  cases n with
  | zero =>
    let M : Sq Unit := 1
    have hm : M * M ≠ 0 := by
      simp [M]
    have h := trace_empty_word (P := (1 : Sq O)) M M L R
    let P := BMat (Sum.inl : A → A ⊕ B)
    let V := BMat (Sum.inr : B → A ⊕ B)
    have hp : Pᴴ * P = 1 := bmat_gram Sum.inl_injective
    have hv : Vᴴ * V = 1 := bmat_gram Sum.inr_injective
    rw [← trace_coeff_pad hp hv 0 C R,← trace_coeff_pad hp hv 0 C L]
    have g := ((trace_bypass M M (fun w => P * C w * Vᴴ)).tensor h).sum
    refine g.contract conjTranspose_one (Matrix.one_mul _) hm ?_ ?_ ()
    · simp only [conjTranspose_kronecker,conjTranspose_one,slot_tensor_star]
    · simp only [← mul_kronecker_mul,Matrix.one_mul,slot_tensor_mul]
  | succ n =>
    have he (w : Fin (n+1) → T) : ColWord R w = 0 := by
      ext i j
      simp only [Matrix.of_apply,Fin.prod_univ_succ,hr,Matrix.zero_apply,zero_mul]
    simp only [he,kronecker_zero,Finset.sum_const_zero,trace_n_zero]
    exact trace_n_nonneg _

end CatalyticStructure

namespace CatalyticStructure

open Matrix Finset BlockDiagMemory QuantumCommon QCert CentralTargetRates NoncommutingTargetRates
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {I D G T S : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype G] [DecidableEq G] {A B P : Sq I} {Q : Sq D} {J K : Sq G}
    {X : T → Sq I} {Y : T → Sq D} {U : CPTPMap (I × G) (D × G)}

theorem Physical.invariant {L : S → Sq I} {R : S → Sq D}
    (h : Physical U K J A Q L R) (B : Sq I) (t : Fin U.krausLen) :
    ((B * A) ⊗ₖ J) * (U.kraus t)ᴴ * (Q ⊗ₖ J) =
      ((B * A) ⊗ₖ (1 : Sq G)) * (U.kraus t)ᴴ * (Q ⊗ₖ J) := by
  have h₀ := h.wipe (J-1) (by rw [Matrix.sub_mul,h.square,Matrix.one_mul,sub_self]) t
  have he := congrArg (fun x => (B ⊗ₖ (1 : Sq G)) * x) h₀
  have hd : ((B * A) ⊗ₖ (J-1)) = ((B * A) ⊗ₖ J) - ((B * A) ⊗ₖ (1 : Sq G)) := by
    ext i j
    simp only [kroneckerMap_apply,Matrix.sub_apply,mul_sub]
  simpa only [← Matrix.mul_assoc,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_zero,hd,
    Matrix.sub_mul,sub_eq_zero] using he

variable [Fintype S] [DecidableEq S]

theorem kernel_complete (h : CommonCatalytic X Y) (hx : ∀ i, IsQuantumState (X i)) (o : T)
    (hp : Anchor.KernelProj (X o) P) (hq : Anchor.KernelProj (Y o) Q)
    (f : S → T) (p : S → ℝ) (hs : ∀ i, 0 < p i)
    (hg : ∀ i, P * X (f i) * P = p i • A) :
    TraceComplete (fun i => (p i)⁻¹ • (X (f i) * P)) (fun i => (p i)⁻¹ • (Y (f i) * Q)) := by
  cases isEmpty_or_nonempty S with
  | inl hem => exact trace_complete_zero _ (fun i => isEmptyElim i)
  | inr hn =>
    obtain ⟨s⟩ := hn
    let _ : Nonempty T := ⟨o⟩
    obtain ⟨G,_,_,H,hk,ht,U,hu⟩ := common_compress h
    have hg' : Nonempty G := by
      by_contra! he
      have h₀ := ht o
      simp [Matrix.trace] at h₀
    obtain ⟨J,hj,_⟩ := physical_pos (fun i => (hx i).1) hp hq hk hu f s hs hg
    have ha : A.PosSemidef := by
      have pc := (hx (f s)).1.conjTranspose_mul_mul_same P
      rw [hp.1.eq,hg] at pc
      simpa only [inv_smul_smul₀ (hs s).ne'] using pc.smul (inv_nonneg.mpr (hs s).le)
    obtain ⟨B,hb⟩ := pin_of_psd ha
    refine trace_complete U hj.star hj.square hj.live hq.1.eq (kernel_square hq)
      ?_ (hj.invariant B) ?_
    · intro i
      rw [Matrix.smul_mul,← Matrix.mul_assoc,pin_column (hx (f i)).1 hp.1 (hg i) hb]
    · intro i
      rw [smul_kronecker,smul_kronecker,← Complex.coe_smul,CPTPMap.apply_smul,
        Matrix.smul_mul,hj.col,Complex.coe_smul]

end CatalyticStructure
