import QuantumCommon.FcPowerCost
import QuantumCommon.FcOne

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1800000

variable {I G U : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  [Fintype U] [DecidableEq U] {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}
  {a b t : ℝ} {n m j : ℕ} {J : Finset (Fin 2)}

omit [Fintype I] [DecidableEq I] in
theorem fcSample_pair (X : Fin 2 → Sq I) : ![X 0,X 1] = X := by
  funext i
  fin_cases i <;> rfl

/-- Use the extra registers only to test for an event impossible on the anchor.
The miss probability may be zero, and an empty test has miss probability one. -/
theorem fcSample_supply (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (h : FcAt (fun i => tensorPowerMat (X i) n) (fun i => tensorPowerMat (Y i) m) {1} t)
    (hj : binFailure X ^ j ≤ exp (-t)) :
    plainBlocks X Y (n+j) m := by
  obtain ⟨ht,T,hT⟩ := h
  let A (i : Fin 2) := T.apply (tensorPowerMat (X i) n)
  let B (i : Fin 2) := tensorPowerMat (Y i) m
  have ha (i : Fin 2) : IsQuantumState (A i) :=
    ⟨T.apply_posSemidef (tensorPowerMat_isQuantumState (hx i) n).1,
      (T.apply_trace _).trans (tensorPowerMat_isQuantumState (hx i) n).2⟩
  have hb (i : Fin 2) : IsQuantumState (B i) := tensorPowerMat_isQuantumState (hy i) m
  have h₁ : A 1 = B 1 := binFlag_equal (ha 1) (hb 1) (by simpa [fcMass, A, B] using hT 1)
  have h₀ : (B 0 - (exp (-t) : ℂ) • A 0).PosSemidef := by
    simpa [fcMass, A, B, LoewnerLE] using hT 0
  have hd : LoewnerLE (A 0) ((exp t : ℂ) • B 0) := by
    have hs := h₀.smul (show (0 : ℂ) ≤ (exp t : ℂ) by exact_mod_cast (exp_pos t).le)
    rw [smul_sub, smul_smul, ← Complex.ofReal_mul, ← exp_add, add_neg_cancel, exp_zero,
      Complex.ofReal_one, one_smul] at hs
    exact hs
  have hw : Exact (fun i : Fin 2 => tensorPowerMat (![X 0,X 1] i) n) ![A 0,B 1] := by
    rw [fcSample_pair, ← h₁, fcSample_pair]
    exact ⟨T,fun i => rfl⟩
  obtain ⟨he,hz,heX,hq,hu⟩ := binMiss_data (Z := X 1) (hx 0)
  have hg := binFlag_exact n j (hx 0) (hx 1) he hz heX hq hu
    (one_le_exp_iff.mpr ht) (by rw [one_div, ← exp_neg]; exact hj) (ha 0) (hb 0) hd hw
  rw [fcSample_pair, fcSample_pair] at hg
  exact hg

/-- Adjoin one common register in the original word coordinates. -/
theorem fcSample_step (hx : ∀ i, IsQuantumState (X i))
    (h : FcAt (fun _ => (1 : Sq Unit)) X J b) (n : ℕ) :
    FcAt (fcBlock X n) (fcBlock X (n+1)) J b := by
  let e : (Fin (n+1) → I) ≃ ((Fin n → I) × I) :=
    (splitWord I n 1).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.funUnique _ _))
  let W (i : Fin 2) := fcBlock X n i ⊗ₖ X i
  have he : Exact W (fcBlock X (n+1)) := by
    obtain ⟨T,hT⟩ := (common_relabel_iff (Equiv.refl _) e W W).mp (exact_id W)
    refine ⟨T,fun i => (hT i).trans ?_⟩
    change _ = tensorPowerMat (X i) (n+1)
    rw [tensor_split (X i) n 1]
    ext x y
    simp only [W, fcBlock, submatrix_apply, kroneckerMap_apply,
      tensorPowerMat_apply, Fintype.prod_unique]
    rfl
  obtain ⟨hb,T,hT⟩ := h
  refine ⟨hb,fcFits_post (fcFits_pre (binOne_attach (fcBlock X n)) ?_) he⟩
  refine ⟨kronChannel (CPTPMap.id _) T,fun i => ?_⟩
  rw [kron_apply, CPTPMap.id_apply]
  have hs := (fcBlock_state hx n i).1.kronecker
    (show (X i - (fcMass J b i : ℂ) • T.apply 1).PosSemidef from hT i)
  have hd (A : Sq (Fin n → I)) (B C : Sq I) : A ⊗ₖ (B-C) = A ⊗ₖ B - A ⊗ₖ C := by
    ext x y
    simp [kroneckerMap_apply, mul_sub]
  rw [hd,kronecker_smul] at hs
  exact hs

/-- A common replacement for each extra register gives the converse for any anchor set. -/
theorem fcSample_converse (hx : ∀ i, IsQuantumState (X i))
    (h : FcAt (fun _ => (1 : Sq Unit)) X J b)
    (g : plainBlocks X Y (n+j) m) :
    FcAt (fcBlock X n) (fcBlock Y m) J (j*b) := by
  have hh (k : ℕ) : FcAt (fcBlock X n) (fcBlock X (n+k)) J (k*b) := by
    induction k with
    | zero =>
      rw [Nat.cast_zero,zero_mul,Nat.add_zero]
      exact (fcZero (fcBlock_state hx n) (fcBlock_state hx n)).mpr (exact_id _)
    | succ k ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← Nat.add_assoc]
      exact fcAt_chain ih (fcSample_step hx h _)
  exact ⟨(hh j).1,fcFits_post (hh j).2 g⟩

/-- Convert linear bounds on the extra copies into a minimum statement.
Feasibility is explicit because the real infimum alone does not detect an empty domain. -/
theorem fcSample_minimum (hx : ∀ i, IsQuantumState (X i))
    (ha : 0 < a) (hb : 0 < b) (h : FcAt (fun _ => (1 : Sq Unit)) X J b)
    (supply : ∀ k : ℕ, FcAt (fcBlock X n) (fcBlock Y m) J (k*a) →
      plainBlocks X Y (n+k) m)
    (hf : ∃ s, FcAt (fcBlock X n) (fcBlock Y m) J s) :
    ∃ k : ℕ, IsLeast {l : ℕ | plainBlocks X Y (n+l) m} k ∧
      fcCost (fcBlock X n) (fcBlock Y m) J / b ≤ k ∧
      k ≤ ⌈fcCost (fcBlock X n) (fcBlock Y m) J / a⌉₊ := by
  classical
  let d := fcCost (fcBlock X n) (fcBlock Y m) J
  let u := ⌈d / a⌉₊
  have hu : plainBlocks X Y (n+u) m := supply u
    ((fcCost_iff (fcBlock_state hx n) hf _).mpr ((div_le_iff₀ ha).mp (Nat.le_ceil _)))
  have hex : ∃ l : ℕ, plainBlocks X Y (n+l) m := ⟨u,hu⟩
  refine ⟨Nat.find hex,⟨Nat.find_spec hex,fun _ hg => Nat.find_min' hex hg⟩,
    (div_le_iff₀ hb).mpr ?_, Nat.find_min' hex hu⟩
  exact (fcLeast hf).2 (fcSample_converse hx h (Nat.find_spec hex))

theorem fcSample_anchor (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (ha : binFailure X ≤ exp (-a)) (k : ℕ)
    (h : FcAt (fcBlock X n) (fcBlock Y m) {1} (k*a)) :
    plainBlocks X Y (n+k) m := by
  apply fcSample_supply hx hy h
  rw [← mul_neg, exp_nat_mul]
  exact pow_le_pow_left₀ (binMiss_data (Z := X 1) (hx 0)).2.2.2.1 ha k

end QuantumCommon
