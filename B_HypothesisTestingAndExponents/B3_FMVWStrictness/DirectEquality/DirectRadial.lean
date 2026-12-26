import DirectPieces
import QuantumSpectral.RadialTail
import QuantumSpectral.PolynomialLoss
import QuantumSpectral.SplitSlice
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}
open ZeroInterDuality Set
variable {S R : Set (Space m)} {a t c : ℝ} {n : ℕ}


private theorem radial_control {q C M : ℝ} (ht : 0 < t) (hq : t < q)
    (hc : 0 ≤ C) (hm : 0 < M) (n N : ℕ) {A : Set (Space m)}
    (stable : ∀ {Z : Space m} {z : ℂ}, ‖z‖ ≤ 1 → Z ∈ A → z • Z ∈ A)
    {f : Space m → ℂ} {u : ℕ → Space m → ℂ}
    (stop : ∀ j, N < j → ∀ Z, u j Z = 0)
    (eval : ∀ (c : ℂ) Z, f (c • Z) = ∑ j ∈ Finset.range (N+1), c^j * u j Z)
    (bound : ∀ Z : Space m, ∀ B : ℝ, 0 ≤ B →
      (∀ c : ℂ, ‖c‖ = 1 → ‖f (c • Z)‖ ≤ B) → ∀ j, ‖u j Z‖ ≤ B)
    (big : ∀ Z ∈ A, ‖f Z‖ ≤ C)
    (cut : ∀ Z ∈ A, Z.trace = (t:ℂ) → ‖f Z‖ ≤ q^n / M^n)
    (Z : Space m) (hz : Z ∈ A) (htr : ‖Z.trace‖ ≤ M) :
    ‖partSum u t n Z‖ ≤ (1+C/(1-t/q))*q^n := by
  apply radial_tail ht hq hc n N Z.trace (fun i => u i Z)
    (bound Z C hc (fun _ k => big _ (stable k.le hz))) (fun j h => stop j h Z)
  intro hi
  have pos := ht.trans (hq.trans hi)
  have sm : ‖(t:ℂ)/Z.trace‖ ≤ 1 := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg ht.le]
    exact (div_le_one pos).mpr (hq.trans hi).le
  have eq : (((t:ℂ)/Z.trace) • Z).trace = (t:ℂ) := by
    rw [trace_smul,smul_eq_mul,div_mul_cancel₀ _ (norm_pos_iff.mp pos)]
  rw [← eval]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) htr n)
    (norm_nonneg _)).trans ((le_div_iff₀' (pow_pos hm n)).mp (cut _ (stable sm hz) eq))

theorem radial_decompose (ks : IsCompact S) (kr : IsCompact R)
    (h : BoundedSplit (leftDomain S) (rightDomain R) t) (ht : 0 < t)
    {q : ℝ} (hq : t < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Decomposes (leftDomain S) (rightDomain R) n (C*q^n) := by
  obtain ⟨C,hc,h⟩ := h
  have tr : Poly (fun Z : Space m => Z.trace) :=
    poly_sum Finset.univ (fun Z i => Z i i) (fun i => Poly.entry i i)
  obtain ⟨B,large⟩ := (((left_compact ks).union (right_compact kr)).image tr.cont).isBounded.exists_norm_le
  let M := |B|+1
  have hm : 0 < M := by unfold M; positivity
  have top (Z) (hZ : Z ∈ leftDomain S ∪ rightDomain R) : ‖Z.trace‖ ≤ M :=
    (large Z.trace ⟨Z,hZ,rfl⟩).trans ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one))
  have hq' := ht.trans hq
  have low := sub_pos.mpr ((div_lt_one hq').mpr hq)
  refine ⟨1+C/(1-t/q),by positivity,fun n => ?_⟩
  obtain ⟨f,hf,l,r,ll,rr⟩ := h (q^n/M^n) (by positivity)
  obtain ⟨N,u,hu,eu,pu,bu⟩ := radial_poly_parts hf
  obtain ⟨L,v,_,ev,pv,bv⟩ := radial_poly_parts ((Poly.const 1).sub hf)
  refine ⟨partSum u t n,partSum_homogeneous u t n hu,fun Z hz => ?_,fun Z hz => ?_⟩
  · exact radial_control ht hq hc hm n N left_smul eu pu bu l ll Z hz (top Z (.inl hz))
  · rw [partSum_compl u v t n N L eu ev (fun z W => by rw [← pu,← pv,add_comm,sub_add_cancel])]
    exact radial_control ht hq hc hm n L right_smul ev pv bv r rr Z hz (top Z (.inr hz))

theorem path_decompose (ext : SliceExtension m) (ks : IsCompact S) (kr : IsCompact R)
    (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosDef) (hr : ∀ Y ∈ R, Y.PosDef)
    {d r q : ℝ} (hq : pathRadius S R d r < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      Decomposes (leftDomain (rootAt d '' S)) (rightDomain (rootAt r '' R)) n (C*q^n) := by
  obtain ⟨t,ht,lt⟩ := exists_between hq
  obtain ⟨_,_,_,_,lo,_⟩ := path_lower ks kr ns nr hs hr d r
  exact radial_decompose (root_compact d ks hs) (root_compact r kr hr)
    (split_above ext ks kr ns nr hs hr ht) (lo.trans_lt ht) lt

end QuantumSpectral

#print axioms QuantumSpectral.radial_control
#print axioms QuantumSpectral.radial_decompose
#print axioms QuantumSpectral.path_decompose
