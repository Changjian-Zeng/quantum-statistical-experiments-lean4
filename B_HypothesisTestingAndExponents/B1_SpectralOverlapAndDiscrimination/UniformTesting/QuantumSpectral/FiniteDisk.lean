import QuantumSpectral.DiskRates
import QuantumSpectral.UniformSlice

/-! A single finite decomposition whose advantage exceeds a metric packing
constant separates the entire trace slice. No idempotent principle is used. -/
noncomputable section
namespace QuantumSpectral.Interpolation
open QuantumSpectral Matrix Set
open scoped Classical Matrix.Norms.Frobenius
variable {m n : ℕ} {A B : Set (Space m)} {a t b C δ : ℝ}

private theorem omitted_norm {ι : Type} (F : ι → ℂ) {M T : ℝ} (hM : 0 ≤ M) (hb : 0 ≤ b)
    (hs : (2*M+2)*b < T)
    (hp : ∀ x : Fin (⌊M⌋₊+1) → ι,
      (∀ i j, i ≠ j → 2*b < ‖F (x i) - F (x j)‖) → (↑(⌊M⌋₊+1 : ℕ) : ℝ) ≤ M) :
    ∃ r : ℝ, b < r ∧ r < T-b ∧ ∀ x, ‖F x‖ ≠ r := by
  let k := ⌊M⌋₊
  have hk : 0 < (k:ℝ)+1 := by positivity
  have lg : 2*b < T / ((k:ℝ)+1) := by
    apply (lt_div_iff₀ hk).mpr
    have H : (k:ℝ) ≤ M := Nat.floor_le hM
    linarith only [hs,mul_le_mul_of_nonneg_right H hb]
  obtain ⟨c,hc,lt⟩ := exists_between lg
  have pos : 0 < c := by linarith
  let r (i : Fin (k+1)) : ℝ := (i.val + (1/2:ℝ))*c
  by_contra no
  have hit (i : Fin (k+1)) : ∃ x, ‖F x‖ = r i := by
    by_contra h
    apply no
    refine ⟨r i,?_,?_,fun x he => h ⟨x,he⟩⟩
    · unfold r
      linarith only [hc,mul_nonneg (Nat.cast_nonneg (α:=ℝ) i.val) pos.le]
    · have hi : (i.val:ℝ) ≤ k := Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)
      unfold r
      linarith only [hc, (lt_div_iff₀ hk).mp lt, mul_le_mul_of_nonneg_right hi pos.le]
  choose x hx using hit
  have sep (i j : Fin (k+1)) (hij : j < i) : 2*b < ‖F (x i) - F (x j)‖ := by
    have hij' : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val from hij)
    have d := norm_sub_norm_le (F (x i)) (F (x j))
    rw [hx,hx] at d
    unfold r at d
    linarith only [hc,d,mul_le_mul_of_nonneg_right hij' pos.le]
  apply (Nat.lt_floor_add_one M).not_ge
  have u := hp x (fun i j ne => by
    rcases lt_or_gt_of_ne ne with h|h
    · rw [norm_sub_rev]
      exact sep j i h
    · exact sep i j h)
  simpa only [Nat.cast_add,Nat.cast_one] using u

theorem finite_disk_cut (ht : 0 < t) (hc : 0 < C) (hd : 0 < δ)
    (outer : ∀ Z ∈ hull (A ∪ B), ‖Z‖ ≤ C)
    (ha : 0 < a) (ha' : a < 1)
    (la : Thick A a {D | ‖D‖ ≤ (1-a)*δ})
    (lb : Thick B a {D | ‖D‖ ≤ (1-a)*δ})
    (hb : 0 ≤ b) (de : Decomposes A B n b)
    (small : (2*(1+2*C*a/((1-a)*δ))^(2*m^2-2)+2)*b < (a*t)^n) :
    DiskCut A B t := by
  obtain ⟨f,hf,l,r⟩ := de
  let g : Space m → ℂ := fun Z => Z.trace^n - f Z
  have sum (Z : Space m) : f Z + g Z = Z.trace^n := by simp [g]
  have hz : (0 : Space m) ∈ {D : Space m | ‖D‖ ≤ (1-a)*δ} := by
    simp only [Set.mem_ofPred_eq,norm_zero]
    exact mul_nonneg (sub_nonneg.mpr ha'.le) hd.le
  let F : TraceSlice (hull (A ∪ B)) t → ℂ := fun Z => f ((a:ℂ) • Z.val)
  let M := (1+2*C*a/((1-a)*δ))^(2*m^2-2)
  have hM : 0 ≤ M := by
    have pos := sub_pos.mpr ha'
    unfold M
    positivity
  have hp (x : Fin (⌊M⌋₊+1) → TraceSlice (hull (A ∪ B)) t)
      (hs : ∀ i j, i ≠ j → 2*b < ‖F (x i) - F (x j)‖) :
      (↑(⌊M⌋₊+1 : ℕ):ℝ) ≤ M := by
    let R := (1-a)*δ/a
    have hR : 0 < R := div_pos (mul_pos (sub_pos.mpr ha') hd) ha
    have sep : ∀ i j, i ≠ j → R < ‖(x i).val - (x j).val‖ := by
      intro i j hij
      by_contra! he
      apply (hs i j hij).not_ge
      apply shift_bound la lb hz hf.poly sum l r (x j).property.1
        ((x j).property.2.trans (x i).property.2.symm)
      simp only [Set.mem_ofPred_eq,norm_smul,Complex.norm_real,Real.norm_of_nonneg ha.le]
      exact (le_div_iff₀' ha).mp he
    have pk := trace_pack_centered hc hR (fun i => (x i).val)
      (fun i => outer _ (x i).property.1) sep
      (fun i => (x i).property.2.trans (x 0).property.2.symm)
    rw [show 2*C/R = 2*C*a/((1-a)*δ) by unfold R; rw [div_div_eq_mul_div]] at pk
    exact pk
  obtain ⟨u,lo,up,miss⟩ := omitted_norm F hM hb small hp
  have hu : 0 < u := hb.trans_lt lo
  let U := {Z | ‖F Z‖ < u}
  let P : Space m → ℂ := fun Z => (u:ℂ)⁻¹ * f ((a:ℂ) • Z)
  have hp' : Poly P := by
    have hyp : Poly (fun Z => f ((a:ℂ) • Z)) := by
      simpa only [add_zero] using hf.poly.affine a 0
    exact (Poly.const _).mul hyp
  have normP (Z : TraceSlice (hull (A ∪ B)) t) : ‖P Z.val‖ = ‖F Z‖ / u := by
    unfold P F
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hu.le,div_eq_inv_mul]
  refine ⟨U,⟨P,hp',?_,?_⟩,?_,?_⟩
  · intro Z hZ
    rw [normP]
    exact (div_lt_one hu).mpr hZ
  · intro Z hZ
    rw [normP]
    change ¬ ‖F Z‖ < u at hZ
    exact (one_lt_div hu).mpr (lt_of_le_of_ne (not_lt.mp hZ) (miss Z).symm)
  · intro Z hZ
    have he : (a:ℂ) • Z.val ∈ A := by simpa using la _ hZ _ hz
    exact (l _ he).trans_lt lo
  · intro Z hZ mem
    have he : (a:ℂ) • Z.val ∈ B := by simpa using lb _ hZ _ hz
    have h1 := (norm_sub_norm_le (((a:ℂ) • Z.val).trace^n) (F Z)).trans (r _ he)
    rw [norm_pow,trace_smul,smul_eq_mul,Z.property.2,norm_mul,Complex.norm_real,
      Complex.norm_real,Real.norm_of_nonneg ha.le,Real.norm_of_nonneg ht.le] at h1
    change ‖F Z‖ < u at mem
    linarith only [h1,mem,up]

end QuantumSpectral.Interpolation
