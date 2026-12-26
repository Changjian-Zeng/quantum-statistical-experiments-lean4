import QuantumSpectral.FiniteLower

/-! Nondegeneracy of the trace radius and the exceptional zero-dimensional case. -/
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius
variable {m : ℕ} {S R : Set (Space m)}

theorem pathRadius_pos [Nonempty (Fin m)] (ks : IsCompact S) (kr : IsCompact R)
    (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosDef) (hr : ∀ Y ∈ R, Y.PosDef) (d r : ℝ) :
    0 < pathRadius S R d r := by
  obtain ⟨_,_,_,_,_,upper,_⟩ := path_lower ks kr ns nr hs hr d r
  obtain ⟨C,hC,_,thick⟩ := uniform_radii (root_compact d ks hs) (root_compact r kr hr)
    (root_units d hs) (root_units r hr)
  obtain ⟨l,r'⟩ := thick (1/2) (by norm_num) (by norm_num)
  let a := ((1-1/2)/C) / ‖(1 : Space m)‖
  have norm_pos : 0 < ‖(1 : Space m)‖ := norm_pos_iff.mpr one_ne_zero
  have ha : 0 < a := div_pos (div_pos (by norm_num) hC) norm_pos
  let Z := (a:ℂ) • (1 : Space m)
  have small : ‖Z‖ ≤ (1-1/2)/C := by
    unfold Z
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg ha.le]
    exact (div_mul_cancel₀ _ norm_pos.ne').le
  obtain ⟨P,hp⟩ := ns.image (rootAt d)
  obtain ⟨Q,hq⟩ := nr.image (rootAt r)
  have zero : sq (0 : Space m) ≤ 1 := by simp [sq]
  have left : Z ∈ leftDomain (rootAt d '' S) := by
    have h := l 0 (mem_iUnion₂.mpr ⟨P,hp,0,zero,by simp⟩) Z small
    simpa only [smul_zero,zero_add] using h
  have right : Z ∈ rightDomain (rootAt r '' R) := by
    have h := r' 0 (mem_iUnion₂.mpr ⟨Q,hq,0,zero,by simp⟩) Z small
    simpa only [smul_zero,zero_add] using h
  have hm : 0 < m := by simpa using Fintype.card_pos (α := Fin m)
  refine lt_of_lt_of_le (show 0 < a*m by positivity) (upper _ ?_)
  refine ⟨_,left,_,right,Path.refl _,fun _ => ⟨fun _ _ _ bound => bound _ (.inl left),?_⟩⟩
  change Z.trace = ((a*(m:ℝ):ℝ):ℂ)
  simp [Z,trace_smul,trace_one]

theorem pathRadius_dim_zero {S R : Set (Space 0)} (d r : ℝ) :
    pathRadius S R d r = 0 := by
  have e : {t : ℝ | 0 < t ∧ pathAt S R d r t} = ∅ := by
    ext t
    simp only [mem_ofPred_eq,mem_empty_iff_false,iff_false]
    rintro ⟨ht,_,_,_,_,p,hp⟩
    have eq := (hp 0).2
    have z : (t:ℂ) = 0 := eq.symm.trans (by simp [Matrix.trace])
    exact ht.ne' (Complex.ofReal_eq_zero.mp z)
  simp [pathRadius,e]

theorem blockLoss_dim_zero {S R : Set (Space 0)} (ks : IsCompact S) (kr : IsCompact R)
    (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosDef) (hr : ∀ Y ∈ R, Y.PosDef) (d r : ℝ)
    (n : ℕ) (hn : 0 < n) : blockLoss S R d r n = 0 := by
  have tr : ∀ Z : Space (0^n), Z.trace = 0 := by
    rw [zero_pow hn.ne']
    intro Z
    simp [Matrix.trace]
  have eq : ∀ H G T : Space (0^n), risk H G T = 0 := by
    intro H G T
    simp [risk,tr]
  have ps := positive_left (rootAt d '' S) n
  have pr := positive_right (rootAt r '' R) n
  rw [left_root S hs] at ps
  rw [right_root R hr] at pr
  obtain ⟨T,hT,bound⟩ := block_optimal ks kr ns nr hs hr d r n
  apply le_antisymm
  · exact Allows.loss_le ps pr (ns.image _) (nr.image _) ⟨T,hT,fun _ _ _ _ => (eq _ _ _).le⟩
  obtain ⟨A,hA⟩ : (blockRows S d n).Nonempty := ns.image _
  obtain ⟨B,hB⟩ : (blockRows R r n).Nonempty := nr.image _
  exact (eq A B T).ge.trans (bound A hA B hB)

end QuantumSpectral

#print axioms QuantumSpectral.pathRadius_pos
#print axioms QuantumSpectral.pathRadius_dim_zero
#print axioms QuantumSpectral.blockLoss_dim_zero

