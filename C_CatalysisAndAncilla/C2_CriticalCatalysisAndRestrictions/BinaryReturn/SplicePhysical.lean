import SplicePiece

noncomputable section
namespace FlagSplice
open Real Matrix QuantumFlags FlagSlopes
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 2000000

variable {I J O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype J] [DecidableEq J]
  {X Y E F : Matrix I I ℂ} {U V B C : Matrix O O ℂ}


omit [DecidableEq O] in
theorem Piece.table {D : J → J → Matrix I I ℂ} {A B : J → J → Matrix O O ℂ}
    {a b : J → ℝ} (p : ∀ j k, Piece X Y (D j k) (A j k) (B j k))
    (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j)
    (sa : 0 < ∑ j, a j) (sb : 0 < ∑ j, b j)
    (tp : ∀ j, ∑ k, D j k = 1)
    (x : ∀ k, ∑ j, a j • A j k = a k • U)
    (y : ∀ k, ∑ j, b j • B j k = b k • V) :
    HasClassicalReturn X Y U V := by
  choose R fr K h using p
  let inst : ∀ j k, Fintype (R j k) := fr
  let S := Σ j, Σ k, R j k
  let L (j k : J) (z : S) := if z.1 = j then
    if z.2.1 = k then K z.1 z.2.1 z.2.2 else 0 else 0
  have reduce (j k : J) {T : Type} [AddCommMonoid T] (f : Matrix O I ℂ → T) (f0 : f 0 = 0) :
      ∑ z, f (L j k z) = ∑ r, f (K j k r) := by
    rw [Fintype.sum_sigma,Fintype.sum_eq_single j]
    · rw [Fintype.sum_sigma,Fintype.sum_eq_single k]
      · simp [L]
      intro l hl
      simp [L,hl,f0]
    intro l hl
    simp [L,hl,f0]
  have g (j k : J) : ∑ z, (L j k z)ᴴ * L j k z = D j k :=
    (reduce j k (fun M => Mᴴ * M) (by simp)).trans (h j k).1
  have m (j k : J) (Z : Matrix I I ℂ) :
      ∑ z, L j k z * Z * (L j k z)ᴴ = ∑ r, K j k r * Z * (K j k r)ᴴ :=
    reduce j k (fun M => M * Z * Mᴴ) (by simp)
  apply labels_iff.mp
  refine ⟨⟨J,S,fun j => (∑ i, a i)⁻¹ * a j,fun j => (∑ i, b i)⁻¹ * b j,L,
    fun j => mul_pos (inv_pos.mpr sa) (ha j),fun j => mul_pos (inv_pos.mpr sb) (hb j),
    ?_,?_,?_,?_,?_⟩⟩
  · rw [← Finset.mul_sum,inv_mul_cancel₀ sa.ne']
  · rw [← Finset.mul_sum,inv_mul_cancel₀ sb.ne']
  · simpa only [g] using tp
  · intro k
    simp only [m,fun j k => (h j k).2.1,mul_smul,← Finset.smul_sum,x]
  · intro k
    simp only [m,fun j k => (h j k).2.2,mul_smul,← Finset.smul_sum,y]

end FlagSplice
