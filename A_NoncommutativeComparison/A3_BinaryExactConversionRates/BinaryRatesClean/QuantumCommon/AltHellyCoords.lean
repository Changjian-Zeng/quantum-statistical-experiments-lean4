import QuantumCommon.AltDomain

noncomputable section
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder

/-- One plus the number of free real coordinates left by the two row constraints. -/
def altDim (I G : Type) [Fintype I] [Fintype G] : ℕ :=
  (Fintype.card I ^ 2 - 1) * (Fintype.card G ^ 2 - 1) + 1

/-- The ordered pairs except for one diagonal entry. -/
def reducedPairs {I : Type} (i : I) := {p : I × I // ¬ p = (i,i)}

instance reducedPairsFintype {I : Type} [Fintype I] [DecidableEq I] (i : I) :
    Fintype (reducedPairs i) := by unfold reducedPairs; infer_instance

theorem reducedPairs_card {I : Type} [Fintype I] [DecidableEq I] (i : I) :
    Fintype.card (reducedPairs i) = Fintype.card I ^ 2 - 1 := by
  unfold reducedPairs
  rw [Fintype.card_subtype_compl]
  simp [sq]

/-- One real number per ordered pair recovers a Hermitian matrix on every
    transpose-invariant set of entries. -/
def reducedChoi {I G : Type} (i : I) (j : G) :
    Sq (I × G) →ₗ[ℝ] ((reducedPairs i × reducedPairs j) → ℝ) where
  toFun C p :=
    let z := C (p.1.val.1,p.2.val.1) (p.1.val.2,p.2.val.2)
    z.re + z.im
  map_add' C D := by
    funext p
    simp
    ring
  map_smul' t C := by
    funext p
    simp [mul_add]

theorem reducedChoi_entry {I G : Type} {C D : Sq (I × G)} (hc : C.IsHermitian)
    (hd : D.IsHermitian) {i a b : I} {j k l : G} (h : reducedChoi i j C = reducedChoi i j D)
    (ha : (a,b) ≠ (i,i)) (hk : (k,l) ≠ (j,j)) :
    C (a,k) (b,l) = D (a,k) (b,l) := by
  have hb : (b,a) ≠ (i,i) := fun e => ha (congrArg Prod.swap e)
  have hl : (l,k) ≠ (j,j) := fun e => hk (congrArg Prod.swap e)
  have h₁ := congrFun h (⟨(a,b),ha⟩,⟨(k,l),hk⟩)
  have h₂ := congrFun h (⟨(b,a),hb⟩,⟨(l,k),hl⟩)
  simp only [reducedChoi, LinearMap.coe_mk, AddHom.coe_mk] at h₁ h₂
  rw [← hc.apply (b,l) (a,k), ← hd.apply (b,l) (a,k)] at h₂
  simp only [Complex.star_def, Complex.conj_re, Complex.conj_im] at h₂
  apply Complex.ext <;> linarith

/-- A total and all terms but one determine the missing term. -/
theorem omitted_term_eq {I : Type} [Fintype I] (i : I) {f g : I → ℂ}
    (hs : ∑ a, f a = ∑ a, g a) (h : ∀ a, a ≠ i → f a = g a) : f i = g i := by
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add _ g (Finset.mem_univ i)] at hs
  have he : ∑ a ∈ Finset.univ.erase i, f a = ∑ a ∈ Finset.univ.erase i, g a :=
    Finset.sum_congr rfl fun a ha => h a (Finset.mem_erase.mp ha).1
  rw [he] at hs
  exact add_left_cancel hs

end QuantumCommon
