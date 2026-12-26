import QuantumCommon.ArcAttain
import QuantumCommon.ArcZero

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

variable {U V W X Y : Matrix (Fin 2) (Fin 2) ℂ}
variable {p q c s u v ℓ a b r z i j : ℝ}


def arcMax (X Y Z : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  max (arcRelative Z X) (arcRelative Z Y)

def arcCenter (X Y Z : Matrix (Fin 2) (Fin 2) ℂ) (a b L : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < L ∧ IsQuantumState Z ∧
  arcRelative Z X = L ∧ arcRelative Z Y = L ∧
  ∀ T : Matrix (Fin 2) (Fin 2) ℂ, IsQuantumState T →
    a * arcRelative T X + b * arcRelative T Y = (a+b)*(L + arcRelative T Z) ∧
    0 ≤ arcRelative T Z ∧ (arcRelative T Z ≤ 0 → T=Z)

theorem arc_center (hW : Wᴴ * W = 1)
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hc : c^2+s^2=1) (h : arcTie p q c s u v ℓ a b r) :
    arcCenter (W * spinDiag p 1 * Wᴴ) (arcRotate W c s q) (arcRotate W v u r)
      a b (bandLevel p q s a b r ℓ) := by
  obtain ⟨hs,he,hf⟩ := arc_attain hW hp hp' hq hq' hc h
  have ht := h
  obtain ⟨_,_,_,hv,_,_,ha,hb,hr,hr',_⟩ := ht
  refine ⟨ha,hb,(arc_level hp hp' hq hq' h).2.2,hs,he,hf,?_⟩
  intro T hT
  exact ⟨arc_matrix_identity hW hp hp' hq hq' hc h hT,
    arc_relative_nonneg (arc_unit_pair hW (spin_bits_unit (by linarith))) hr hr' hT⟩

theorem arc_center_loss {Z T : Matrix (Fin 2) (Fin 2) ℂ} {L : ℝ}
    (h : arcCenter X Y Z a b L) (ht : IsQuantumState T) :
    L + arcRelative T Z ≤ arcMax X Y T ∧ (arcMax X Y T ≤ L ↔ T=Z) := by
  obtain ⟨ha,hb,_,_,he,hf,h⟩ := h
  obtain ⟨hi,_,hn⟩ := h T ht
  have hm : L + arcRelative T Z ≤ arcMax X Y T := by
    apply le_of_mul_le_mul_left _ (add_pos ha hb)
    rw [← hi,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha.le)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hb.le)
  refine ⟨hm,fun hu => hn (by linarith),?_⟩
  rintro rfl
  rw [arcMax,he,hf,max_self]

def arcRadius (X Y : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  sInf {l : ℝ | ∃ T : Matrix (Fin 2) (Fin 2) ℂ, IsQuantumState T ∧ l = arcMax X Y T}

theorem arc_radius {Z : Matrix (Fin 2) (Fin 2) ℂ} {L : ℝ}
    (h : arcCenter X Y Z a b L) :
    arcRadius X Y = L ∧
    ∀ T : Matrix (Fin 2) (Fin 2) ℂ, IsQuantumState T →
      L ≤ arcMax X Y T ∧ (arcMax X Y T = L ↔ T=Z) := by
  have ht := h
  obtain ⟨_,_,_,hz,he,hf,hg⟩ := ht
  have hx : arcMax X Y Z = L := by rw [arcMax,he,hf,max_self]
  have hh (T) (hT : IsQuantumState T) : L ≤ arcMax X Y T :=
    (le_add_of_nonneg_right (hg T hT).2.1).trans (arc_center_loss h hT).1
  constructor
  · apply IsLeast.csInf_eq
    refine ⟨⟨Z,hz,hx.symm⟩,?_⟩
    rintro l ⟨T,hT,rfl⟩
    exact hh T hT
  · intro T hT
    exact ⟨hh T hT,fun e => (arc_center_loss h hT).2.mp e.le,fun h' => h' ▸ hx⟩

end QuantumCommon
