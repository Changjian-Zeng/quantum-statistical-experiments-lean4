import NcDim
import NobDegMul

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing
open scoped Kronecker

variable {m g : ℕ} {D I O E : Type} [DecidableEq D]

theorem degree_embed (S : Finset (Fin m)) (A : Sq (↥S → D)) (y x : Fin m → D) :
    slotEmbed S A y x = A (y ∘ Subtype.val) (x ∘ Subtype.val) *
      ∏ i ∈ Sᶜ, if y i = x i then (1:ℂ) else 0 := by
  unfold slotEmbed
  rw [Matrix.of_apply]
  by_cases h : ∀ j ∉ S, y j = x j
  · rw [ite_eq_left h,prod_eq_one (fun j hj => ite_eq_left (h j (mem_compl.mp hj))),mul_one]
    rfl
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨j,hj,he⟩ := h
    rw [prod_eq_zero (mem_compl.mpr hj) (ite_eq_right he),mul_zero]

theorem degree_slots (S : Finset (Fin m)) (A : Sq (Fin m → D)) :
    SlotsOn S A ↔ ∃ B : Sq (↥S → D), A = slotEmbed S B := by
  constructor
  · rintro ⟨B,hB⟩
    exact ⟨B,Matrix.ext fun y x => (hB y x).trans (degree_embed S B y x).symm⟩
  · rintro ⟨B,rfl⟩
    exact ⟨B,degree_embed S B⟩

theorem degree_space (D : Type) [DecidableEq D] (m g : ℕ) :
    degreeSpace D m g = DimLow m D g := by
  unfold degreeSpace
  congr 1
  ext K
  simp only [Set.mem_ofPred_eq,degree_slots]

def SideDegree (g : ℕ) (K : Matrix (Space m D O) (Space m D I) ℂ) : Prop :=
  ∀ o : O, slotDegree g (K.submatrix (fun x => (x,o)) id)

theorem side_degree_iff (K : Matrix (Space m D O) (Space m D I) ℂ) :
    SideDegree g K ↔ ∀ o i, DimBody K o i ∈ DimLow m D g := by
  rw [← degree_space]
  rfl

variable [Fintype D] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype E] [DecidableEq E]

theorem degree_side (Φ : CPMap (Space m D I) (Space m D O)) :
    KrausDegree g Φ ↔ ∀ k, SideDegree g (Φ.kraus k) := by
  simp only [KrausDegree,side_degree_iff]

theorem degree_tape (Φ : CPMap (Space m D I) (Fin m → D)) :
    KrausDegree g (TapeUnit Φ) ↔ krausDegree g Φ := by
  rw [degree_side]
  exact ⟨fun h k => h k (),fun h k _ => h k⟩

theorem degree_env (V : Matrix (Space m D O × E) (Space m D I) ℂ) (hv : Vᴴ * V = 1)
    (h : ∀ e, SideDegree g (V.submatrix (fun x => (x,e)) id)) :
    KrausDegree g (CPTPMap.ofIsometry V hv).toCPMap := by
  rw [degree_side]
  exact fun k => h ((Fintype.equivFin E).symm k)

end NoncommutingTargetRates
