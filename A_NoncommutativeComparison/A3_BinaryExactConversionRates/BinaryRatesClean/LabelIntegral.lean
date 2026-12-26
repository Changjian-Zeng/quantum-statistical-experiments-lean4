import MenuSubtype
import DiskLocal

noncomputable section
namespace SphereCalculus
open JointGrid ExteriorPowers Matrix MeasureTheory SphereMoments

variable {L : Type}

def labelForm (W : Packet L) (y : L → ℝ) (l : L) (z : W.D → ℂ) :=
  Real.exp (y l) * inverseForm (W.val l) z

def labelEnergy (W : Packet L) (y : L → ℝ) (k : (Unit → ℂ) → L)
    (P : W.D → Polynomial ℂ) :=
  ∫ w, labelForm W y (k w) (vecAt P (w ())) ∂directions Unit

theorem label_form_cont (W : Packet L) (y : L → ℝ) (l : L) :
    Continuous (labelForm W y l) := by
  unfold labelForm inverseForm mulVec dotProduct
  fun_prop

theorem label_vec_cont (W : Packet L) (y : L → ℝ) (P : W.D → Polynomial ℂ) (l : L) :
    Continuous (fun w : Unit → ℂ => labelForm W y l (vecAt P (w ()))) :=
  (label_form_cont W y l).comp ((vec_cont P).comp (continuous_apply ()))

variable [Fintype L]

theorem label_int (W : Packet L) (y : L → ℝ) (k : (Unit → ℂ) → L)
    (mk : ∀ l, MeasurableSet {w | k w = l}) (P : W.D → Polynomial ℂ) :
    Integrable (fun w => labelForm W y (k w) (vecAt P (w ()))) (directions Unit) :=
  menu_integrable (label_vec_cont W y P) k (Set.toFinite _) mk

variable [Nonempty L]

def labelMin (W : Packet L) (y : L → ℝ) (z : W.D → ℂ) :=
  Finset.univ.inf' Finset.univ_nonempty (fun l => labelForm W y l z)

theorem label_cont (W : Packet L) (y : L → ℝ) : Continuous (labelMin W y) :=
  Continuous.finset_inf'_apply (f := labelForm W y) Finset.univ_nonempty
    (fun l _ => label_form_cont W y l)

theorem label_bound (W : Packet L) (y : L → ℝ) (k : (Unit → ℂ) → L)
    (mk : ∀ l, MeasurableSet {w | k w = l}) (P : W.D → Polynomial ℂ) :
    diskEnergy (labelMin W y) P ≤ labelEnergy W y k P := by
  have b : Continuous (fun w : Unit → ℂ => labelMin W y (vecAt P (w ()))) :=
    (label_cont W y).comp ((vec_cont P).comp (continuous_apply ()))
  exact integral_mono (shell_int fun _ _ => b.continuousAt) (label_int W y k mk P)
    fun w => Finset.inf'_le _ (Finset.mem_univ (k w))

theorem label_select (W : Packet L) (y : L → ℝ) (P : W.D → Polynomial ℂ) :
    ∃ k : (Unit → ℂ) → L, (∀ l, MeasurableSet {w | k w = l}) ∧
      labelEnergy W y k P = diskEnergy (labelMin W y) P := by
  obtain ⟨k,mk,s⟩ := menu_selector _ (label_vec_cont W y P) Finset.univ Finset.univ_nonempty
  exact ⟨k,mk, integral_congr_ae (Filter.Eventually.of_forall fun w => (s w).2)⟩

end SphereCalculus

#print axioms SphereCalculus.labelForm
#print axioms SphereCalculus.labelEnergy
#print axioms SphereCalculus.label_form_cont
#print axioms SphereCalculus.label_vec_cont
#print axioms SphereCalculus.label_int
#print axioms SphereCalculus.labelMin
#print axioms SphereCalculus.label_cont
#print axioms SphereCalculus.label_bound
#print axioms SphereCalculus.label_select
