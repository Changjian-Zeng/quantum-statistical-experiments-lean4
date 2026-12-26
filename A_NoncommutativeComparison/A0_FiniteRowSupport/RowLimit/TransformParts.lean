import TransformRead

noncomputable section
namespace RowTransform
open QuantumCommon RowLists ListSpectrum RowCompare
open scoped Classical ENNReal
set_option maxHeartbeats 2500000
variable {T : Type} {X : Table T}

theorem portion_exists [Fintype T] (A B : System X) :
    ∃ p ∈ Set.Ioo (0:ℝ) 1, ∀ i, p * totalMass (A+B) i < totalMass A i := by
  let r := fun i => totalMass A i / totalMass (A+B) i
  let s : Finset ℝ := insert 1 (Finset.univ.image r)
  obtain ⟨a,ha,m⟩ := Finset.exists_min_image s id ⟨1,Finset.mem_insert_self _ _⟩
  have pos : 0 < a := by
    rcases Finset.mem_insert.mp ha with e|h
    · rw [e]; norm_num
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact div_pos (total_pos _ _) (total_pos _ _)
  have le : a ≤ 1 := m _ (Finset.mem_insert_self _ _)
  refine ⟨a/2,⟨by positivity,by linarith⟩,fun i => ?_⟩
  apply (lt_div_iff₀ (total_pos (A+B) i)).mp
  exact (half_lt_self pos).trans_le
    (m _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))))

theorem split_parts [Fintype T] (A B : System X) :
    ∃ L R : System X, ∃ p ∈ Set.Ioo (0:ℝ) 1,
      totalMass (A*L) = (fun _ => p) ∧
      totalMass (A*R+B*(L+R)) = (fun _ => 1-p) := by
  obtain ⟨p,hp,m⟩ := portion_exists A B
  let l := fun i => p / totalMass A i
  let r := fun i => (totalMass (A+B) i)⁻¹ - l i
  have hl (i : T) : 0 < l i := div_pos hp.1 (total_pos _ _)
  have hr (i : T) : 0 < r i := by
    apply sub_pos.mpr
    rw [← one_div]
    exact (div_lt_div_iff₀ (total_pos A i) (total_pos (A+B) i)).mpr (by simpa using m i)
  have el (i j : T) (e : X.row i = X.row j) : l i = l j := by
    unfold l
    rw [total_equal A i j e]
  have er (i j : T) (e : X.row i = X.row j) : r i = r j := by
    unfold r
    rw [total_equal _ i j e,el i j e]
  refine ⟨state (ray X l hl el),state (ray X r hr er),p,hp,?_,?_⟩
  · rw [total_prod,total_ray]
    exact funext fun i => mul_div_cancel₀ _ (total_pos _ i).ne'
  simp only [total_sum,total_prod,total_ray]
  funext i
  have he : totalMass A i * l i = p := mul_div_cancel₀ _ (total_pos _ i).ne'
  have hk : (totalMass A i + totalMass B i) * (l i + r i) = 1 := by
    unfold r
    rw [add_sub_cancel,← Pi.add_apply,← total_sum,mul_inv_cancel₀ (total_pos _ _).ne']
  simp only [Pi.add_apply,Pi.mul_apply]
  linarith

theorem density_eq {A : System X} {p : ℝ} (hp : 0 < p)
    (h : totalMass A = fun _ => p) : density A = state (weight X p hp) := by
  unfold density
  exact relabel_eq (Equiv.refl Unit) (fun t _ => congrFun h t)

theorem rescale (A : System X) : density A * record (rep A) = A := by
  rw [← rep_record,← mul_assoc,mul_comm (density A),inverse_density,one_mul]

theorem sum_record {A B : System X} {p : ℝ} (hp : p ∈ MixtureScale.J)
    (ha : totalMass A = fun _ => p) (hb : totalMass B = fun _ => 1-p) :
    A+B = record (blend p (rep B) (rep A)) := by
  rw [record_joint hp,← density_eq _ hb,← density_eq _ ha,rescale,rescale,add_comm]

end RowTransform

#print axioms RowTransform.portion_exists
#print axioms RowTransform.split_parts
#print axioms RowTransform.density_eq
#print axioms RowTransform.rescale
#print axioms RowTransform.sum_record
