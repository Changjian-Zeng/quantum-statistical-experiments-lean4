import OrbitCeiling

noncomputable section
namespace LieMemory
open Matrix Module
open scoped Matrix.Norms.L2Operator
variable {d : ℕ} {V : Submodule ℝ (Space d)} {Y : Space d}

def edgeAxis (s : Fin d → ℝ) : Space d := diagonal (fun i => (s i : ℂ))

def edgeGap (s : Fin d → ℝ) (e : Edge d) := s e.val.1 - s e.val.2

theorem edge_action_entry (s : Fin d → ℝ) (M : Space d) (e : Edge d) :
    action (edgeAxis s) M e.val.1 e.val.2 =
      Complex.I * (edgeGap s e : ℂ) * M e.val.1 e.val.2 := by
  simp only [action,LinearMap.coe_mk,AddHom.coe_mk,edgeAxis,Matrix.smul_apply,
    smul_eq_mul,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,
    edgeGap,Complex.ofReal_sub]
  ring

theorem edge_filter_entry (s : Fin d → ℝ) (M : Space d) (j e : Edge d) :
    ((edgeGap s j)^2 • M + action (edgeAxis s) (action (edgeAxis s) M)) e.val.1 e.val.2 =
      (↑((edgeGap s j)^2 - (edgeGap s e)^2) : ℂ) * M e.val.1 e.val.2 := by
  rw [Matrix.add_apply,Matrix.smul_apply,Complex.real_smul,edge_action_entry,
    edge_action_entry,Complex.ofReal_sub,sub_mul,Complex.ofReal_pow]
  rw [← mul_assoc (Complex.I * _), ← sq, mul_pow,Complex.I_sq,neg_one_mul,
    neg_mul,Complex.ofReal_pow,sub_eq_add_neg]

theorem edge_filter (s : Fin d → ℝ)
    (hs : ∀ M ∈ V, action (edgeAxis s) M ∈ V) (hy : Y ∈ V)
    (hinj : Function.Injective (fun e : Edge d => (edgeGap s e)^2))
    (e : Edge d) (hne : Y e.val.1 e.val.2 ≠ 0) (T : Finset (Edge d)) (he : e ∉ T) :
    ∃ M ∈ V, M e.val.1 e.val.2 ≠ 0 ∧ ∀ i ∈ T, M i.val.1 i.val.2 = 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨Y,hy,hne,by simp⟩
  | @insert j T hj ih =>
    rw [Finset.mem_insert,not_or] at he
    obtain ⟨ne,hn⟩ := he
    obtain ⟨M,hm,hm',hT⟩ := ih hn
    refine ⟨_, V.add_mem (V.smul_mem ((edgeGap s j)^2) hm) (hs _ (hs _ hm)),?_,?_⟩
    · rw [edge_filter_entry]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (hinj.ne (Ne.symm ne)))) hm'
    · intro i hi
      rw [edge_filter_entry]
      rcases Finset.mem_insert.mp hi with rfl | h
      · rw [sub_self,Complex.ofReal_zero,zero_mul]
      · rw [hT i h,mul_zero]

theorem edge_scale (x : ℝ) (hx : x ≠ 0) (z y : ℂ) (hy : y ≠ 0) :
    (z/y).re • y + ((z/y).im/x) • (Complex.I * (x : ℂ) * y) = z := by
  rw [Complex.real_smul,Complex.real_smul,← mul_assoc,← add_mul]
  have he : (↑((z/y).im/x) : ℂ) * (Complex.I * (x : ℂ)) = ((z/y).im : ℂ) * Complex.I := by
    rw [Complex.ofReal_div]
    have h : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    field_simp
  rw [he,Complex.re_add_im,div_mul_cancel₀ _ hy]

theorem edge_surjective (s : Fin d → ℝ)
    (hs : ∀ M ∈ V, action (edgeAxis s) M ∈ V) (hy : Y ∈ V)
    (hne : ∀ e : Edge d, edgeGap s e ≠ 0)
    (hinj : Function.Injective (fun e : Edge d => (edgeGap s e)^2))
    (hall : ∀ e : Edge d, Y e.val.1 e.val.2 ≠ 0) :
    Function.Surjective (edge_read V) := by
  classical
  intro z
  have one (e : Edge d) : ∃ m : V, edge_read V m e = z e ∧
      ∀ j : Edge d, j ≠ e → edge_read V m j = 0 := by
    obtain ⟨M,hm,hm',hT⟩ := edge_filter s hs hy hinj e (hall e)
      (Finset.univ.erase e) (Finset.notMem_erase _ _)
    let w := z e / M e.val.1 e.val.2
    refine ⟨⟨_, V.add_mem (V.smul_mem w.re hm)
      (V.smul_mem (w.im / edgeGap s e) (hs _ hm))⟩,?_,?_⟩
    · rw [edge_read_apply]
      dsimp only
      rw [Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,edge_action_entry]
      exact edge_scale _ (hne e) _ _ hm'
    · intro j hj
      have zero := hT j (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)
      rw [edge_read_apply]
      dsimp only
      rw [Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,edge_action_entry,zero,
        mul_zero,smul_zero,smul_zero,add_zero]
  choose m hm using one
  refine ⟨∑ e, m e,?_⟩
  funext e
  rw [map_sum,Finset.sum_apply,Finset.sum_eq_single e]
  · exact (hm e).1
  · exact fun j _ hj => (hm j).2 e hj.symm
  · simp

theorem edge_peak (s : Fin d → ℝ) (cl : ClosedUnderAction V)
    (hz : diagonal (fun i => (s i : ℂ)) ∈ V) (hy : Y ∈ V)
    (hne : ∀ e : Edge d, s e.val.1 - s e.val.2 ≠ 0)
    (hinj : Function.Injective (fun e : Edge d => (s e.val.1 - s e.val.2)^2))
    (hall : ∀ e : Edge d, Y e.val.1 e.val.2 ≠ 0) : d*(d-1) ≤ peak V := by
  let Z := edgeAxis s
  have hZ : Z ∈ V := hz
  have st : ∀ M ∈ orbit V Z, action Z M ∈ orbit V Z := by
    rintro _ ⟨M,hm,rfl⟩
    exact ⟨_,cl _ hZ _ hm,rfl⟩
  have hY : action Z Y ∈ orbit V Z := ⟨Y,hy,rfl⟩
  have all (e : Edge d) : action Z Y e.val.1 e.val.2 ≠ 0 := by
    rw [edge_action_entry]
    exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (hne e))) (hall e)
  have sur := edge_surjective s st hY hne hinj all
  rw [← edge_dim d]
  exact (LinearMap.finrank_le_finrank_of_surjective sur).trans (degree_le hZ)

end LieMemory
