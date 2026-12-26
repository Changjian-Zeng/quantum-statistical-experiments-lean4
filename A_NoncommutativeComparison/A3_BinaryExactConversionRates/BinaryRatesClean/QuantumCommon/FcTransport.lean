import QuantumCommon.FcCost

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Set Filter Topology Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1800000

variable {I G U V : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {Z : Fin 2 → Sq U}
  {p r : Fin 2 → ℝ} {s t : ℝ} {J : Finset (Fin 2)} {n k : ℕ}

theorem fcFits_pre (h : Exact Z X) (g : FcFits X Y p) : FcFits Z Y p := by
  obtain ⟨Φ,a⟩ := h
  obtain ⟨Ψ,b⟩ := g
  exact ⟨Ψ.comp Φ,fun i => by rw [CPTPMap.comp_apply,a]; exact b i⟩

theorem fcFits_post (g : FcFits X Y p) (h : Exact Y Z) : FcFits X Z p := by
  obtain ⟨Φ,a⟩ := g
  obtain ⟨Ψ,b⟩ := h
  refine ⟨Ψ.comp Φ,fun i => ?_⟩
  have he := Ψ.apply_posSemidef (show (Y i - (p i : ℂ) • Φ.apply (X i)).PosSemidef from a i)
  rw [CPTPMap.apply_sub,b,CPTPMap.apply_smul] at he
  rw [CPTPMap.comp_apply]
  exact he

theorem fcAt_transport {W : Fin 2 → Sq V} (pre : Exact X Z) (post : Exact W Y)
    (h : FcAt Z W J t) : FcAt X Y J t :=
  ⟨h.1,fcFits_post (fcFits_pre pre h.2) post⟩

theorem fcCost_transport {W : Fin 2 → Sq V} (pre : Exact X Z) (post : Exact W Y)
    (g : ∃ t, FcAt Z W J t) : fcCost X Y J ≤ fcCost Z W J := by
  have h := fcAt_transport pre post (fcLeast g).1
  exact (fcLeast ⟨_,h⟩).2 h

theorem fcAt_invariant {W : Fin 2 → Sq V} (a : Exact X Z) (b : Exact Z X)
    (c : Exact Y W) (d : Exact W Y) : FcAt X Y J t ↔ FcAt Z W J t :=
  ⟨fcAt_transport b c,fcAt_transport a d⟩

theorem fcCost_invariant {W : Fin 2 → Sq V} (a : Exact X Z) (b : Exact Z X)
    (c : Exact Y W) (d : Exact W Y) (J : Finset (Fin 2)) :
    fcCost X Y J = fcCost Z W J := by
  unfold fcCost
  exact congrArg sInf (Set.ext fun _ => fcAt_invariant a b c d)

theorem fcFits_chain (h : FcFits X Y p) (g : FcFits Y Z r)
    (hr : ∀ i, 0 ≤ r i) : FcFits X Z (fun i => p i * r i) := by
  obtain ⟨Φ,a⟩ := h
  obtain ⟨Ψ,b⟩ := g
  refine ⟨Ψ.comp Φ,fun i => ?_⟩
  have he := Ψ.apply_posSemidef (show (Y i - (p i : ℂ) • Φ.apply (X i)).PosSemidef from a i)
  rw [CPTPMap.apply_sub,CPTPMap.apply_smul] at he
  have he' := he.smul (show (0:ℂ) ≤ (r i : ℂ) by exact_mod_cast hr i)
  rw [smul_sub,smul_smul,mul_comm] at he'
  rw [CPTPMap.comp_apply,Complex.ofReal_mul]
  exact (loewnerLE_iff_le _ _).mpr ((sub_nonneg.mp (nonneg_iff_posSemidef.mpr he')).trans
    ((loewnerLE_iff_le _ _).mp (b i)))

theorem fcMass_add (J : Finset (Fin 2)) (s t : ℝ) :
    fcMass J (s+t) = fun i => fcMass J s i * fcMass J t i := by
  ext i
  by_cases hi : i ∈ J <;> simp [fcMass,hi,exp_add,mul_comm]

theorem fcAt_chain (h : FcAt X Y J s) (g : FcAt Y Z J t) : FcAt X Z J (s+t) := by
  refine ⟨add_nonneg h.1 g.1,?_⟩
  rw [fcMass_add]
  exact fcFits_chain h.2 g.2 fun i => (fcMass_pos J t i).le

theorem fcCost_triangle (h : ∃ t, FcAt X Y J t) (g : ∃ t, FcAt Y Z J t) :
    fcCost X Z J ≤ fcCost X Y J + fcCost Y Z J := by
  have he := fcAt_chain (fcLeast h).1 (fcLeast g).1
  exact (fcLeast ⟨_,he⟩).2 he

end QuantumCommon
