import QuantumCommon.AltHellyGridBase

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}

/-- A single nonempty subgrid with at most the reduced dimension plus one
    entries attains the same optimal threshold as the original grid.
    Every selected parameter has an eigenvector common to all subgrid optimizers. -/
theorem altGridShift_reduction (hx : (X 0).PosSemidef) (hy : (Y 0).PosSemidef)
    (u : WinFace X) (v : WinFace Y) (hn : (altDomain u v).Nonempty)
    (c : ℝ) (T : Finset ℚ) (ht : T.Nonempty) :
    ∃ (r : ℝ) (S : Finset ℚ), S ⊆ T ∧ S.Nonempty ∧ S.card ≤ altDim u.W v.W ∧
      (∀ t, (∃ C, AltGridShift u v c T t C) ↔ t ≤ r) ∧
      (∀ t, (∃ C, AltGridShift u v c S t C) ↔ t ≤ r) ∧
      ∀ z ∈ S, ∃ e : AltSphere u.W, ∀ C, AltGridShift u v c S r C →
        altMatrix u v c z C *ᵥ e.val = r • e.val := by
  classical
  let M (z : T) := altMatrix u v c z.val
  let : Nonempty T := ht.to_subtype
  obtain ⟨r,P,hp,hcard,⟨C,hC,h0⟩,hs,he⟩ := altDomain_active_shifts u v M hn
    (fun z => altMatrix_continuous u v c z.val)
    (fun _ => continuous_of_discreteTopology)
    (fun z A B a b _ _ hab => altMatrix_affine u v c z.val A B a b hab)
    (fun A hA z => altMatrix_hermitian hx hy ((altDomain_iff u v A c).mp hA) z.val)
  let S := P.image (fun z : T => z.val)
  have hst : S ⊆ T := by
    intro z hz
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hz
    exact a.property
  have hmem (z : T) (hz : z ∈ P) : z.val ∈ S := Finset.mem_image_of_mem _ hz
  have small (t : ℝ) : (∃ A, AltGridShift u v c S t A) ↔ t ≤ r := by
    constructor
    · rintro ⟨A,hA,h⟩
      exact (hs t).mp ⟨A,hA,fun z hz => h _ (hmem z hz)⟩
    · intro h
      obtain ⟨A,hA,h'⟩ := (hs t).mpr h
      refine ⟨A,hA,fun z hz => ?_⟩
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
      exact h' a ha
  refine ⟨r,S,hst,hp.image _,Finset.card_image_le.trans hcard,?_,small,?_⟩
  · intro t
    constructor
    · rintro ⟨A,hA,h⟩
      exact (small t).mp ⟨A,hA,fun z hz => h z (hst hz)⟩
    · intro h
      refine ⟨C,hC,fun z hz => ?_⟩
      have hm := altMatrix_hermitian hx hy ((altDomain_iff u v C c).mp hC) z
      exact (altSphere_psd_sub_iff hm t).mpr fun x =>
        h.trans ((altSphere_psd_sub_iff hm r).mp (h0 ⟨z,hz⟩) x)
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨e,he'⟩ := he a ha
    exact ⟨e,fun A hA => he' A hA.1 (fun b hb => hA.2 _ (hmem b hb))⟩

end QuantumCommon
