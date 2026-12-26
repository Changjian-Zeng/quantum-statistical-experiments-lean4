import QuantumCommon.AltPath
import QuantumCommon.AltHellyEigen

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m K : ℕ} {c : ℝ}


def AltLevel (u : WinFace X) (v : WinFace Y) (c t : ℝ) (C : Sq (u.W × v.W)) : Prop :=
  C ∈ altDomain u v ∧ ∀ s : AltInterval, (altLine u v c s C - t • (1 : Sq u.W)).PosSemidef

def AltBest (u : WinFace X) (v : WinFace Y) (c r : ℝ) : Prop :=
  ∀ t : ℝ, (∃ C, AltLevel u v c t C) ↔ t ≤ r

theorem altBest_active (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : WinFace X) (v : WinFace Y) (hc : 0 < c) :
    ∃ (r : ℝ) (T : Finset AltInterval), T.Nonempty ∧ T.card ≤ altDim u.W v.W ∧
      AltBest u v c r ∧
      (∀ t : ℝ, (∃ C ∈ altDomain u v, ∀ z ∈ T,
        (altLine u v c z C - t • (1 : Sq u.W)).PosSemidef) ↔ t ≤ r) ∧
      ∀ z ∈ T, ∃ e : AltSphere u.W, ∀ C ∈ altDomain u v,
        (∀ s ∈ T, (altLine u v c s C - r • (1 : Sq u.W)).PosSemidef) →
          altLine u v c z C *ᵥ e.val = r • e.val := by
  let : Nonempty AltInterval := ⟨⟨0,by constructor <;> norm_num⟩⟩
  obtain ⟨r,T,hT,hcard,⟨C,hC,hp⟩,ht,he⟩ := altDomain_active_shifts u v (altLine u v c)
    (altDomain_nonempty hx hy u v)
    (fun z => altPath_at u v c z.val)
    (fun D => (altPath_continuous u v hc D).comp continuous_subtype_val)
    (fun z A B a b _ _ h => altPath_line u v c z.val A B a b h)
    (fun _ h z => altPath_hermitian u v c z.val h)
  refine ⟨r,T,hT,hcard,fun t => ⟨?_,?_⟩,ht,he⟩
  · rintro ⟨D,hD,h⟩
    exact (ht t).mp ⟨D,hD,fun s _ => h s⟩
  · intro h
    refine ⟨C,hC,fun s => ?_⟩
    have ha := altPath_hermitian u v c s.val hC
    exact (altSphere_psd_sub_iff ha t).mpr fun e =>
      h.trans ((altSphere_psd_sub_iff ha r).mp (hp s) e)

theorem altBest_iff (hx : (X 0).PosSemidef) (hy : (Y 0).PosSemidef)
    {u : WinFace X} {v : WinFace Y} (hc : 1 ≤ c) {r : ℝ} (h : AltBest u v c r) :
    (∃ Ψ, WinMeets u v Ψ c) ↔ 0 ≤ r := by
  rw [altPath_iff hx hy u v hc,← h 0]
  simp only [AltLevel,zero_smul,sub_zero]

theorem altBest_exists (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : WinFace X) (v : WinFace Y) (hc : 0 < c) :
    ∃! r : ℝ, AltBest u v c r := by
  obtain ⟨r,_,_,_,hr,_⟩ := altBest_active hx hy u v hc
  exact ⟨r,hr,fun s hs => le_antisymm ((hr s).mp ((hs s).mpr le_rfl))
    ((hs r).mp ((hr r).mpr le_rfl))⟩

end QuantumCommon
