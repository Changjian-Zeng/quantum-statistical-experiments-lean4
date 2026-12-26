import QuantumFlags.PhysicalReturn

noncomputable section
namespace QuantumFlags
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker
variable {J H R D : Type*} [Fintype J] [DecidableEq J] [Fintype H] [DecidableEq H]
  [Fintype R] [Fintype D]

/-- One physical channel, exact independent return, arbitrary finite pure
components. The source has ten dimensions and the target has five. -/
theorem no_pure_exact (a b : J → ℝ) (x y : J → H → ℂ) (hf : PureFlags a b x y)
    (K : R → Matrix (H × Fin 5) (SourceSpace × H) ℂ)
    (tp : ∑ r, (K r)ᴴ * K r = 1) :
    ¬ ((∑ r, K r * (sourceLeft ⊗ₖ rayState a x) * (K r)ᴴ) = rayState a x ⊗ₖ target P ∧
       (∑ r, K r * (sourceRight ⊗ₖ rayState b y) * (K r)ᴴ) = rayState b y ⊗ₖ target Q) := by
  rintro ⟨l,s⟩
  exact exclude_exact (physical_replacement a b x y hf _ _ _ _
    source_positive.1 source_positive.2 source_traces.1 source_traces.2
    target_states.2.1 target_states.2.2.2 K tp l s)

theorem pad_mass (D : Type*) [Fintype D] :
    (zeroPad D (target Q)).trace = 1 := by
  simpa only [trace, diag, Fintype.sum_sum_type, zeroPad, Finset.sum_const_zero,
    add_zero] using (show (target Q).trace = 1 from target_states.2.2.2)

/-- The second row stays fixed and the first has a small positive
difference decomposition in an arbitrary finite extension. -/
theorem no_pure_padded (a b : J → ℝ) (x y : J → H → ℂ) (hf : PureFlags a b x y)
    (U A B : Matrix (Fin 5 ⊕ D) (Fin 5 ⊕ D) ℂ)
    (hu : U.PosSemidef) (ht : U.trace = 1)
    (diff : U - zeroPad D (target P) = A - B)
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (ta : A.trace.re ≤ 10*eta) (tb : B.trace.re ≤ 10*eta)
    (K : R → Matrix (H × (Fin 5 ⊕ D)) (SourceSpace × H) ℂ)
    (tp : ∑ r, (K r)ᴴ * K r = 1) :
    ¬ ((∑ r, K r * (sourceLeft ⊗ₖ rayState a x) * (K r)ᴴ) = rayState a x ⊗ₖ U ∧
       (∑ r, K r * (sourceRight ⊗ₖ rayState b y) * (K r)ᴴ) =
         rayState b y ⊗ₖ zeroPad D (target Q)) := by
  classical
  rintro ⟨l,s⟩
  obtain ⟨S,p,q,V,hp,hq,mp,_,hv,ret⟩ := physical_replacement a b x y hf _ _ _ _
    source_positive.1 source_positive.2 source_traces.1 source_traces.2 ht (pad_mass D) K tp l s
  exact no_padded_channel p q hp hq mp U A B hu ht diff hA hB ta tb V hv ret

end QuantumFlags
