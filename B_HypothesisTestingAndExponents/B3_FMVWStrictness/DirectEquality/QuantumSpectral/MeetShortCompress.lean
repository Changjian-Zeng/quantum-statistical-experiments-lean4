import QuantumSpectral.MeetProjectionRank

noncomputable section
namespace QuantumSpectral
open Set Matrix ZeroInterDuality
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

variable {d m n : ℕ}


variable {P Q A G D : Space d}

theorem short_test (A : Space d) {T : Space d} (pt : T.PosSemidef) :
    Trial d 1 (fun Z => expectation (A*Z*Aᴴ) T) := by
  have pa := pt.conjTranspose_mul_mul_same A
  refine ⟨_,tensor_positive pa 1,fun Z _ => ?_⟩
  change expectation (A*Z*Aᴴ) T = _
  rw [expectation,expectation,← word_mul,matTensorPow_trace,pow_one,
    Matrix.mul_assoc A Z,Matrix.mul_assoc A (Z*Aᴴ),Matrix.trace_mul_comm A]
  simp only [Matrix.mul_assoc]

theorem short_cut (pg : G.PosSemidef) (off : ¬carried P G) :
    ∃ f : Space d → ℝ, Trial d 1 f ∧ 0 < f G ∧ f P=0 := by
  unfold carried at off
  push Not at off
  obtain ⟨Z,hz,bad⟩ := off
  refine ⟨_,short_test Z PosSemidef.one,?_,?_⟩
  · rw [expectation,Matrix.mul_one]
    have v := pg.mul_mul_conjTranspose_same Z
    have t := Complex.nonneg_iff.mp v.trace_nonneg
    refine t.1.lt_of_ne (fun eq => bad ?_)
    have k := v.trace_eq_zero_iff.mp (Complex.ext eq.symm t.2.symm)
    obtain ⟨Y,rfl⟩ := gram_root pg
    have z : Z*Y*(Z*Y)ᴴ=0 := by
      rw [conjTranspose_mul]
      simp only [Matrix.mul_assoc] at k ⊢
      exact k
    rw [← Matrix.mul_assoc,self_mul_conjTranspose_eq_zero.mp z,Matrix.zero_mul]
  · simp only [hz,Matrix.zero_mul,expectation,trace_zero,Complex.zero_re]

theorem short_off (pp : P.PosSemidef) (pq : Q.PosSemidef)
    (hg : G ∈ bareRegion {P,Q}) (off : ¬carried P G) : G ≤ Q := by
  have f : ({P,Q} : Set (Space d)).Finite := (finite_singleton _).insert _
  apply (bare_singleton_iff pq hg.1).mp
  apply omit_countable f.isCompact isCompact_singleton
    (by simp [pp,pq]) (by simp [pq]) (by simp) f.sdiff.countable _ hg
  rintro Z ⟨hz,h⟩
  have e : Z = P := (mem_insert_iff.mp hz).resolve_right h
  exact e.symm ▸ short_cut hg.1 off

theorem short_compress (hg : G ∈ bareRegion {P,Q})
    (ap : A*P*Aᴴ=D) (aq : A*Q*Aᴴ=D) (pd : D.PosSemidef) :
    A*G*Aᴴ ≤ D := by
  apply (test_order (hg.1.mul_mul_conjTranspose_same A) pd).mpr
  intro T ht
  obtain ⟨⟨Z,hz⟩,b⟩ := hg.2 1 _ (short_test A ht)
  change expectation (A*G*Aᴴ) T ≤ expectation (A*Z*Aᴴ) T at b
  rcases mem_insert_iff.mp hz with rfl|z
  · rwa [ap] at b
  · rw [mem_singleton_iff.mp z,aq] at b
    exact b

theorem short_bare_iff (pp : P.PosSemidef) (pq : Q.PosSemidef)
    (ap : A*P*Aᴴ=D) (aq : A*Q*Aᴴ=D) (dp : D ≤ P)
    (fix : ∀ Z, carried P Z → carried Q Z → A*Z=Z) (G : Space d) :
    G ∈ bareRegion {P,Q} ↔ G.PosSemidef ∧ (G ≤ P ∨ G ≤ Q) := by
  constructor
  · intro hg
    refine ⟨hg.1,?_⟩
    by_cases p : carried P G
    · by_cases q : carried Q G
      · have e := fix G p q
        have t := congrArg conjTranspose e
        rw [conjTranspose_mul,hg.1.isHermitian.eq] at t
        have v := short_compress hg ap aq (ap ▸ pp.mul_mul_conjTranspose_same A)
        rw [e,t] at v
        exact Or.inl (v.trans dp)
      · rw [pair_comm] at hg
        exact Or.inl (short_off pq pp hg q)
    · exact Or.inr (short_off pp pq hg p)
  · rintro ⟨pg,l|l⟩
    · exact ⟨pg,fun _ _ hf => ⟨⟨P,by simp⟩,hf.order pg pp l⟩⟩
    · exact ⟨pg,fun _ _ hf => ⟨⟨Q,by simp⟩,hf.order pg pq l⟩⟩

end QuantumSpectral

#print axioms QuantumSpectral.short_test
#print axioms QuantumSpectral.short_cut
#print axioms QuantumSpectral.short_off
#print axioms QuantumSpectral.short_compress
#print axioms QuantumSpectral.short_bare_iff
