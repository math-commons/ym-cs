import CurlSampleMatch

open Finset
open scoped ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.Frequency
noncomputable section
open Cells Schur.Window YMCS.FourierMinimum
variable {l : ℕ+} {M : Shape} {β τ : ℝ} {C : Schur.Cov (fine l M)}
variable (x : Site (fine l M)) (i j a : Axis) (p : Mode (fine l M)) (q : Mode M)

variable {s T : ℝ}

theorem from_remainders (hs : 0 < s) (hT : 0 < T) (ht : 0 < τ) :
    ∃ r D : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 < D ∧
      ∀ l : ℕ+, 2 ≤ l.val → RemainderTest l τ s T → Estimate l τ r D := by
  choose r B h m w using fun b : (Axis × Axis) × Axis × Axis =>
    SampleTriple.line_uniform b.1.1 b.1.2 hs hT ht b.2.1 b.2.2
  obtain ⟨b,_,hr⟩ := exists_min_image univ r univ_nonempty
  obtain ⟨d,_,hB⟩ := exists_max_image univ B univ_nonempty
  obtain ⟨a,g,z⟩ := SampleTriple.zero_mass
  obtain ⟨c,p,t⟩ := Datum.separated τ ht.le
  have hb := h b
  refine ⟨min (min (min (min s a) c) (r b)) 1,B d,by positivity,min_le_right _ _,m d,?_⟩
  intro l hl rem N β C o x i j
  have e := Schur.Orbit.advance o hl
  have pos := (Schur.history (e.history ht)).2.1
  refine ⟨regularFaces l τ C x i j,fun u => regular_extension x i j u pos,?_⟩
  intro u v k
  obtain ⟨n,F,A,_,G,y⟩ := e.formula_all
  let X : Mode N → Datum := fun q => ⟨N,q,k,n,F,A,G⟩
  choose W matchW using rem o x i j k
  refine ⟨fun q => (W q).line τ (X q) i j u v,?_,?_⟩
  · intro q f hf
    have hh := (le_min_iff.mp (le_min_iff.mp hf).1).2.trans (hr ((i,j),u,v) (mem_univ _))
    have l₀ := w ((i,j),u,v) (W q,X q) f hh
    exact ⟨l₀.1,l₀.2.trans (hB _ (mem_univ _))⟩
  intro a₀ f along e₀ q
  obtain ⟨m₀,_⟩ := le_min_iff.mp (le_min_iff.mp e₀).1
  obtain ⟨m₁,m₂⟩ := le_min_iff.mp m₀
  obtain ⟨m₃,m₄⟩ := le_min_iff.mp m₁
  exact SampleTriple.line_match i j (X q) x (W q) along pos y
    (t (X q) f m₂) (z (X q) along m₄) (matchW q along m₃) u v

end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.Frequency
