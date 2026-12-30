import WSignalSupply
/-!
# A single auxiliary Gram chain realizes any finite family of oriented physical bonds
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable
open scoped Matrix.Norms.L2Operator
open Matrix NormedSpace

open ScoreRows.Propagation.Assembly
open YMCS.Marked.XJ.Match.Compatible.LocalLift (SingleChart)
open LatticePaths
variable {l : ℕ+} {M N : Shape} {β₀ β τ t b ε δ ξ Z μ₁ H₁ : ℝ}
    {m H R K : ℝ} {s₀ s : Scale l m H}
    {σ : ℝ} {hσ : 0 ≤ σ} {k : ℤ}
    {A : Field (fine l M) → ℝ} {B : Branch l M β τ A}
    {i : ℕ} {G : Dens (fine l M)} {E : Branch l M β τ (candidate i t β A G)}
    {J : Field M → ℂ} {U : (Field N → ℂ) → Field M → ℂ}
    {w₁ B₀ : ℝ}
    {n : ℕ} (C : Panel.Family N n)
    (π₁ : Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i M β J U)


namespace Signal
open YMCS.Curvature.Block
open scoped RealInnerProductSpace

lemma ensemble (p : 0 < δ) (u : 0 < β₀) (hb : 0 ≤ b) (supply : Supply π₁) :
    Packed C π₁ := by
  induction π₁ with
  | start => exact ⟨1,[],rfl⟩
  | @next i M β ε A G B E J U W past he sq h mv rd ih =>
    obtain ⟨Z₀⟩ := mv.returns.forms 0 (by simpa)
    have old : Supply past := by
      intro x v
      obtain ⟨g,A,y⟩ := supply x v
      obtain ⟨_,_,_,A,_,_,_,_,r⟩ := y
      exact ⟨g,A,r⟩
    have each (j : Fin n) : ∃ (V : Chart (fine l M) t b) (L : Model l M ε δ),
        V.value = (C.linear t b j).value ∘ past.back ∧ Chart.Fits Z₀ V L := by
      obtain ⟨_,_,y⟩ := supply (C.x j) (C.dir j)
      obtain ⟨V,Z,L,_,_,e,k,_,_⟩ := y
      rw [PairSum.whitening Z₀ Z]
      exact ⟨V 0,L 0,e 0,k 0⟩
    choose V L eq fit using each
    obtain ⟨a,R,r⟩ := ih old
    obtain ⟨b,h,g⟩ := enlarge_to s p u
      (fun i => ∑ j, Real.exp (σ * PairSum.distance (Panel.sites C past) i j) *
        |PairSum.gram L i j|) a
    exact ⟨b,PairSum.gram L :: R,V,Z₀,L,R,rfl,eq,fit,g,enlarge C past R r h⟩

theorem all_realized (p : 0 < δ) (u : 0 < β₀) (hb : 0 ≤ b) (supply : Supply π₁) :
    ∃ R, PairSum.Realized C π₁ R := by
  obtain ⟨a,A,r⟩ := ensemble C π₁ p u hb supply
  obtain ⟨R,h⟩ := PairSum.index_list A (r.content C π₁).1
  exact ⟨R,a,by rw [h];exact r⟩

#print axioms ensemble
#print axioms all_realized
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
