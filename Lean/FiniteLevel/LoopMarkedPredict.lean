import LoopMarkedPlanBill
/-!
# Leading central coefficients come from the actual common tangent models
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
open ScoreRows.Propagation.Assembly
open YMCS.Marked.XJ.Match.Compatible.LocalLift (SingleChart)
open LatticePaths
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open Stable
variable {l : ℕ+} {M N : Shape} {β₀ β τ t b ε δ ξ Z μ₁ H₁ : ℝ}
    {m H R K : ℝ} {s₀ s : Scale l m H}
    {σ : ℝ} {hσ : 0 ≤ σ} {k : ℤ}
    {A : Field (fine l M) → ℝ} {B : Branch l M β τ A}
    {i : ℕ} {G : Dens (fine l M)} {E : Branch l M β τ (candidate i t β A G)}
    {J : Field M → ℂ} {U : (Field N → ℂ) → Field M → ℂ}
    {w₁ B₀ : ℝ}
    (C : Contour N)
    (π₁ : Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i M β J U)

abbrev Predictions (C : Contour N) :=
  ColourPath.Path C.word.length → Fin C.word.length → Series (Fin C.word.length)

namespace Plan

def Leads : ∀ {i M β J U},
    Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i M β J U →
      Boxes C M t b → Predictions C → Prop
  | _,_,_,_,_, .start _,V,X => V = ColourPath.cells t b C ∧ X = 0
  | _,_,_,_,_, .next (M := M) (E := E) (ε := ε) old _ _ _ _ read,V,X =>
    ∃ (V₀ : Boxes C (fine l M) t b) (X₀ : Predictions C), Leads old V₀ X₀ ∧
      ∃ (stage : Stage M (fine l M) t b read.D) (W : CoreForm E t 0)
        (L : Fin C.word.length → Model l M ε δ),
        stage.field = stationField E read.P t ∧
        V = stage.pull ∘ V₀ ∧
        (∀ j, Chart.Fits W (V₀ j) (L j)) ∧
        X = (fun j a => X₀ j a + perSlot L (ColourPath.left j) (ColourPath.right j) a)

variable (hb : 0 < b) (z : SingleChart t) (ht : 0 < t)
    (h : 2 ≤ l.val) (g : 0 ≤ w₁) (d : 0 < δ)

include hb z ht h g d in
theorem predict (p : 0 < β)
    {V : Boxes C M t b} {T K₁ : Book C M}
    (trail : π₁.Trail C w₁ V T K₁) :
    ∃ X : Predictions C, π₁.Leads C V X ∧
      ∀ j a, ‖incident (K₁ j) a - X j a‖ ≤ totalBill s δ β₀ w₁ β := by
  induction π₁ with
  | start adm =>
    obtain ⟨rfl,_,rfl⟩ := trail
    refine ⟨0,⟨rfl,rfl⟩,fun j a => ?_⟩
    rw [Pi.zero_apply,incident_zero,Pi.zero_apply,Pi.zero_apply,sub_zero,norm_zero,totalBill]
    exact div_nonneg (mul_nonneg zero_le_two (unit_nn p g d)) p.le
  | @next j M β ε A G B E J U W past he sq _ move read ih =>
    obtain ⟨V₀,T₀,K₀,v,stage,W₁,L,Y,f,fits,bills,rfl,rfl,rfl⟩ := trail
    have p₀ : 0 < β := (div_pos_iff_of_pos_right (by positivity : (0:ℝ) < l.val)).mp p
    obtain ⟨X,x,a⟩ := ih p₀ v
    refine ⟨_,⟨V₀,X,x,stage,W₁,L,f,rfl,fits,rfl⟩,?_⟩
    intro j i
    rw [roll hb stage z ht,add_sub_add_comm]
    exact ((norm_add_le _ _).trans (add_le_add (a j i) ((bills j).small i))).trans
      (past.paid p₀ g d h sq)

#print axioms Leads
#print axioms predict
end Plan
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
