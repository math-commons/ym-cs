import LoopStepCanonicalFiber
/-!
# One physical integration preserves equality on the saturated patch
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

namespace Canonical
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Slice YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open Comparison Comparison.Window
open YMCS.HighForm
open Combined Combined.Axial Combined.Axial.RegularCover
open Forest.Repeated
open YMCS.AnalyticHistory YMCS.SeriesGradient Angular
open ScoreRows ScoreRows.Propagation ScoreRows.Propagation.Assembly
open ScoreRows.Propagation.Assembly.Moving

variable {l : ℕ+} {M : Shape} {β τ t c ε δ b η γ D : ℝ}
    {A A' P P' : Field (fine l M) → ℝ}
    {B : Branch l M β τ A} {B' : Branch l M β τ A'}
    {E : Branch l M β τ P} {E' : Branch l M β τ P'}
    {J J' : Laws (fine l M)} {W W' : Comparison.Window l M}
    {u : AngleSlot M → ℝ} {hs : 0 ≤ heat τ ε}

def Same (t c : ℝ) (Y Z : Laws M) : Prop :=
  ∀ V, Reenters t c V → ∀ i, Forest.component Y i V = Forest.component Z i V

theorem read (r : J.Regular) (r' : J'.Regular) (g : Same t c J J')
    (v : Continuation.Returns E W t c ε δ)
    (q : ∀ u, ‖u‖ ≤ c → W.fiber (expPoint t u) = W'.fiber (expPoint t u)) :
    Same t c (J.out W.cut hs) (J'.out W'.cut hs) := by
  rintro V ⟨_,⟨u,z,rfl⟩,g',e⟩ i
  have hu : ‖u‖ ≤ c := by simpa using z
  have p : Forest.component (J.out W.cut hs) i (expPoint t u) =
      Forest.component (J'.out W'.cut hs) i (expPoint t u) := by
    rw [component_out,component_out,W.section_eq (component_admitted r i),
      W'.section_eq (component_admitted r' i), ← q u hu]
    apply setIntegral_congr_fun (W.measurable_fiber _)
    intro x hx
    dsimp only
    rw [g _ (restore_in v hu x hx) i]
  rw [e,(component_admitted (r.step W hs) i).inv,
    (component_admitted (r'.step W' hs) i).inv] at p
  exact p

theorem step (d : LayerCut t c b ε δ η γ D B E J W hs)
    (d' : LayerCut t c b ε δ η γ D B' E' J' W' hs)
    (r : J.Regular) (r' : J'.Regular) (ht : 0 < τ) (p : 0 < c)
    (u : A =ᶠ[𝓝 1] A') (v : Same t c J J') :
    B.output =ᶠ[𝓝 1] B'.output ∧ Same t c (J.out W.cut hs) (J'.out W'.cut hs) := by
  obtain ⟨_,s⟩ := d.solved
  obtain ⟨_,s'⟩ := d'.solved
  obtain ⟨h,w⟩ := germ B B' s s' ht u
  refine ⟨w,read r r' v d.window fun _ a => ?_⟩
  exact fibers d.localAt d'.localAt d.window d'.window p (d.action.trans (u.trans d'.action.symm))
    (d.centers.trans (h.trans d'.centers.symm)) a

end Canonical

end Step

#print axioms Step.Canonical.read
#print axioms Step.Canonical.step

end YMCS.Torus.WilsonLoop.Time
