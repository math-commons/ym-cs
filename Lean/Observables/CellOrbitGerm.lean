import CellLinkLimit

/-!
# Analytic continuation of an orbit identity from a stationary germ
-/
set_option autoImplicit false
noncomputable section
namespace YMCS.Descent.Stokes
open Torus Torus.Cells TreeQuotient Finset
open scoped Classical
variable {X : Type} [AddCommGroup X] {M : Shape} {l : ℕ+}
open Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.ScoreRows.Propagation
open Assembly.Smoothing.MatrixData
open AnalyticHistory AnalyticHistory.Powers
variable {β τ : ℝ} {F : Torus.Field (fine l M) → ℝ}
    {C : Schur.Cov (fine l M)}

open Schur.Window
variable (D : Schur.Cov M)

open YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Ward.Path Torus.Vacuum.Slice.Continuation.Combined.Axial YMCS.SpatialCost
open YMCS.Descent.First
variable {k : ℤ} {p : Setup l τ k} {y : Site M}
    {a b : Row M} {q r : ℝ} {N : Shape}

variable {γ J μ K : ℝ}

variable {B : Branch l M β τ F} {x : Site (fine l M)}

open Filter Topology SeriesGradient
open scoped ContDiff
open Torus.Vacuum.Slice.Continuation Marked.XJ.Match.Compatible
open Torus.Vacuum.Germ AbsoluteComposition AbsoluteSeries RowSubstitution
variable {T : Torus.Field (fine l M) → ℝ} {E : Branch l M β τ T}
    {U : Torus.Field M → Torus.Field (fine l M)}


abbrev AnglesAt (l : ℕ+) (M : Shape) :=
  AngleSlot (fine l M) → Series (AngleSlot M)

def MatchesNear (B : Branch l M β τ F) (t : ℝ) (G : AnglesAt l M) :=
  ∀ᶠ u in 𝓝 (0 : AngleSlot M → ℝ),
    Equivalent (B.center (expPoint t u)) (expPoint t (realRead G u))

lemma common_source {V Y Z : Torus.Field M}
    (a : Equivalent V Y) (b : Equivalent V Z) : Equivalent Y Z := by
  obtain ⟨g,rfl⟩ := a
  obtain ⟨h,rfl⟩ := b
  refine ⟨fun x => h x * (g x)⁻¹,?_⟩
  funext e
  simp [rotate,mul_assoc]

lemma on_germ (v : ClassicalEdge p B E U) :
    ∀ᶠ u in 𝓝 (0 : AngleSlot M → ℝ),
      E.center (expPoint p.t u) = B.center (expPoint p.t u) := by
  obtain ⟨_,_,_,_,_,_,w⟩ := v.move
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,core,_⟩ := w.data
  exact (exp_tends M p.t).eventually core.germ

theorem on_chart (v : ClassicalEdge p B E U) {G : AnglesAt l M}
    (g : MatchesNear B p.t G) (u : AngleSlot M → ℝ) (h : ‖u‖ ≤ p.c) :
    Equivalent (U (expPoint p.t u)) (expPoint p.t (realRead G u)) := by
  refine common_source (v.center u h) ((gauge_test _ _).mpr ?_)
  obtain ⟨d,hd,b,c⟩ := v.regular
  refine continue_real (u := fun w => detector (E.center (expPoint p.t w))
    (expPoint p.t (realRead G w))) (v := fun _ => 0) (lt_min hd zero_lt_one) ?_
    (fun _ _ => contDiffAt_const) ?_ (h.trans_lt (lt_min b (chart_small p)))
  · intro w e
    obtain ⟨e₁,e₂⟩ := lt_min_iff.mp e
    refine detector_analytic (c w e₁).1 ?_
    intro f i j
    exact (exp_at p.t (realRead G w) f i j).comp w (realRead_at G e₂)
  filter_upwards [on_germ v,g] with w e a
  rw [e]
  exact (gauge_test _ _).mp a

#print axioms common_source
#print axioms on_germ
#print axioms on_chart

end YMCS.Descent.Stokes
