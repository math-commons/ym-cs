import AngleWide

/-!
# The first derivative through both coordinate changes and the tree
-/
set_option autoImplicit false
noncomputable section
namespace YMCS.Descent.Chart
open Torus Torus.Cells Finset Filter Topology
open scoped Classical ContDiff
open Torus.Vacuum Torus.Vacuum.Slice Torus.Vacuum.Germ
open Torus.Vacuum.Slice.ScoreRows.Propagation
open Assembly.Smoothing Assembly.Smoothing.MatrixData Assembly.Moving
open AnalyticHistory AnalyticHistory.Powers
open YMCS.Ward.Path YMCS.SpatialCost
open YMCS.Marked.XJ.Match.Compatible.LocalLift
open Marked.XJ.Match.Compatible
open AbsoluteComposition AbsoluteSeries RowSubstitution SeriesGradient Degrees
open Stokes First
variable {M : Shape} {l : ℕ+} {τ β r a b c Z μ δ t : ℝ}
    {F : Torus.Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    {B : Branch l M β τ F} {P : Potential l M} {S : EdgeRows l M}
open ScoreRows Torus.Vacuum.Slice.Continuation MeanSeries Evaluation
open ImplicitRows
variable {d r₀ Z₀ t₀ : ℝ} {Y : Displacement l M}

lemma fill_tangent (v : Space2 l M) :
    fderiv ℝ fill 0 v = fill v := by
  have d : HasFDerivAt fill (fderiv ℝ fill 0) ((0:ℝ) • v) := by
    rw [zero_smul]
    exact ((regular_fill _).differentiableAt (by simp)).hasFDerivAt
  have h : HasDerivAt (fun x : ℝ => fill (x • v)) (fill v) 0 := by
    simp only [fill_scale]
    exact ray_linear _
  exact (HasFDerivAt.comp_hasDerivAt (l:=fill) (l':=fderiv ℝ fill 0) 0 d
    (ray_linear v)).unique h

lemma selected_ray (s : Solved τ (fine l M) β C F) (ht : 0 < τ)
    (B : Branch l M β τ F) (u : Row M) :
    HasDerivAt (fun x : ℝ => fill (selected B (feed (x • u))))
      (fill (Slice.response B (assemble M u))) 0 := by
  obtain ⟨o,r,h,_⟩ := data s
  have j : HasFDerivAt (selected B) (Slice.response B) (feed ((0:ℝ) • u)) := by
    rw [zero_smul,feed_zero]
    exact ((stationary_branch B r o ht h).1.differentiableAt (by simp)).hasFDerivAt
  have k := HasFDerivAt.comp_hasDerivAt (l:=selected B) (l':=Slice.response B) 0 j (feed_ray u)
  have b : HasFDerivAt fill (fderiv ℝ fill 0) (selected B (feed ((0:ℝ) • u))) := by
    rw [zero_smul,feed_zero,selected_zero]
    exact ((regular_fill _).differentiableAt (by simp)).hasFDerivAt
  rw [← fill_tangent (Slice.response B _)]
  exact HasFDerivAt.comp_hasDerivAt (l:=fill) (l':=fderiv ℝ fill 0) 0 b k

lemma args_zero (B : Branch l M β τ F) (P : Potential l M) (e : Edge l M) :
    args B P e 0 = 0 := by
  funext j
  simp [args,feed_zero,selected_zero,fill_zero,triple,level,MatrixData.pairing]

def tangent (B : Branch l M β τ F) (P : Potential l M) (e : Edge l M) (u : Row M) :=
  triple (level P e.1 u) (fill (Slice.response B (assemble M u)) e)
    (level P (Torus.step e.1 e.2) u)

lemma triple_ray (s : Solved τ (fine l M) β C F) (ht : 0 < τ)
    (B : Branch l M β τ F) (P : Potential l M) (e : Edge l M) (u : Row M) :
    HasDerivAt (fun x : ℝ => args B P e (x • u)) (tangent B P e u) 0 := by
  apply hasDerivAt_pi.mpr
  intro j
  have h (v : Row M) : HasDerivAt (fun x : ℝ => MatrixData.pairing v (x • u))
      (MatrixData.pairing v u) 0 := by
    simp only [pairing_scale]
    exact ray_linear _
  simp only [args,tangent,triple,level]
  by_cases a : j.1 = 0
  · simp only [if_pos a]; exact h _
  simp only [if_neg a]
  by_cases b : j.1 = 1
  · simp only [if_pos b]
    exact hasDerivAt_pi.mp (hasDerivAt_pi.mp (selected_ray s ht B u) e) j.2
  simp only [if_neg b]
  exact h _

#print axioms fill_tangent
#print axioms selected_ray
#print axioms args_zero
#print axioms triple_ray

end YMCS.Descent.Chart
