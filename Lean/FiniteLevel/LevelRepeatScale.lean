import LevelRepeatInside
/-!
# One angular expansion scale for a fixed plan and row radius
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Repeat
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {l : ℕ+} {M : Shape} {β h δ t ε K J : ℝ} {k : ℕ} {P : Plan l 1}
  {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
  {G : Dens (fine l M)} {F : Dens M}
  {i : ℕ} {B : Branch l M β 1 A} {E : Branch l M β 1 (candidate i P.t β A G)}
  {V : Field M} {U : Field (fine l M)} {m H : ℝ}
open Weighted
variable {I : Laws (fine l M)} {a b d ρ θ D₀ : ℝ} {ht : 0 < t} {γ : Grid D₀ θ k l.val}
open YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open Real
structure Scheme (P : Plan l 1) (t h : ℝ) where
  m : ℝ
  s : Scale l m m
  d : ℝ
  small : 0 < d
  chart : ChartSize s.ρ d
  T : Axis → AbsoluteComposition.Series Axis
  transform : Change h s.ρ T
  pure : s.r ≤ P.s
  row : s.r ≤ t
  roots : ∀ {M : Shape} {β : ℝ} {A : Field (fine l M) → ℝ}
    {E : Branch l M β 1 A}, Kinetic E P.m P.H P.q (P.s/4) P.fee →
    ∀ V, Small P.q V → ∀ Z : Form (Slice.bare l M 1 (normalizedAction β A) V (E.center V)),
      Bound s Z

theorem scheme (P : Plan l 1) (ht₀ : 0 < t) (h : ℝ) : Nonempty (Scheme P t h) := by
  have c := P.core
  have rate : 0 < P.s/4 := div_pos c.rate (by norm_num)
  obtain ⟨α,L,o,g,roots⟩ := choose_root l c.lower c.upper rate (abs_nonneg P.fee)
  obtain ⟨a,p,v⟩ := convert_small h
  obtain ⟨m,s,r,w,f⟩ := Weighted.scale l o g (lt_min c.rate ht₀) p
  obtain ⟨d,k⟩ := chart_size s.recipe.pos
  obtain ⟨T,b⟩ := v _ s.recipe.pos w
  obtain ⟨r₁,r₂⟩ := le_min_iff.mp r
  refine ⟨⟨m,s,d,k.e,k,T,b,r₁,r₂,?_⟩⟩
  intro M β A E j V x Z
  exact f (roots (positive_moment j) V x Z)

#print axioms scheme

end Repeat

end YMCS.Level.PureGuard
