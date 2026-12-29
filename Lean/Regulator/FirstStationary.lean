import PhysicalGauge

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution WilsonFree

open YMCS.Degrees

open YMCS.RootCount
variable {m H : ℝ} (s : Scale l m H)
open MeasureTheory
open YMCS.Vertices YMCS.OutputRow YMCS.PatchLaw
variable (G : RootIndex l M → HighSeries l M)
variable {P : Parameters} {C : ℝ}
variable (μ : Measure Colour.Triple) [μ.IsAddHaarMeasure]
    {τ : ℝ} {V : Field M} {U : Field (fine l M)}
    (W : Form (bare l M τ energy V U)) {β : ℝ} {k : ℤ}

open YMCS.Conditioned
open YMCS.RootSplit
variable [LinearOrder (Free l M)]


abbrev UnitWilson (l : ℕ+) (M : Shape) (τ : ℝ) :=
  Branch l M 1 τ (fun Z => 1 * energy Z)

/-- Fix a single center map and high Hessians before varying the
inverse coupling. The input neighborhood is still local to the torus. -/
structure FirstChart (s : Scale l m H) (τ : ℝ) (B : UnitWilson l M τ) (q : ℝ) : Prop where
  pos : 0 < q
  critical : ContDiffAt ℝ ω (selected B) 0
  unique : ∀ᶠ p in 𝓝 (0:Space M × Space2 l M),
    score (testCost l M 1 τ (fun U => 1 * energy U)) p = 0 ↔ selected B p.1 = p.2
  range : ∃ d, 0 < d ∧ Basin B d ∧ ∀ V, Small q V → Small d (B.center V)
  pairs : Paired B q
  local_form : ∀ V, Small q V → OnTree l M (B.center V) ∧
    ∃ W : Form (bare l M τ energy V (B.center V)), Controls m H W ∧
      ∀ β k, ∃ G, Represents s W β k (allowed s) G

theorem first_chart (l : ℕ+) (hl : 2 ≤ l.val) {τ : ℝ} (ht : 0 < τ) :
    ∃ m H, ∃ s : Scale l m H, ∀ M, ∃ (B : UnitWilson l M τ) (q : ℝ), FirstChart s τ B q := by
  obtain ⟨m,H,s,_,h⟩ := first_interaction l hl ht
  obtain ⟨η,g⟩ := chart_size s.recipe.pos
  refine ⟨m,H,s,fun N => ?_⟩
  obtain ⟨B,q,p,b,f⟩ := h N 1 one_pos
  obtain ⟨o,r,z,_⟩ := data (Solved.start (τ := τ) (fine l N) one_pos)
  obtain ⟨d,e,a⟩ := obtain_pair (strict_pair B r o ht z)
  obtain ⟨u,w,y⟩ := obtain_ball ((center_tends B).eventually (near_small e))
  obtain ⟨j,t⟩ := stationary_branch B r o ht z
  let Q := min (min q η) u
  have red {Y : Field N} (l : Small Q Y) := small_mono l
    ((min_le_left _ _).trans (min_le_left _ _))
  refine ⟨B,Q,lt_min (lt_min p g.e) w,j,t,⟨d,e,a,fun V hV =>
    y V (small_mono hV (min_le_right _ _))⟩,fun V k hV hk => b.1.1 V k (red hV) (red hk),?_⟩
  intro V hV
  obtain ⟨W,v,_⟩ := f V (red hV)
  refine ⟨(b.1.2.2.1 V (red hV)).1,W,v,fun β k => ?_⟩
  exact high_interaction s W β k v
    (small_mono (b.2 V (red hV)) (half_lt_self s.window.e).le) g
    (small_mono hV ((min_le_left _ _).trans (min_le_right _ _))) (allowed_pos s).le le_rfl


end
end YMCS.Torus.Vacuum.Slice
