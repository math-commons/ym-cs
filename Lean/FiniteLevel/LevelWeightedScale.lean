import LevelWeightedDecay
/-!
# Uniform small angle radius and spatial rate for repeated transfers
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Weighted
open YMCS.Torus YMCS.Torus.Vacuum Slice
open Cells Schur.Estimate YMCS.LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series YMCS.Degrees YMCS.RootCount
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
variable {l : ℕ+} {M : Shape} {m H : ℝ} {t δ C : ℝ}
    {s : Scale l m H} {G : RootIndex l M → HighSeries l M} {q : ℕ}
variable {V : Field M} {U : Field (fine l M)} {τ β : ℝ}
    {F : Space2 l M → ℝ} {W : Form F}
    {L : Origin l M → HighSeries l M} {D : Site (fine l M) → HighSeries l M}
variable {ε J : ℝ} {n : ℕ}
open YMCS.HighForm.Series YMCS.MeanSeries YMCS.SpatialCost YMCS.RowSubstitution WilsonFree
open Slice.Continuation
variable {α B z r ρ : ℝ}
theorem scale (l : ℕ+) (p : 0 < α) (b : 0 < B) (g : 0 < r) (h : 0 < ρ) :
    ∃ m, ∃ s : Scale l m m, s.r ≤ r ∧ s.ρ ≤ ρ ∧
      ∀ {M : Shape} {F : Space2 l M → ℝ} {W : Form F},
        Moment (anchor l M) (HighForm.root W.symm) α B → Bound s W := by
  obtain ⟨m,a,d,x,v⟩ := decay p b
  have ha := d.e
  have e : (0:ℝ) < l.val := by positivity
  obtain ⟨u,K,y,t,i,f⟩ := choose_disk (lt_min h (by positivity : 0 < (1/6656:ℝ) / l.val))
  obtain ⟨σ,j,q⟩ := recipe_exists t
  obtain ⟨w⟩ := q _ j le_rfl
  obtain ⟨η,o⟩ := chart_size j
  let s : Scale l m m :=
    ⟨a,d,min r (min u (a*(1/l.val))),K,y,σ,η,smaller f
      (lt_min g (lt_min f.data.pos (by positivity))) ((min_le_right _ _).trans (min_le_left _ _)),
      w,o,(min_le_right _ _).trans (min_le_right _ _),
      (mul_comm _ _).le.trans ((le_div_iff₀ e).mp (i.trans (min_le_right _ _)))⟩
  exact ⟨m,s,min_le_left _ _,i.trans (min_le_left _ _),fun h₁ => column_bound s h₁ x v⟩

#print axioms scale

end Weighted

end YMCS.Level.PureGuard
