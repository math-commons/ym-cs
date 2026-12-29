import LevelWeightedRaw
import LevelWeightedConvert
/-!
# Changing chart on a single link with no spatial loss
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology ContDiff
namespace YMCS.Level.PureGuard
namespace Weighted
open YMCS.Torus YMCS.Torus.Vacuum Slice
open Cells Schur.Estimate YMCS.LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series YMCS.Degrees YMCS.RootCount
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
variable {l : ℕ+} {M : Shape} {m H : ℝ} {t δ C : ℝ}
    {s : Scale l m H} {G : RootIndex l M → HighSeries l M}
variable {V : Field M} {U : Field (fine l M)} {τ β : ℝ}
    {F : Space2 l M → ℝ} {W : Form F}
    {L : Origin l M → HighSeries l M} {D : Site (fine l M) → HighSeries l M}
variable {ε J : ℝ} {n : ℕ}
open YMCS.HighForm.Series YMCS.MeanSeries YMCS.SpatialCost YMCS.RowSubstitution WilsonFree
open Slice.Continuation
variable {α B z r ρ : ℝ}
open ScoreRows ScoreRows.Propagation Assembly YMCS.SeriesGradient YMCS.ClassicalTail
variable {η y h : ℝ} {R : Dens (fine l M)} {hr : 0 ≤ r}
variable {T : Axis → AbsoluteComposition.Series Axis}
variable {N : Type} [PseudoMetricSpace N] [Finite N] {J₁ : Type}
  (p : J₁ → N) (x : N) (Z : Axis → AbsoluteComposition.Series J₁)
  (f : ∀ i, cost (w p hr {x}) (Z i) ≤ 1) (q : Change y ρ T)
include f q
lemma at_site (i : Axis) : cost (w p hr {x}) (subst (T i) Z) ≤ 1 :=
  (controls p hr {x} (fun _ => x) (T i) Z (fun _ => by simp) f).2.trans
    (by simpa using q.cost i)

theorem read_site (v : Value (J₁ →₀ ℕ)) (u : Axis → ℝ)
    (t : ∀ k, evaluate v (Z k) = (u k:ℂ)) :
    (∀ j, |y⁻¹ * Angular.test (ρ • u) j| ≤ 1) ∧
    (∀ j, evaluate v (subst (T j) Z) = Complex.ofReal (y⁻¹ * Angular.test (ρ • u) j)) ∧
    curve (Angular.test (ρ • u)) 1 = Angular.put (ρ • u) := by
  have h (k) : |u k| ≤ 1 := by
    have a := (contract v (Z k)).trans ((boundNorm _ _).trans (f k))
    change ‖evaluate v (Z k)‖ ≤ 1 at a
    rw [t,Complex.norm_real,Real.norm_eq_abs] at a
    exact a
  have e (k) : evaluate v (subst (T k) Z) = Complex.ofReal (y⁻¹ * Angular.test (ρ • u) k) := by
    rw [AbsoluteComposition.eval p hr {x} (fun _ => x) (T k) Z (fun _ => by simp) f v
      (unitPoint u h) (fun i => by rw [unitPoint,Occurrence.point]; exact t i)]
    exact q.eval u h k
  refine ⟨?_,e,q.back u h⟩
  intro k
  have a := (contract v _).trans ((boundNorm _ _).trans (at_site p x Z f q k))
  change ‖evaluate v (subst (T k) Z)‖ ≤ 1 at a
  rw [e,Complex.norm_real,Real.norm_eq_abs] at a
  exact a

#print axioms read_site

end Weighted

end YMCS.Level.PureGuard
