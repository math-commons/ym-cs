import LevelWeightedSite
/-!
# An incoming angular chart for all independent modes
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
structure Patch (s : Scale l m H) (W : Form F) (U : Field (fine l M)) (b : ℝ) where
  map : AngleSlot (fine l M) → HighSeries l M
  coords : (Slot l M → ℝ) → Space (fine l M)
  bound : ∀ i, cost (w (markAt l M) s.disk.data.pos.le {fineMark (fine l M) i}) (map i) ≤ 1
  small : ∀ u, (∀ j, |u j| ≤ 1) → ‖coords u‖ ≤ b
  eval : ∀ u, ∀ f : ∀ j, |u j| ≤ 1, ∀ i, evaluate (unitPoint u f) (map i) =
    ↑(divide b (coords u) i)
  trueAt : ∀ u, (∀ j, |u j| ≤ 1) → lift (coords u) = shifted W U (scaleHigh s) u


theorem patch {T : Axis → AbsoluteComposition.Series Axis}
    (d : Raw s W U) (g : Change h s.ρ T) (p : 0 < h) :
    Nonempty (Patch s W U h) := by
  let v := fun u e => s.ρ⁻¹ • d.coords u e
  let f := fun e i => d.map (e,i)
  have eq (u) e : s.ρ • v u e = d.coords u e := smul_inv_smul₀ s.recipe.pos.ne' _
  have a (u) (k : ∀ j, |u j| ≤ 1) (e : Site (fine l M) × Axis) :=
    read_site (markAt l M) (locate e.1) (f e) (fun i => d.bound (e,i)) g (unitPoint u k)
      (v u e) (fun i => d.eval u k (e,i))
  refine ⟨⟨fun i => subst (T i.2) (f i.1),
    fun u e => Angular.test (s.ρ • v u e),
    fun i => at_site (markAt l M) (locate i.1.1) (f i.1) (fun j => d.bound (i.1,j)) g i.2,
    ?_,fun u k i => (a u k i.1).2.1 i.2,?_⟩⟩
  · intro u k
    refine (pi_norm_le_iff_of_nonneg p.le).mpr fun i =>
      (pi_norm_le_iff_of_nonneg p.le).mpr fun j => ?_
    have b := (a u k i).1 j
    rw [abs_mul,abs_inv,abs_of_pos p,inv_mul_le_iff₀ p,mul_one] at b
    exact b
  · intro u k
    rw [← d.trueAt u k]
    funext e
    have w := (a u k e).2.2
    exact w.trans (congrArg Angular.put (eq u e))

#print axioms patch

end Weighted

end YMCS.Level.PureGuard
