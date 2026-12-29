import LevelWeightedAlphabet
/-!
# An analytic displaced chart under the weighted root estimate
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
variable (b : Bound s W) (c : Small s.η U)
variable {η : ℝ} (g : ChartSize s.ρ η) (e : Small η V)
  (p : 0 ≤ z) (k : z ≤ s.limit)
include b c g e p k
theorem fit_pair (j : Both l M) :
    cost (w (markAt l M) s.disk.data.pos.le {sourceSite l M j}) (dataBoth W s U V z j) ≤ 1 := by
  cases j with
  | inl j =>
    have h := combine_fits s.recipe
      ((fixed_fits s.window c (markAt l M) s.disk.data.pos.le).expand (by norm_num))
      (((priced_all b p).expand (s.scaled k)).expand (by norm_num))
    exact (h j.1 j.2).trans (by norm_num)
  | inr j =>
    rw [dataBoth,Sum.elim_inr,constantInput,atomCost]
    have t := scale_ok g e j.1 j.2
    simpa [w] using t.trans (by norm_num : (1/2:ℝ) ≤ 1)

theorem values_pair (u : Slot l M → ℝ) (h : ∀ i, |u i| ≤ 1) :
    (∀ j, |values W s U V z u j| ≤ 1) ∧
    (∀ j, evaluate (unitPoint u h) (dataBoth W s U V z j) = ↑(values W s U V z u j)) ∧
    linksOf (angles (innerSite l M) s.ρ (values W s U V z u)) = shifted W U (s.σ*z) u ∧
    linksOf (angles (outerSite l M) s.ρ (values W s U V z u)) = V := by
  have t := reads b p ((s.scaled k).trans (by norm_num)) u h
  have q := fixed_reads s.window c (unitPoint u h)
  have f := combine_reads s.recipe
    ((fixed_fits s.window c (markAt l M) s.disk.data.pos.le).expand (by norm_num))
    (((priced_all b p).expand (s.scaled k)).expand (by norm_num)) q t
  have j := fixed_reads g e (unitPoint u h)
  refine ⟨?_,?_,?_,?_⟩
  · rintro (i|i)
    · exact f.1 i.1 i.2
    · exact j.1 i.1 i.2
  · rintro (i|i)
    · exact f.2 i.1 i.2
    · exact j.2 i.1 i.2
  · exact (result_eq s.recipe q.1 t.1).trans (moving_eq W s.window c z u)
  · exact funext (fixed_eq g e)


#print axioms fit_pair
#print axioms values_pair

end Weighted

end YMCS.Level.PureGuard
