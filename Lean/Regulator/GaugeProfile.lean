import JointProfile
import GaugeDifferential
import ProfileNorm
/-! The two ends of the gauge transformation are within one fine
step. The bounds keep all marks attached to the tested directions. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
noncomputable section
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Cells Schur.Window Schur.Window.Density Assembly
namespace Mixed
variable {N : Shape} {β τ : ℝ} {F : Field N → ℝ} {C : Schur.Cov N}

open Metric
variable {l : ℕ+} {M : Shape} {A : Field (fine l M) → ℝ}
    {D : Schur.Cov (fine l M)} (B : Branch l M β τ A)
variable {p : ℕ} {ρ δ K : ℝ}
open YMCS.Stationary YMCS.HighForm.Series Germ
open Assembly.Moving

namespace Susceptibility
open YMCS.Stationary.Reduced

open YMCS.Variation Assembly.Smoothing.MatrixData
variable (old : Solved τ (fine l M) β D A) (ht : 0 < τ)
open Continuation
open Real
variable {b r : ℝ} {e : Site M × Axis} {T : Series (Letter l M)}
variable {I J : Type} {m : I → Shape} {U V W Z : ∀ i, Set (Scaled l (m i))}
    {u v w z : ∀ i, JointPoint l (m i)}
open Infinitesimal Assembly.Smoothing
variable {Q : ∀ i, Site (fine l (m i)) → Axis → ℝ}
    {f g h : ∀ i, Vars (fine l (m i))}

structure OnSites (U : ∀ i, Set (Scaled l (m i)))
    (Q : ∀ i, Site (fine l (m i)) → Axis → ℝ) : Prop where
  hit : ∀ i, (U i).Nonempty
  est : ∀ (J : Type) (k : J → I) (x : ∀ j, Site (fine l (m (k j)))) (c : J → Axis),
    Tight (fun j => insert (scaledSite l (x j)) (U (k j))) (fun j => Q (k j) (x j) (c j))

lemma OnSites.pull (a : OnSites U Q) (k : J → I) :
    OnSites (fun j => U (k j)) (fun j => Q (k j)) :=
  ⟨fun j => a.hit (k j),fun T y => a.est T (k ∘ y)⟩

lemma OnFine.middle_est (a : OnFine U f) (e : ∀ i, AngleSlot (fine l (m i))) :
    Tight (fun i => insert (siteOf l (m i) (e i)) (U i))
      (fun i => ‖middle (e i).1 (f i)‖) := by
  apply Tight.pi
  intro k
  apply (a.est I id (fun i => ((e i).1,(k i).2))).abs.dom
  intro i
  change |if (k i).1 = 1 then f i ((e i).1,(k i).2) else 0| ≤ |f i _|
  split
  · exact le_rfl
  · exact abs_zero.trans_le (abs_nonneg _)

lemma OnSites.tail_est (a : OnSites U Q) (e : ∀ i, AngleSlot (fine l (m i))) (c : I → Axis) :
    Tight (fun i => insert (siteOf l (m i) (e i)) (U i))
      (fun i => Q i (Torus.step (e i).1.1 (e i).1.2) (c i)) := by
  have b := a.est I id (fun i => Torus.step (e i).1.1 (e i).1.2) c
  exact b.move (R := 1/l.val) (fun i => by
    rw [dist_comm]; exact unit_step (e i).1.1 (e i).1.2)

lemma OnSites.ends_est (a : OnSites U Q) (e : ∀ i, AngleSlot (fine l (m i))) :
    Tight (fun i => insert (siteOf l (m i) (e i)) (U i))
      (fun i => ‖ends (Q i) (e i).1‖) := by
  apply Tight.pi
  intro k
  have b := a.est I id (fun i => (e i).1.1) (fun i => (k i).2)
  apply (b.abs.add (a.tail_est e (fun i => (k i).2)).abs).dom
  intro i
  simp only [ends,id_eq]
  split_ifs <;> simp
  positivity

lemma OnSites.grad (a : OnSites U Q) : OnFine U (fun i => Infinitesimal.gradient (Q i)) := by
  refine ⟨a.hit,?_⟩
  intro J k e
  exact (a.est J k (fun j => (e j).1.1) (fun j => (e j).2)).sub
    ((a.pull k).tail_est e (fun j => (e j).2))

theorem OnSites.first (a : OnSites U Q) (b : OnFine V f) :
    OnFine (fun i => V i ∪ U i) (fun i => D₁ (generator (Q i)) 0 (f i)) := by
  refine ⟨fun i => (b.hit i).mono Set.subset_union_left,?_⟩
  intro J k e
  have s := ((b.pull k).middle_est e).touch ((a.pull k).ends_est e)
  exact (s.scale price₁).dom (fun j => first_bound (e j) _ _)

theorem OnSites.second (a : OnSites U Q) (b : OnFine V f) (c : OnFine W g) :
    OnFine (fun i => V i ∪ (W i ∪ U i)) (fun i => D₂ (generator (Q i)) 0 (f i) (g i)) := by
  refine ⟨fun i => (b.hit i).mono Set.subset_union_left,?_⟩
  intro J k e
  have s := ((b.pull k).middle_est e).touch
    (((c.pull k).middle_est e).touch ((a.pull k).ends_est e))
  exact (s.scale price₂).dom (fun j => second_bound (e j) _ _ _)

end Susceptibility

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
