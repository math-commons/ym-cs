import SparseDifference
import SharedAction
import LayerStep
/-!
Every actual history admits an absolute series representative on a disk
depending on the depth but not on the periods, coupling or branch.
Uses only the local germ in each step, not a fixed tree representative.
-/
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

open Continuation
variable {l : ℕ+} {t r K y : ℝ}

def Representative (hr : 0 ≤ r) (l : ℕ+) (τ : ℝ) (m : ℕ) (K y : ℝ) : Prop :=
  ∀ {M : Shape} {β : ℝ} {C : Schur.Cov M} {F : Field M → ℝ},
    Inputs.Stage l τ m M β C F → ∃ P, Proxy hr K y β F P

lemma first (l : ℕ+) (τ : ℝ) (hr : 0 ≤ r) :
    ∃ K y, 0 ≤ K ∧ 0 < y ∧ Representative hr l τ 0 K y := by
  obtain ⟨w,u⟩ := Continuation.initial l τ hr
  refine ⟨_,_,w.cost,w.analytic,?_⟩
  intro M β C F s
  cases s with
  | start M hb => exact ⟨_,(u M β hb).disk,EventuallyEq.rfl⟩

lemma grow {m : ℕ} (hl : 2 ≤ l.val) (ht : 0 < τ) (hr : 0 < r) (pt : 0 < t) (a : t ≤ 1/2)
    (sol : SolvesProxy l τ hr.le t)
    (hk : 0 ≤ K) (hy : 0 < y) (ind : Representative hr.le l τ m K y) :
    ∃ D z, 0 ≤ D ∧ 0 < z ∧ Representative hr.le l τ (m+1) D z := by
  obtain ⟨ρ,o,_,le⟩ := ScoreRows.sizes l
  obtain ⟨b,f,bw,T,c⟩ := cap_recipe o hy
  let L := mismatchPrice l (r+r) ρ
  have nn : 0 ≤ L := by unfold L mismatchPrice; positivity
  have price := fee_pos l hr ht hk nn
  obtain ⟨v,pv,solve⟩ := sol _ _ f price
  let σ := min v 1
  have ps : 0 < σ := lt_min pv one_pos
  have charge : 0 ≤ groupedCost l r (pointPrice l τ K L) := by
    unfold groupedCost pointPrice; positivity
  have width : 0 < σ*(b/4)*t := by positivity
  refine ⟨_,_,charge,width,?_⟩
  intro M β C F s
  cases s with
  | @step M β C F _ h B _ =>
    obtain ⟨P,i⟩ := ind h
    have old := Inputs.solved h
    have hb := (Schur.history (tower_properties (data old).2.1).1).1
    obtain ⟨E,u,bound⟩ := assembly c o le hr ht hk hb hl hy f bw i.disk
    obtain ⟨X,x⟩ := solve old B i.germ E u.value bound σ ps (min_le_left _ _)
    exact ⟨_,output_proxy i.germ u x ps (min_le_right _ _) pt a width⟩

theorem finite (hl : 2 ≤ l.val) (ht : 0 < τ) :
    ∃ r, ∃ hr : 0 < r, ∀ m, ∃ K y, 0 ≤ K ∧ 0 < y ∧ Representative hr.le l τ m K y := by
  obtain ⟨r,t,hr,pt,a,sol⟩ := proxy_solvers l ht
  refine ⟨_,hr,?_⟩
  intro m
  induction m with
  | zero => exact first _ _ _
  | succ m ih =>
    obtain ⟨K,y,hk,hy,ind⟩ := ih
    exact grow hl ht hr pt a (sol r hr le_rfl) hk hy ind

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
