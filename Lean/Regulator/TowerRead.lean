import TowerBand
import UnitComplete
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
noncomputable section
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
open Forest (Tall count)
namespace Combined.Axial
open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated
namespace RegularCover

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}

variable {D' C' : ℝ} {m₀ : ℕ}

open YMCS.SignedCover.TiltDisk
variable {J : Laws M} {J' : Laws N} {s : Rect M N}


variable {P : AngleBox M p.c → ℂ} {U : Field M}

lemma one_grid (hl : 32 ≤ l.val) (ht : 0 < τ)
    (budget : FoldBudget l k p.t p.c (rateOut p.s₂) γ D K μ)
    {K' : ℝ} (q : ReadyAlong p (p.dataAt γ D) m D' C E K') (inside : Inner p m₀) :
    ∃ b V : ℝ, 0 < b ∧ 0 < V ∧ ∀ a, 0 < a → SingleGrid p γ D a V b := by
  obtain ⟨an,σ,T,W,d,L,hσ,hW,hd,w,h⟩ := usable hl ht budget q
  have i := fun F f n => coherent w q.2.1 budget hσ (F := F) f n
  let b := min (σ/16) (d/64)
  have z : 0 < b := by unfold b; positivity
  have t : 16*b ≤ σ := by linarith only [show b ≤ σ/16 from min_le_left _ _]
  have v : 64*b ≤ d := by linarith only [show b ≤ d/64 from min_le_right _ _]
  obtain ⟨V,f,x,y⟩ := ledger_radius hW z L
  have u := h.finite_cover w an i z t v f x y
  exact ⟨b,V,z,f,fun _ ha => u.common q.2.1 inside hσ f ha⟩

variable {R L : ℝ}
open YMCS.Torus.ShortTrace

def topTable (p : Setup l τ k) (Y : Laws N) (M : Shape) : ℂ :=
  if s : Rect M N then ∫ U, topCap p s Y U ∂prior M else 0

def BandRecovery (p : Setup l τ k) (γ D R L : ℝ) :=
  ∃ (E : ℝ → Table → Table) (η F₀ : ℝ), 0 < η ∧
    ∀ B : ℝ, ∃ N : Shape, ∀ F : ℝ, F₀ ≤ F → F ≤ B → ∀ n,
    (∃ Y, ReadAt p γ D N F n Y) ∧
    (∀ M, WindowSize R (8*R^3) F M → Rect M N) ∧
    ∀ Y, ReadAt p γ D N F n Y → ∀ M, confined R L F M →
      ∀ J, ReadAt p γ D M F n J →
        Adjacent (exp (-(η*F))) (removed l k F n J *
          reconstructed R F E (topTable p Y) M) 1

lemma SingleGrid.recover (h : SingleGrid p γ D R V b)
    (v : 8*R^3 ≤ V*fraction R) (r : Robust p γ D R L (4*(b*fraction R))) :
    BandRecovery p γ D R L := by
  obtain ⟨E,η,g,i⟩ := r
  obtain ⟨F₁,k⟩ := eventually_atTop.1 (i.and (eventually_gt_atTop (0:ℝ)))
  obtain ⟨F₂,t⟩ := h
  refine ⟨E,η,max F₁ F₂,g,?_⟩
  intro B
  obtain ⟨N,j⟩ := t B
  refine ⟨N,?_⟩
  intro F u z n
  obtain ⟨x,y⟩ := j F (max_le_iff.mp u).2 z n
  obtain ⟨e,f⟩ := k F (max_le_iff.mp u).1
  have w {M} (m : WindowSize R (8*R^3) F M) : WindowSize R (V*fraction R) F M :=
    ⟨m.1,m.2.trans (mul_le_mul_of_nonneg_right v (by positivity))⟩
  refine ⟨x,fun M m => (y M (w m)).1,?_⟩
  intro Y l₀
  apply e
  intro M m
  obtain ⟨s,h₀⟩ := y M (w m)
  obtain ⟨_,_,_,J,_,_,h₁,_,h₂,_⟩ := (h₀ s l₀).2
  refine ⟨J,h₁,?_⟩
  rwa [topTable,dif_pos s,mul_assoc (4:ℝ)]

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
