import VacuumPairs
/-! A pair test stated entirely in terms of vacuum derivatives of the
high inverse. The value at order zero is discharged separately. -/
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

open Continuation
open YMCS.Pointwise
variable {b r U V X : ℝ} {d : Prop}
variable {R G : ℝ}

open Real

def GreenTest (d : Prop) (l : ℕ+) (τ : ℝ) :=
  ∃ r G : ℝ, 0 < r ∧ 0 ≤ G ∧
    ∀ {m : ℕ} {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {F : Field (fine l M) → ℝ},
    Inputs.Stage l τ m (fine l M) β C F → ∀ B : Branch l M β τ F,
    Solved τ M (β/l.val) (Schur.step l M τ C) B.output → Green d B r G

theorem of_green (ht : 0 < τ) (h : GreenTest d l τ) : PairJets d l τ := by
  obtain ⟨r,G,hr,hg,m⟩ := h
  obtain ⟨b,U,_,hu,t⟩ := local_data l (add_pos hr hr)
  obtain ⟨R,hR,q⟩ := first_coordinates l ht
  let V := linkPrice τ b U R
  have hv : 0 ≤ V := linkPrice_nonneg _ _ hu.le (zero_le_one.trans hR)
  let Q := max (through l r G V) 1
  have hQ : 1 ≤ Q := le_max_right _ _
  let W := linkPrice τ b U Q
  have hw : 0 ≤ W := linkPrice_nonneg _ _ hu.le (zero_le_one.trans hQ)
  have hk : 0 ≤ entryPrice l r G W :=
    add_nonneg hw (through_pos _ hr (through_pos _ hr hg hw) hw)
  refine ⟨r,_,hr,hk,?_⟩
  intro n M β D A s B ok
  have old := Inputs.solved s
  have g := m s B ok
  have g₁ : Green False B r G := fun i j => (g i j).restrict False.elim
  have k : Blocks False B (r+r) V := local_blocks B old ht t hR (q old B)
  have u (i : Slot l M) : Jets d unit (freeValue B i) Q :=
    ((next_free B old ht hr hg hv k g₁ i).mono (le_max_left _ _)).restrict (fun _ => trivial)
  exact entry_price B old ht ok hr hg hw (local_blocks B old ht t hQ u) g

theorem via_first (hl : 2 ≤ l.val) (ht : 0 < τ) (h : GreenTest False l τ) :
    Uniform l τ 3 := pair_three hl ht (of_green ht h)

theorem via_second (hl : 2 ≤ l.val) (ht : 0 < τ) (h : GreenTest True l τ) :
    Uniform l τ 3 ∧ Uniform l τ 4 :=
  ⟨pair_three hl ht (of_green ht h),pair_four hl ht (of_green ht h)⟩

end Susceptibility

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
