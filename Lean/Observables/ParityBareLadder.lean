import ParitySourceScheme
import ParityBarePair
import SignalSetup
import SignalStops
/-!
# Extracting the microscopic cut of a genuine signed ladder

The packet density is the physical start law on the fine grid.
No assumption about transported marks is made here.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Bare
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.Ward.Path YMCS.SpatialCost YMCS.RowSubstitution
variable {N : Shape} {β a r t b d : ℝ}

open Cells Vacuum.Comparison
open YMCS.Marked.XJ.Match.Compatible YMCS.MarkedIntegral
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
variable {l : ℕ+} {τ : ℝ} {k : ℤ} (p : Setup l τ k)

variable {M : Shape} {γ K A C ρ F : ℝ}

structure FirstCut (p : Setup l τ k) (γ K : ℝ) (M : Shape) (β : ℝ) where
  ε : ℝ
  Y : Field (fine l M) → ℝ
  P : Field (fine l M) → ℝ
  B : Branch l M β τ Y
  E : Branch l M β τ P
  U : Comparison.Window l M
  he : 0 < ε
  sq : β * ε^2 = (l.val:ℝ)
  hs : 0 ≤ heat τ ε
  cut : LayerCut p.t p.c p.b ε p.ε (rateOut p.s₂) γ K B E
    (Laws.start (fine l M) β k) U hs
  src : ExactSource p.s₂ E p.t p.c ε p.ε (Laws.start (fine l M) β k).a
  common : ExactSourceWith (Combined.Axial.Common B p.t (scaleHigh p.s₂) k 0)
    p.s₂ E p.t p.c ε p.ε (Laws.start (fine l M) β k).a
  same : p.s₂.r = p.s₁.r
  move : Move p.s₁ p.s₂ p.R p.K p.t p.c ε p.ε B E U
  action : Y = fun V => β * Torus.energy V

variable {p} {W : Laws N} {I J : Laws M} {Y : Field M → ℝ} {n : ℕ}

set_option maxHeartbeats 750000 in
theorem first_cut (h : Ladder p γ K A C ρ W n F Y I J) (g : SourcePath h) (hn : 0 < n) :
    ∃ M₁ : Shape, (∀ i, ((fine l M₁) i).val = l.val^n * (M i).val) ∧
    Nonempty (FirstCut p γ K M₁ (F * (l.val:ℝ)^n)) := by
  induction h with
  | bare => omega
  | @step j M β ε Y P I J B E U old he rad sq hs form source ad loss here ih =>
    rw [SourcePath] at g
    obtain ⟨g,common⟩ := g
    have ep : β / l.val * (l.val:ℝ)^(j+1) = β * (l.val:ℝ)^j := by
      rw [pow_succ]
      field_simp
    rw [ep]
    by_cases j0 : j = 0
    · subst j
      cases old with
      | bare =>
        rw [SourcePath] at g
        rw [pow_zero,mul_one]
        obtain ⟨base,_,rfl⟩ := g
        refine ⟨M,fun i => ?_,⟨⟨ε,Y,P,B,E,U,he,sq,hs,form.1,source.1,common,source.2.1,source.2.2,base⟩⟩⟩
        simp [fine]
    obtain ⟨M₁,t,v⟩ := ih g (by omega)
    refine ⟨M₁,fun i => ?_,v⟩
    rw [t,pow_succ,mul_assoc]
    rfl

#print axioms first_cut
end YMCS.Torus.ParityClover.Bare
end
