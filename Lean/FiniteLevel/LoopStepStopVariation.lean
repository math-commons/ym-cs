import LoopStepStopRoot
/-!
# Signed prefix variation of arbitrary rare tests at fixed terminal count
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

namespace Stop
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined
open YMCS.Torus.Vacuum.Slice.Continuation
open YMCS.Torus.Vacuum.Slice
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.ObservationGrid YMCS.Torus YMCS.Depth
open YMCS.Descent
open ScoreRows.Propagation.Assembly.Moving.Sequence (Level)
open Forest.Fold (roomier)
variable {l : ℕ+} {τ : ℝ} {k : ℤ} {p : Setup l τ k} {γ K : ℝ}

open YMCS.Torus.Cells
open Comparison Comparison.Window
open ScoreRows ScoreRows.Propagation
open ScoreRows.Propagation.Assembly ScoreRows.Propagation.Assembly.Moving
open ScoreRows.Propagation.Assembly.Moving.Sequence
open Forest (Profile)
open Retained Forest.Repeated
open YMCS.AnalyticHistory Conversion

variable {M : Shape} {n i : ℕ} {z : ℕ → Level} {u : Ledger z}
  {H : ℝ} {v : Level} {I J : Laws v.grid} {T : Profile v.grid}

open Forest.Fold (responseCost surcharge)
open Real

theorem combine {W : Laws N} {Y : Laws M} {f : Test M} {A L b : ℝ}
    (c : 0 < ‖W.trace‖) (m : 0 < W.scale Y)
    (d : f.variation Y / W.scale Y ≤ exp (A-b/2))
    (w : log (W.scale Y / ‖W.trace‖) ≤ L) :
    f.variation Y / ‖W.trace‖ ≤ exp (L+A-b/2) := by
  have o : W.scale Y / ‖W.trace‖ ≤ exp L := (Real.log_le_iff_le_exp (div_pos m c)).mp w
  rw [show L+A-b/2 = (A-b/2)+L by ring,exp_add]
  refine le_trans ?_ (mul_le_mul d o (div_pos m c).le (exp_pos _).le)
  rw [div_mul_div_cancel₀ m.ne']

theorem Receipt.gain {R : ℕ} {b D : ℝ}
    (s : Receipt p z n i H v I J)
    (m : 0 < i) (h : 1 ≤ v.coupling) (w : roomier v.grid R)
    (d : Forest.Prices p.c₀ D)
    (q : responseCost p.C₃ p.r (p.t/2) p.s₂.r / (p.t₀*v.coupling^2) ≤ 1/2)
    (o : 0 < ‖(original z k).trace‖)
    (f : Test v.grid) (r : f.rare (original z k) I b) (a : 0 ≤ b) :
    f.variation J / ‖(original z k).trace‖ ≤ exp (
      compactPrice l p.C₂ p.C₃ H z n i +
      (surcharge p.C₃ p.r (p.t/2) p.s₂.r v.grid R / v.coupling +
        responseCost p.C₃ p.r (p.t/2) p.s₂.r / (p.t₀*v.coupling^2) *
          Forest.treePrice v.grid v.coupling p.C 0 D) - b/2) := by
  obtain ⟨x,u,g⟩ := s.ball m
  have e : BallPair J v.coupling p.C p.c₀ p.t₀ := ⟨x,s.live.canonical.1,u,g⟩
  have t := (e.moments d h s.live.run (Laws.initial _ _ _) (Laws.actual_positive _ _ _)).mixture
  have y := Axial.tilted s.energy s.live.canonical.2.1 (zero_lt_one.trans_le h) p.power w f
  refine combine o (Laws.scale_pos (Laws.actual_positive _ _ _) _) ?_ s.scale
  refine Checks.gain ⟨_,_,_,_,y,t,r,?_,q,le_rfl⟩
    (Laws.initial _ _ _) (Laws.actual_positive _ _ _) s.live.run a
  exact div_nonneg (Forest.Fold.price_nn p.p₃ _ _ p.s₂.disk.data.pos)
    (mul_nonneg p.power.le (sq_nonneg _))

end Stop

end Step

#print axioms Step.Stop.combine
#print axioms Step.Stop.Receipt.gain

end YMCS.Torus.WilsonLoop.Time
