import SignedFivePositivePair
/-! The unsigned pure marginal is the level-zero case of the same marked estimate. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
open Real
variable {i s d g a b u : ℕ} {C δ : ℝ}

variable {n w j : ℕ} {B D H E W t : ℝ} {P Q : Probe → ℕ → ℝ → Prop}
variable {M : Shape} {f : Probe} {σ : Perm} {e : Axis}

variable {ι : Type} {x : ι → Index} {u₀ : ι → Probe}

variable {q : Mesh 1} {c l : ℝ}

open MarkFlow
variable {J : Laws N} {X : Comparison.Test N}
open Torus.Vacuum.Forest Torus.Vacuum.Forest.WilsonBall

lemma gauge_exact (β : ℝ) (k : ℤ) (N : Shape) (f : Probe) :
    readout β 0 N f =
      (query N f).pure (Laws.start N β k) / (Laws.start N β k).zE := by
  let Y := Laws.start N β k
  have v : Z N β 0 = (Y.zE:ℂ) := by
    simp only [Z,zero_density,integral_complex_ofReal]
    rfl
  have p : 0 ≤ (query N f).pure Y := (event_pair _ (Laws.initial N β k)).left
  have g : 0 < Y.zE := (Laws.actual_positive _ _ _).1
  have y : (∫ U, density β 0 U * (f.f (input U):ℂ) ∂prior N) =
      ((query N f).pure Y:ℂ) := by
    simp only [zero_density,← Complex.ofReal_mul,integral_complex_ofReal]
    rfl
  rw [readout,Torus.expectation,v,y,← Complex.ofReal_div,Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg p g.le)]

lemma final_charge (k : ℤ) (q : Mesh 1) (f : Probe) (p : 0 ≤ t)
    (u : readout (beta 1 q.a) 0 q.sides f ≤ t^2) :
    eventCost (query q.sides f) (density (beta 1 q.a) k) / ‖Z q.sides (beta 1 q.a) k‖ ≤
      t*exp (logPrice q k) := by
  have b : (initLaw q k).positive := Laws.actual_positive _ _ _
  have z := norm_pos_iff.mpr (grid_nz k q)
  rw [gauge_exact _ k] at u
  have v := pure_control b (Laws.initial _ _ _) p
    ((div_le_iff₀ b.1).mp u)
  rw [logPrice,exp_log (div_pos (Laws.reference_pos b) z),← mul_div_assoc]
  exact div_le_div_of_nonneg_right v z.le

end YMCS.Marked.Shell.LocalPhase
end
