import SignedFiveStartGrid
import SignedFiveCooling
/-! Compare a fixed fraction of the initial radius with the actual core radius at any fixed scale. -/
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


open Torus.Vacuum.Forest Torus.Vacuum.Slice
open Torus.Vacuum.Colour YMCS.LatticePaths Torus.Schur.Estimate
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {o : ℕ+} {v ρ t : ℝ} {R d : ℕ}
variable {x y z : Site N} {U V : Field N} {W : Field M}

variable {H : Comparison.Test N} {Y : Site N → Comparison.Test N}
variable {E : Finset (Site N)} {B : ℝ}

variable {A : Site M → Comparison.Test M} {D : Finset (Site M)}
variable {g : Comparison.Test M} {i : Site M}

open MarkFlow
variable {q : Mesh 1} {s K c τ : ℝ} {j n w : ℕ}
variable {T : Field (Cells.fine o M) → ℂ} {z₀ : ℂ} {P : Cut o M}

open Torus.Bridge
variable {f : Site N → Probe} {S : Finset (Site N)}

lemma radius_room (p : 1 ≤ B) {v : ℝ} (a : 1 ≤ v) (b : v ≤ B) :
    (1/4:ℝ) * MarkFlow.radius (v*B) ≤ MarkFlow.radius B := by
  have g : 0 < B := zero_lt_one.trans_le p
  have h : 0 < v := zero_lt_one.trans_le a
  have u : Real.log (v*B) ≤ 2*Real.log B := by
    rw [Real.log_mul h.ne' g.ne',two_mul]
    exact add_le_add_left (Real.log_le_log h b) _
  have e := pow_le_pow_left₀ (Real.log_nonneg (one_le_mul_of_one_le_of_one_le a p)) u 2
  rw [MarkFlow.radius,MarkFlow.radius,← mul_div_assoc,div_le_div_iff₀ (by positivity) g]
  calc
    _ ≤ Real.log B^2 * B := mul_le_mul_of_nonneg_right (by linarith only [e]) g.le
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left g.le a) (sq_nonneg _)

lemma radius_at_scale (L : Period) (o : ℕ+) (u : c ≤ 1/4) :
    ∀ᶠ q in approach thermalNode L, fractionCut q c ≤ MarkFlow.radius (cooling o q) := by
  have a : (1:ℝ) ≤ o.val := by exact_mod_cast o.pos
  filter_upwards [(cool_limit (L:=L) o).eventually (eventually_ge_atTop (o.val:ℝ))] with q b
  refine (mul_le_mul_of_nonneg_right u (MarkFlow.radius_nn (beta_pos q))).trans ?_
  rw [← cooling_eq o q]
  exact radius_room (a.trans b) a b

end YMCS.Marked.Shell.LocalPhase
end
