import ParityFirstFamily
import JetFirstCost
import ParityShadeLimit
/-!
# The direct and integrated connected terms are smaller than every inverse power
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
variable {l : ℕ+} {τ : ℝ} {g L : ℝ} {N M : Shape}

variable (S : LadderScheme l τ 1) (r : Rule S.setup) (hL : 0 < L)


variable {v : ℕ+} {m : ℝ} {u w : ℕ}

include hL in
theorem first_top (hg : 0 < g) (hl : 2 ≤ l.val) (v : ℕ+) (u : ℕ) :
    Tendsto (firstF L g v l u) atTop atTop := by
  have d : 0 < stop L g v := by unfold stop; positivity
  have t := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < l.val by exact_mod_cast (show 1 < l.val by omega))
  unfold firstF
  simp only [pow_add,← mul_assoc]
  exact t.const_mul_atTop (by positivity)

def firstBound (g : ℝ) (v : ℕ+) (m : ℝ) (u w n : ℕ) :=
  let z := running (L:=L) (separationIndex v l u) g
  let F := firstF L g v l u w
  ∀ o : First S r hL g v m u w,
    ‖o.connected‖ ≤ r.back m * (z^3 / F^(3*n+2)) ∧
    ‖o.direct‖ ≤ 2*r.D * (z^3 / F^(3*n+2)) ∧
    ‖(clusterSample (separationIndex v l u) (meshIndex l (w+1)) hL g).read - o.product‖ ≤
      firstCost r S.rate₀ m z n / F^(3*n+2)

theorem first_bound (hg : 0 < g) (hl : 2 ≤ l.val) (small : L*g/4 ≤ 1)
    (hm : 0 ≤ m) (u n : ℕ) :
    ∀ᶠ w in atTop, firstBound S r hL g v m u w n := by
  have b := bond_gain r (run_pos (separationIndex v l u) hL hg) n
  filter_upwards [(first_top hL hg hl v u).eventually b] with w e
  exact fun o => ⟨o.one_point n e,o.scalar_bound n e,
    o.product_error hm (run_small _ hL hg small) n e⟩

variable {S r hL}

theorem first_field (o : First S r hL g v m u w) :
    o.direct = (o.w.step o.d).covariance 1 ∧
    ∀ V : Field o.w.M, Reenters S.setup.t S.setup.c V →
      o.e.ψ V = (o.w.step o.d).covariance V - (o.w.step o.d).covariance 1 :=
  ⟨o.direct_eq o.start.1,o.field o.start.1⟩

#print axioms first_top
#print axioms first_bound
#print axioms first_field
end YMCS.Torus.ParityClover.Grid
end
