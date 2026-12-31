import ParityProfileObservable
/-!
# Testing a fixed positive separation on arbitrarily fine finite grids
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

open Cluster Carry.Linked
variable (S : LadderScheme l τ 1) (r : Rule S.setup) (hL : 0 < L)
    {P : Cluster.Controls} {v m : ℕ+} {j u w b : ℕ} {a : ℝ}


namespace Profile

def charge (r : Rule S.setup) (P : Controls) (g L : ℝ) (v : ℕ+) (u b : ℕ) :=
  Grid.price S r P g (distance L (fraction (separationIndex v l u))) +
    bound l (coefficient r g) b

def witnessed (g : ℝ) (v : ℕ+) (P : Controls) (u w b : ℕ) (R : ℝ) :=
  ∃ (A : Aligned S r hL g v P u w) (t : A.Path) (q : t.Readings) (c : t.Expansions),
    A.measuredBand t q c b ≤ R

variable {S r hL} {hg : 0 < g} {R : ℝ}

lemma finite_margin (hl : 2 ≤ l.val) (hg : 0 < g) (small : L*g/4 ≤ 1)
    (e : ∃ᶠ w in atTop, witnessed S r hL g v P u w b R) :
    curve hL hg v l u ≤ R + charge S r P g L v u b := by
  have a := (scaled_limit (separationIndex v l u) hg hL).comp (fine_mesh hl)
  refine le_of_tendsto_of_tendsto_of_frequently a tendsto_const_nhds ?_
  refine e.mono ?_
  rintro w ⟨A,t,q,c,x⟩
  have h := (abs_le.mp (A.sampled_error t q c hg small b)).2
  exact (sub_le_iff_le_add'.mp h).trans (add_le_add x le_rfl)

theorem fixed_signal (hl : 2 ≤ l.val) (hg : 0 < g) (small : L*g/4 ≤ 1)
    (e : ∃ᶠ w in atTop, witnessed S r hL g v P u w b R)
    (m : R + charge S r P g L v u b < 0) :
    Signal hg (geom (separationIndex v l u) hL) := by
  have h := (finite_margin hl hg small e).trans_lt m
  exact signal_of_negative hg _ (neg_of_mul_neg_right h (pow_pos (geom _ hL).distance_pos 5).le)

#print axioms finite_margin
#print axioms fixed_signal
end Profile
end YMCS.Torus.ParityClover.Grid
end
