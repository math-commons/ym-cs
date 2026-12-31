import ParityProfileEquivalent
/-!
# The limiting finite subtotals are accessible at a nonzero sampling amplitude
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
variable {S r hL} {hg : 0 < g}

def Datum.read (d : Datum S r hL hg v P u) := d.A.measuredBand d.t d.q d.c

lemma Datum.accuracy (d : Datum S r hL hg v P u) (hl : 2 < l.val) (b : ℕ) :
    |d.read b - subtotal d.terms b| ≤
      sampling g (distance L (fraction (separationIndex v l u))) := by
  have eq : subtotal d.terms b = ∑ j, d.A.bandSum d.t d.q d.c b j :=
    sum_congr rfl (fun j _ => d.A.shells d.t d.q d.c hl hg b j)
  rw [eq]
  exact d.A.measurement_error d.t d.q d.c b

variable {D : Run S r hL hg v P} {m₀ : ℕ → ℕ} {y : Array3}

theorem Limit.measured (e : Limit D m₀ y) (hl : 2 < l.val) (b : ℕ) :
    Tendsto (fun i => (D (m₀ i)).read b) atTop (𝓝 (subtotal y b)) := by
  have d := (sep_limit L).comp ((short_separation hl.le v).comp e.unbounded)
  have t := (d.pow 2).const_mul ((g/4)^3)
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at t
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (f:=fun i => (D (m₀ i)).read b)
    (g:=fun i => subtotal (D (m₀ i)).terms b - sampling g
      (distance L (fraction (separationIndex v l (m₀ i)))))
    (h:=fun i => subtotal (D (m₀ i)).terms b + sampling g
      (distance L (fraction (separationIndex v l (m₀ i)))))
  · simpa only [sub_zero,sampling,Function.comp_apply] using (partial_limit e.read b).sub t
  · simpa only [add_zero,sampling,Function.comp_apply] using (partial_limit e.read b).add t
  · intro i
    linarith only [(abs_le.mp ((D (m₀ i)).accuracy hl b)).1]
  intro i
  linarith only [(abs_le.mp ((D (m₀ i)).accuracy hl b)).2]

#print axioms Limit.measured
end Profile
end YMCS.Torus.ParityClover.Grid
end
