import ParityProfileHistory
/-!
# Finite phase measurements in the scaled observable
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


def sampling (g d : ℝ) := (g/4)^3*d^2

def price (r : Rule S.setup) (P : Controls) (g d : ℝ) :=
  probePrice S r P g d + sampling g d

lemma price_zero (P : Controls) (g L : ℝ) :
    Tendsto (fun m => price S r P g (distance L (fraction m))) atTop (𝓝 0) := by
  have y := ((sep_limit L).pow 2).const_mul ((g/4)^3)
  simpa only [price,sampling,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero]
    using (probe_zero (P:=P) S r g L).add y

variable {S r hL}
namespace Aligned
variable (A : Aligned S r hL g v P u w) (t : A.Path) (q : t.Readings) (c : t.Expansions)

def measuredBand (b : ℕ) :=
  (∑ i ∈ A.block b, (t.sampledMain q i + t.residual q i + t.transport q c i)) /
    distance L (fraction (separationIndex v l u))

theorem measurement_error (b : ℕ) :
    |A.measuredBand t q c b - ∑ j, A.bandSum t q c b j| ≤
      sampling g (distance L (fraction (separationIndex v l u))) := by
  have h := t.measured_partial q (A.block b)
  have d := (geom (separationIndex v l u) hL).distance_pos
  rw [measuredBand,A.band_read,← sub_div,abs_div,abs_of_pos d,div_le_iff₀ d,
    ← sum_sub_distrib]
  simp only [t.components q c,add_sub_add_right_eq_sub]
  exact h.trans_eq (by unfold running sampling; ring)

theorem sampled_error (hg : 0 < g) (small : L*g/4 ≤ 1) (b : ℕ) :
    |scaled (separationIndex v l u) (meshIndex l w) g hL - A.measuredBand t q c b| ≤
      price S r P g (distance L (fraction (separationIndex v l u))) +
        Profile.bound l (Profile.coefficient r g) b := by
  have h := A.measurement_error t q c b
  rw [abs_sub_comm] at h
  refine (abs_sub_le _ _ _).trans ((add_le_add (A.compare t q c hg small b) h).trans_eq ?_)
  unfold price Profile.bound Profile.coefficient
  ring

#print axioms measurement_error
#print axioms sampled_error
end Aligned
end YMCS.Torus.ParityClover.Grid
end
