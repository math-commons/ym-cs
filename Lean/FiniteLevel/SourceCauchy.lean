import SourceEntire
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
/-!
# Cauchy estimates for arbitrary energy moments and cumulants on a subset
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

open LocalDet Near Vacuum.Forest
namespace Mirror
variable {β x y : ℝ} {P Q : Field N → ℂ} {k : ℤ}
open Torus.WilsonLoop.Time.Ribbon Layer
namespace Perturb
variable {D c r : ℝ} {u : C(ℝ,ℂ)} {S : Finset (Place N)} {z : ℂ}

open Torus.WilsonLoop.Time

def free (β : ℝ) (k : ℤ) (S : Finset (Place N)) (z : ℂ) := Complex.log (ratio β k S z)

def tilted (β : ℝ) (k : ℤ) (S : Finset (Place N)) (L : List (Layer N 2)) (z : ℂ) :=
  reading β k L S z / ratio β k S z

lemma in_disk {R : ℝ} (h : z ∈ closure (Metric.ball 0 R)) : ‖z‖ ≤ R := by
  simpa only [Metric.mem_closedBall,dist_zero_right] using Metric.closure_ball_subset_closedBall h

theorem cauchy {f : ℂ → ℂ} (dr : 0 < r) (m : ℕ)
    (a : ∀ z, ‖z‖ ≤ r → DifferentiableAt ℂ f z)
    (b : ∀ z, ‖z‖ ≤ r → ‖f z‖ ≤ c) :
    ‖iteratedDeriv m f 0‖ ≤ m.factorial * c / r^m := by
  have e : DifferentiableOn ℂ f (closure (Metric.ball 0 r)) :=
    fun z t => (a z (in_disk t)).differentiableWithinAt
  refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m dr e.diffContOnCl
    (fun z t => b z ?_)
  rw [Metric.mem_sphere,dist_zero_right] at t
  exact t.le

variable (d : EvenBox N) (b : 4 ≤ β) (p : Prices 1 D) (w : Funded N β k D c)
include d b p w

lemma right_half (h : ‖z‖ ≤ radius β c S.card) : 0 < (ratio β k S z).re := by
  have a := (Complex.abs_re_le_norm _).trans (proximity d b p w h)
  rw [Complex.sub_re,Complex.one_re] at a
  linarith [(abs_le.mp a).1]

theorem free_at (h : ‖z‖ ≤ radius β c S.card) :
    DifferentiableAt ℂ (free β k S) z :=
  (Complex.differentiableAt_log (Complex.mem_slitPlane_iff.mpr
    (Or.inl (right_half d b p w h)))).comp z (entire β k [] S z)

theorem free_bound (h : ‖z‖ ≤ radius β c S.card) :
    ‖free β k S z‖ ≤ 1/2 := by
  have a := proximity d b p w h
  have e := Complex.norm_log_one_add_half_le_self (a.trans (by norm_num))
  rw [add_sub_cancel] at e
  unfold free
  linarith only [a,e]

theorem cumulant (S : Finset (Place N)) (m : ℕ) :
    ‖iteratedDeriv m (free β k S) 0‖ ≤
      m.factorial * (1/2:ℝ) / radius β c S.card ^ m :=
  cauchy (radius_pos (by linarith) _ _) m (fun _ => free_at d b p w)
    (fun _ => free_bound d b p w)

theorem response (S : Finset (Place N)) (L : List (Layer N 2)) (m : ℕ) :
    ‖iteratedDeriv m (tilted β k S L) 0‖ ≤
      m.factorial * (2:ℝ) / radius β c S.card ^ m := by
  apply cauchy (radius_pos (by linarith) _ _) m _ (fun _ h => normalized d b p w h L)
  intro z h
  have e := separation d b p w h
  exact (entire β k L S z).div (entire β k [] S z) (norm_pos_iff.mp (by linarith only [e]))

#print axioms cauchy
#print axioms right_half
#print axioms free_at
#print axioms free_bound
#print axioms cumulant
#print axioms response

end Perturb

end Mirror

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
