import AnalyticExponential
import StableHessian
import RealWhitening

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

lemma still (U : Field (fine l M)) : displace l M U 0 = U := by
  funext e
  simp [displace,Colour.move_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

lemma limit_fields {U : E → Field M} (h : FieldAt U x) : ContinuousAt U x := by
  rw [ContinuousAt,tendsto_pi_nhds]
  intro e
  rw [tendsto_subtype_rng]
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  exact (h e i j).continuousAt.tendsto

theorem field_displaced {U : E → Field (fine l M)} {X : E → Space2 l M}
    (h : FieldAt U x) (k : ContDiffAt ℝ ω X x) :
    FieldAt (fun a => displace l M (U a) (X a).ofLp) x := by
  intro e
  simp only [displace]
  split
  · exact h e
  · exact (Colour.analytic_move ((contDiffAt_piLp 2).mp k _)).mul (h e)

theorem at_displaced (U : Field (fine l M)) :
    Tendsto (fun X : Space2 l M => displace l M U X.ofLp) (𝓝 0) (𝓝 U) := by
  have b := limit_fields (U := fun X : Space2 l M => displace l M U X.ofLp)
    (x := 0) (field_displaced (fun _ _ _ => contDiffAt_const) contDiffAt_id)
  change Tendsto _ _ (𝓝 (displace l M U 0)) at b
  rwa [still] at b

lemma displaced_jet (v : Space2 l M) :
    atIdentity (fun t : ℝ => displace l M 1 (t • v).ofLp) (vel (fill v)) := by
  intro e
  by_cases he : marked l M e
  · have z : algebra (0:Axis → ℝ) = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [algebra]
    simp only [displace,he,dif_pos,vel,fill,z]
    exact const_jet _ e
  · simp only [displace,he,Pi.one_apply,mul_one,vel,fill]
    exact Colour.move_jet (v ⟨e,he⟩)

variable {β τ : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ}
variable (B : Branch l M β τ A)

def normalizedAction {N : Shape} (β : ℝ) (A : Field N → ℝ) (U : Field N) := A U / β

def physical (B : Branch l M β τ A) (p : Space M × Space2 l M) :=
  bare l M τ (normalizedAction β A) (lift p.1) (B.center (lift p.1)) p.2

lemma as_charge (hb : 0 < β) (V : Field M) (U : Field (fine l M)) (X : Space2 l M) :
    bare l M τ (normalizedAction β A) V U X =
      (l.val/β) * charge l M β τ A V (displace l M U X.ofLp) := by
  rw [bare,normalizedAction,charge,mul_add]
  congr 1
  · ring
  · rw [← mul_assoc,← mul_div_assoc,
      show l.val / β * (β / l.val) = 1 by field_simp]
    ring

theorem regular_physical (r : Tower (fine l M) β C A) (o : Schur.Orbit τ (fine l M) β C)
    (ht : 0 < τ) (ha : Regular A) : ContDiffAt ℝ ω (physical B) 0 := by
  have a := analytic_center B r o ht ha
  have c : FieldAt (fun p : Space M × Space2 l M => B.center (lift p.1)) 0 :=
    fun e i j => (a e i j).comp (f := @Prod.fst (Space M) (Space2 l M)) 0 contDiffAt_fst
  have e := field_displaced c (contDiffAt_snd (𝕜 := ℝ))
  have z : displace l M (B.center (lift 0)) 0 = 1 := by rw [still,lift_zero,center_one]
  exact (contDiffAt_const.mul ((ha.eval e z).div_const _)).add
    ((analytic_distance e z (at_lift contDiffAt_fst)).div_const _)

end
end YMCS.Torus.Vacuum.Slice
