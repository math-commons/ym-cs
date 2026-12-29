import ChartRemainder

open Matrix Filter
open scoped Topology
namespace YMCS.Ward.Link
open Torus Torus.Prediction Torus.Vacuum
noncomputable section



open AbsoluteComposition Scalar
variable {M : Shape} {ρ : ℝ}

abbrev Column (M : Shape) := Site M × Axis
abbrev Letter (M : Shape) := (Site M × Axis) × Axis

def src (j : Letter M) : Column M := (j.1.1,j.2)
def dst (j : Letter M) : Column M := (Torus.step j.1.1 j.1.2,j.2)
def field (u : Letter M → ℝ) (t : ℝ) : Field M :=
  fun e => curve (fun i => u (e,i)) t
def frames (φ : Column M → ℝ) (t : ℝ) : Frames M :=
  fun y => curve (fun i => -φ (y,i)) t

def chart (ρ : ℝ) (U : Field M) (j : Letter M) := coord (U j.1).val j.2 / ρ

def err (ρ : ℝ) (u : Letter M → ℝ) (φ : Column M → ℝ) (t : ℝ) (j : Letter M) :=
  remainder (fun i => -φ (j.1.1,i)) (fun i => u (j.1,i))
    (fun i => -φ (Torus.step j.1.1 j.1.2,i)) ρ j.2 t

variable (u : Letter M → ℝ) (φ : Column M → ℝ)

lemma chart_field (hρ : ρ ≠ 0) (s : ℝ) : chart ρ (field u (ρ*s)) = s • u := by
  funext j
  rw [chart,field,extract]
  simp only [Pi.smul_apply,smul_eq_mul,Prod.mk.eta]
  field_simp

lemma tendsto_curve (a : Vec) : Tendsto (curve a) (𝓝 0) (𝓝 1) := by
  rw [tendsto_subtype_rng]
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have h := curve_jet a
  simpa only [h.1] using! (h.2 i j).continuousAt.tendsto

theorem near : Tendsto (field u) (𝓝 0) (𝓝 1) := tendsto_pi_nhds.mpr fun _ => tendsto_curve _

theorem near_rotated :
    Tendsto (fun t => rotate (frames φ t) (field u t)) (𝓝 0) (𝓝 1) := by
  apply tendsto_pi_nhds.mpr
  intro e
  have h := (tendsto_curve (fun i => -φ (e.1,i))).mul
    (tendsto_curve (fun i => u (e,i)))
  simpa only [inv_one,mul_one] using!
    h.mul (tendsto_curve (fun i => -φ (Torus.step e.1 e.2,i))).inv

lemma err_cont (ρ : ℝ) : ContinuousAt (err ρ u φ) 0 :=
  continuousAt_pi.mpr fun _ => cont_rem _ _ _ _ _

lemma changed (hρ : ρ ≠ 0) :
    ∀ᶠ s in 𝓝 (0:ℝ), chart ρ (rotate (frames φ (ρ*s)) (field u (ρ*s))) =
      s • (u+grad src dst φ + s • err ρ u φ s) := by
  have h (j : Letter M) := orbit (fun i => -φ (j.1.1,i)) (fun i => u (j.1,i))
    (fun i => -φ (Torus.step j.1.1 j.1.2,i)) ρ j.2 hρ
  filter_upwards [eventually_all.mpr h] with s hs
  funext j
  rw [chart,rotate,frames,field,frames,hs j]
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,src,dst,grad,err,Prod.mk.eta]
  ring

end
end YMCS.Ward.Link
