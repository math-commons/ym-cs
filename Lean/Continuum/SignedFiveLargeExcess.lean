import SignedFiveCubeRatio
/-! A surviving integer multiplicity can be read from the two-cube comparison. -/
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

open Torus.ObservationGrid
variable {q : Mesh 1} {R : Selection} {o : ℕ+} {θ τ s t x y : ℝ} {P : Period → ℝ}

open Five.Exterior
variable {u v : ℝ}
open Five.Exterior.LimitRank
variable {z A : ℝ}
def bulkFree (P : Period → ℝ) (s z L : ℝ) : Five.Box :=
  fun t x y => excess (Five.box P s) z (t*L) (x*L) (y*L)

lemma uniform_read (h : Uniform (Five.box P s) z A)
    (i : t ∈ Five.band) (j : x ∈ Five.band) (l : y ∈ Five.band) :
    Tendsto (fun L => bulkFree P s z L t x y) atTop (𝓝 A) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  filter_upwards [h 3 ε e,eventually_gt_atTop (0:ℝ)] with L f g
  have b {w : ℝ} (a : w ∈ Five.band) : w*L ∈ Set.Icc L (3*L) :=
    ⟨le_mul_of_one_le_left g.le a.1,mul_le_mul_of_nonneg_right a.2 g.le⟩
  rw [Real.dist_eq]
  exact f _ (b i) _ (b j) _ (b l)

lemma bulk_read (P : Period → ℝ) (s z L t x y : ℝ) :
    bulkFree P s z L t x y = Five.box P (L*s) t x y - z*(t*L*(x*L)*(y*L)) := by
  simp only [bulkFree,LimitRank.excess,Five.box,mul_assoc]

theorem cube_multiplicity (h : Uniform (Five.box P s) z A) :
    Tendsto (fun L => cubeCost (Five.box P (L*s))) atTop (𝓝 (7*A)) := by
  have e := ((uniform_read h Five.b1 Five.b1 Five.b1).const_mul 8).sub
    (uniform_read h Five.b2 Five.b2 Five.b2)
  rw [show 8*A-A=7*A by ring] at e
  refine e.congr fun L => ?_
  simp only [bulk_read,cubeCost]
  ring

end YMCS.Marked.Shell.LocalPhase
end
