import MovingRead
import ComposeLinks
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

variable {η D₀ : ℝ} (P : Background l M) (U : Joint l M)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ)
  (Y : Displacement l M)


variable (G : Dens (fine l M))

namespace Assembly
variable {c : ℝ} (L : Lift l M)

variable {θ : ℝ} (H : Form (bare l M τ (normalizedAction β A) 1 1))
  (old : Solved τ (fine l M) β C A)

variable {J : (AngleSlot (fine l M) → ℝ) → ℂ}
    (s : 0 < ρ) (e : ρ ≤ 1)

variable (p : 0 < σ) (u₀ : 64*σ ≤ 1)

namespace Moving
variable (i j k : Slot l M)

variable {m Λ D₁ q J₀ : ℝ}


namespace Frame
open YMCS.Torus.WilsonFree (Six chooseSide)

abbrev pick (v : Six → ℝ) (b : Bool) := WilsonFree.take v b

def shift (v : Six → ℝ) := Angular.put (pick v true) * link (pick v false)
def component (i : Axis) (v : Six → ℝ) : ℂ := Angular.get (shift v) i

lemma atZero : shift 0 = 1 := by
  change Angular.put 0 * link 0 = 1
  rw [Angular.put_zero,link_regular.2.1,one_mul]

lemma zero (i : Axis) : component i 0 = 0 := by
  simp [component,atZero,Angular.get_one]

lemma regular : LinkAt shift 0 := by
  have h (b : Bool) : ContDiffAt ℝ ω (fun v : Six → ℝ => pick v b) 0 :=
    contDiffAt_pi.mpr fun k => contDiffAt_pi.mp contDiffAt_id (b,k)
  have a : LinkAt (fun v : Six → ℝ => Angular.put (pick v true)) 0 :=
    by intro i j; exact (Angular.put_at i j).comp 0 (h true)
  have c : LinkAt (fun v : Six → ℝ => link (pick v false)) 0 :=
    by intro i j; exact (link_regular.1 i j).comp 0 (h false)
  exact a.mul c

lemma smooth (i : Axis) : ContDiffAt ℝ ω (component i) 0 :=
  Germ.cx (contDiffAt_pi.mp (Angular.get_at regular atZero) i)

lemma recovers : ∀ᶠ v in 𝓝 0, curve (Angular.get (shift v)) 1 = shift v := by
  have h : Tendsto shift (𝓝 0) (𝓝 (shift 0)) := by
    rw [tendsto_subtype_rng]
    exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      (regular i j).continuousAt.tendsto
  rw [atZero] at h
  exact h.eventually Angular.back

structure Chart where
  radius : ℝ
  pos : 0 < radius
  row : Axis → Series Six
  small : ∀ i, ‖row i‖ ≤ 1/2
  value : ∀ i, YMCS.LocalTaylor.Realizes (component i) radius (row i)
  recover : ∀ v : Six → ℝ, Box v →
    curve (Angular.get (shift (radius • v))) 1 = shift (radius • v)

theorem exists_chart : Nonempty Chart := by
  have e (i : Axis) := YMCS.LocalTaylor.small_cube (smooth i) (zero i)
    (by norm_num : (0:ℝ) < 1/2)
  choose R p s using e
  obtain ⟨u,a,b⟩ := Metric.mem_nhds_iff.mp recovers
  let v := univ.inf' univ_nonempty R
  have hv : 0 < v := by simp [v,p]
  let r := min v (u/2)
  have hr : 0 < r := lt_min hv (half_pos a)
  have z (i : Axis) := s i r hr.le ((min_le_left _ _).trans (inf'_le R (mem_univ i)))
  choose T y k using z
  refine ⟨⟨r,hr,T,y,k,?_⟩⟩
  intro x hx
  apply b
  rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  have m := (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    (show ∀ i, ‖x i‖ ≤ 1 by simpa [Box] using hx)
  exact (mul_le_of_le_one_right hr.le m).trans_lt
    ((min_le_right _ _).trans_lt (half_lt_self a))

end Frame
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
