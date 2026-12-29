import FoldSpin
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical Matrix.Norms.L2Operator
namespace YMCS.Torus.Vacuum.Forest.Fold
open Slice Comparison YMCS.LatticePaths YMCS.Torus.Vacuum.Germ Prediction
open ScoreRows.Propagation.Assembly.Moving
open YMCS.Ward YMCS.Ward.Path YMCS.Ward.Link
open YMCS.AbsoluteComposition YMCS.AbsoluteSeries YMCS.SpatialCost
open YMCS.Degrees YMCS.SeriesGradient
open Slice.Continuation
noncomputable section
variable {M : Shape} {K R : ℕ} {U V : Field M} {δ r ε t b ρ L : ℝ}
variable {x y : Site M} {g : Frames M} {μ C : ℝ}

abbrev Data (M : Shape) := (Site M → Angular.R) × (Site M × Axis → Angular.R)
abbrev Bond (M : Shape) := Site M × Axis

def triple (e : Bond M) (p : Data M) : Spin :=
  (p.1 e.1,p.2 e,p.1 (Torus.step e.1 e.2))

def coordinates (ρ : ℝ) (f : Bond M → Angular.R) (j : Letter M) := f j.1 j.2 / ρ

def rightSide (ρ : ℝ) (p : Data M) := coordinates ρ p.2
def leftSide (ρ : ℝ) (p : Data M) :=
  coordinates ρ (fun e => translated (triple e p))

lemma triple_bound (e : Bond M) (p : Data M) : ‖triple e p‖ ≤ ‖p‖ := by
  simp only [triple,Prod.norm_def,max_le_iff]
  exact ⟨(norm_le_pi_norm _ _).trans (le_max_left _ _),
    (norm_le_pi_norm _ _).trans (le_max_right _ _),
    (norm_le_pi_norm _ _).trans (le_max_left _ _)⟩

lemma unit_bound (h : 0 < ρ) {f : Bond M → Angular.R} (a : ∀ e, ‖f e‖ < ρ) :
    ‖coordinates ρ f‖ < 1 := by
  apply (pi_norm_lt_iff zero_lt_one).mpr
  intro j
  rw [coordinates,Real.norm_eq_abs,abs_div,abs_of_pos h,div_lt_iff₀ h,one_mul,
    ← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ _).trans_lt (a j.1)

theorem regular_sides (h : 0 < ρ) (b : δ ≤ ρ) (a : SpinRadius ρ δ)
    (p : Data M) (u : ‖p‖ < δ) :
    ContDiffAt ℝ ω (leftSide ρ) p ∧ ContDiffAt ℝ ω (rightSide ρ) p ∧
      ‖leftSide ρ p‖ < 1 ∧ ‖rightSide ρ p‖ < 1 := by
  have g (e : Bond M) := a _ ((triple_bound e p).trans_lt u)
  refine ⟨contDiffAt_pi.mpr fun j => ?_,contDiffAt_pi.mpr fun j => ?_,
    unit_bound h (fun i => (g i).2),unit_bound h (fun i =>
      (norm_le_pi_norm _ _).trans_lt ((norm_snd_le p).trans_lt (u.trans_le b)))⟩
  · have t : ContDiffAt ℝ ω (triple j.1) p := by unfold triple; fun_prop
    exact (contDiffAt_pi.mp ((g j.1).1.comp p t) j.2).div_const _
  · unfold rightSide coordinates
    fun_prop

end
end YMCS.Torus.Vacuum.Forest.Fold
