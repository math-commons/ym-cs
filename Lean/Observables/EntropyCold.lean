import EntropyRank

/-!
# Thermal entropy between two inverse purities and its ground limit
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical
namespace YMCS.Marked.Stress.Time
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
open Torus.Bridge.Chart Real
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {t x y z u v a b : ℝ} {n m j r : ℕ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}
variable {A C : ι → ℝ} {N M J K : ι → ℕ} {Q : ι → Mesh 1}
variable {F G X : ℕ → ℝ} {B D Y : ι → ℕ → ℝ}
variable {I : Type} [Fintype I] {W : ℕ → ℂ} {c : I → ℝ} {s : I → ℕ}

open Five.Exterior.OneSquare Five.Exterior.OneSquare.Gibbs.Adjacent
open Five.Exterior.Slab.AlongTime.Pressure (size)
variable {R H : ℝ} {k₀ : ℕ} {o : Mesh 1}

lemma entropy_bounds (h : ConvexOn ℝ (Set.Ioi 0) f) (p : 0 < t) (a : DifferentiableAt ℝ f t) :
    log (effective f t) ≤ entropy f t ∧ entropy f t ≤ log (effective f (t/2)) := by
  have x : t/2 < t := by linarith
  have y : t < 2*t := by linarith
  have b := h.slope_le_of_hasDerivAt (Set.mem_Ioi.mpr (half_pos p)) (Set.mem_Ioi.mpr p) x a.hasDerivAt
  have c := h.le_slope_of_hasDerivAt (Set.mem_Ioi.mpr p) (Set.mem_Ioi.mpr (p.trans y)) y a.hasDerivAt
  rw [slope_def_field,div_le_iff₀ (sub_pos.mpr x)] at b
  rw [slope_def_field,le_div_iff₀ (sub_pos.mpr y)] at c
  simp only [effective,log_exp,entropy,show 2*(t/2)=t by ring]
  constructor <;> linarith

theorem cold (h : ConvexOn ℝ (Set.Ioi 0) f) (e : HeatList f X) (b : Edge X n) :
    Tendsto (entropy f) atTop (𝓝 (log n)) := by
  have v := (b.effective_limit e).log (show (n:ℝ) ≠ 0 by exact_mod_cast b.1.ne')
  have g := (eventually_gt_atTop (0:ℝ)).mono fun t p =>
    entropy_bounds h p ((heat_smooth e).diff _ p)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' v
    (v.comp (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2)))
    (g.mono fun _ d => d.1) (g.mono fun _ d => d.2)

lemma capacity_nonneg (h : ConvexOn ℝ (Set.Ioi 0) f) (e : HeatList f X) (p : 0 < t) :
    0 ≤ deriv (deriv f) t := by
  have y := h.monotoneOn_deriv (fun x a => (heat_smooth e).diff x a)
  rw [← derivWithin_of_isOpen isOpen_Ioi (Set.mem_Ioi.mpr p)]
  exact y.derivWithin_nonneg

#print axioms entropy_bounds
#print axioms cold
#print axioms capacity_nonneg

end YMCS.Marked.Stress.Time
