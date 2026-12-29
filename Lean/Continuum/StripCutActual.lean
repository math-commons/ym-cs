import StripCutGrid
/-! Connect the signed regulator profile on the original cutoff sequence to every calibrated panel tower, without a large-volume assumption. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open ObservationGrid (cell roundSize raster round_side Candidate Profile)
open Vacuum.Forest (count)
open scoped Classical
variable {H : Panel} {c δ : ℝ} {m : ℕ}

variable {g β : ℝ} {k : ℤ} {A B : ℕ} {α w : ℕ → ℝ} {G : Period → ℝ}

lemma panel_value (v : Profile α w g k G) (p : ∀ i, 0 < α i) (e : Tendsto α atTop (𝓝[>] 0))
    (r : 0 < R) (u : 0 < x) (q : 0 < y) (l : 0 < t) :
    Tendsto (fun i => exp (ShortTrace.normalized (beta g (α i)) k (w i)
      (raster (t*R) (x*R) (y*R) α 1 i))) atTop (𝓝 (exp (box G R t x y))) := by
  simpa only [Nat.cast_one,one_mul,box] using
    (v.panel p e (mul_pos l r) (mul_pos u r) (mul_pos q r) (m := 1) one_pos).rexp

theorem Tower.data (T : Tower α w g k R x y) (v : Profile α w g k G)
    (p : ∀ i, 0 < α i) (e : Tendsto α atTop (𝓝[>] 0)) (r : 0 < R) (u : 0 < x) (q : 0 < y) :
    Data (fun t => box G R t x y) T.list := by
  refine ⟨fun i => weights_nn _ _ _,fun i => weights_sorted _ _ (div_pos (p i) r),?_⟩
  intro t h
  refine ⟨reading α R t,reading_limit p e r h,.of_forall fun i =>
    (power_sum (div_pos (p i) r) (T.panel i) _ (positive_ticks α R t i)).summable,?_⟩
  have b := panel_value v p e r u q h
  refine tendsto_iff_dist_tendsto_zero.mpr ?_
  have a := tendsto_one_div_add_atTop_nhds_zero_nat.add (tendsto_iff_dist_tendsto_zero.mp b)
  rw [zero_add] at a
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ a
  filter_upwards [T.approx p r t] with i z
  exact (dist_triangle _ _ _).trans (add_le_add_left z.le _)

theorem Tower.ordered (T : Tower α w g k R x y) (v : Profile α w g k G)
    (p : ∀ i, 0 < α i) (e : Tendsto α atTop (𝓝[>] 0)) (r : 0 < R) (u : 0 < x) (q : 0 < y)
    (S : Spectrum (box G R)) : Tendsto T.list atTop (𝓝 (S.L x y)) :=
  (T.data v p e r u q).ordered (S.heat x y u q)

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
