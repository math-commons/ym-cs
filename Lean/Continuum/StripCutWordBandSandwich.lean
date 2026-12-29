import StripCutWordBandLog
/-! A degree-by-degree first-moment estimate at separation two. It is uniform in mesh, volume, degree and word length. -/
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
namespace Words
open Mixed
namespace Band
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open MeasureTheory
open scoped Classical ComplexOrder ComplexConjugate MatrixOrder
variable {H : Panel} {m n s d : ℕ} {η κ : ℝ}
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
variable {β : ℝ} {k : ℤ} {A B : ℕ} {u : Word A B d} {P : WilsonSlice.Mat H.J}

lemma Frame.drift_upper (e : Frame β k j u H P) (p : 0 ≤ β) (m n s : ℕ) :
    drift H P d m n s ≤ poly β k j u m n s 3 0 - poly β k j u m n s 2 1 := by
  rw [drift,e.moment _ _ _ 3 0 rfl,e.moment _ _ _ 2 1 rfl,← sub_div]
  refine div_le_div_of_nonneg_right ?_ (e.pos p _ _ _).le
  simp only [total,mixPower,pow_zero,pow_one,mul_one,← sum_sub_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (slope_upper (power_nn _) (power_nn _)) (weight_nonneg P i j)

lemma Frame.drift_lower (e : Frame β k j u H P) (p : 0 ≤ β) (m n s : ℕ) :
    poly β k j u m n s 2 1 - poly β k j u m n s 1 2 ≤ drift H P d m n s := by
  rw [drift,e.moment _ _ _ 2 1 rfl,e.moment _ _ _ 1 2 rfl,← sub_div]
  refine div_le_div_of_nonneg_right ?_ (e.pos p _ _ _).le
  simp only [total,mixPower,pow_one,← sum_sub_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (slope_lower (power_nn _) (power_nn _)) (weight_nonneg P i j)

def First (β : ℝ) (k : ℤ) (u : Word A B d) (m n s : ℕ) (κ : ℝ) :=
  ∀ᶠ j in atTop, ∀ (H : Panel) (P : WilsonSlice.Mat H.J), Frame β k j u H P → κ ≤ drift H P d m n s

lemma first_of_drop (p : 0 ≤ β)
    (h : κ < exactValue β k u m n s 2 1 - exactValue β k u m n s 1 2) :
    First β k u m n s κ := by
  filter_upwards [((poly_limit p k u m n s 2 1).sub
    (poly_limit p k u m n s 1 2)).eventually (lt_mem_nhds h)] with j e
  exact fun _ _ a => e.le.trans (a.drift_lower p m n s)

lemma drop_of_first (p : 0 ≤ β) (h : First β k u m n s κ) :
    κ ≤ exactValue β k u m n s 3 0 - exactValue β k u m n s 2 1 := by
  refine ge_of_tendsto ((poly_limit p k u m n s 3 0).sub (poly_limit p k u m n s 2 1)) ?_
  filter_upwards [h] with j t
  obtain ⟨H,P,e⟩ := frame_exists p k j u
  exact (t H P e).trans (e.drift_upper p m n s)

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
