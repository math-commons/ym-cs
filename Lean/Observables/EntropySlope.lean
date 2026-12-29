import EntropyIntegral

/-!
# Quantitative entropy control from three nearby time lengths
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

open MeasureTheory

open Five.Exterior.LimitRank
variable {δ ε μ D K₀ A₀ : ℝ}

lemma near_log (p : 0 < n) (q : ε ≤ 1/2) (h : |exp t - n| ≤ ε) :
    |t - log n| ≤ 2*ε := by
  have y : 1 ≤ (n:ℝ) := by exact_mod_cast p
  have z := (abs_nonneg _).trans h
  have w := Five.log_ratio (exp_pos t) (show 0 < (n:ℝ) by linarith)
    (h.trans (le_mul_of_one_le_right z y)) q
  rwa [log_exp,abs_sub_comm] at w

lemma entropy_slope (h : ConvexOn ℝ (Set.Ioi 0) f) (p : 0 < t) (a : DifferentiableAt ℝ f t)
    (d : 0 < δ) (r : δ < 1)
    (b : |f t - z*t - D| ≤ ε)
    (v : |f ((1-δ)*t) - z*((1-δ)*t) - D| ≤ ε)
    (w : |f ((1+δ)*t) - z*((1+δ)*t) - D| ≤ ε) :
    |entropy f t - D| ≤ (1+2/δ)*ε := by
  have k : 0 < (1-δ)*t := mul_pos (by linarith) p
  have i : (1-δ)*t < t := by nlinarith
  have j : t < (1+δ)*t := by nlinarith
  have s := h.slope_le_of_hasDerivAt (Set.mem_Ioi.mpr k) (Set.mem_Ioi.mpr p) i a.hasDerivAt
  have u := h.le_slope_of_hasDerivAt (Set.mem_Ioi.mpr p) (Set.mem_Ioi.mpr (p.trans j)) j a.hasDerivAt
  rw [slope_def_field,div_le_iff₀ (sub_pos.mpr i)] at s
  rw [slope_def_field,le_div_iff₀ (sub_pos.mpr j)] at u
  have c : |t*deriv f t - z*t| ≤ 2/δ*ε := by
    rw [div_mul_eq_mul_div,le_div_iff₀ d,← abs_of_pos d,← abs_mul]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp b).1,(abs_le.mp v).2],
      by linarith [(abs_le.mp b).1,(abs_le.mp w).2]⟩
  unfold entropy
  rw [add_mul,one_mul]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp b).1,(abs_le.mp c).2],
    by linarith [(abs_le.mp b).2,(abs_le.mp c).1]⟩

#print axioms near_log
#print axioms entropy_slope

end YMCS.Marked.Stress.Time
