import SourceClover
/-!
# Pass from unnormalized source bounds to normalized signed expectations
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace SiteCut

open MeasureTheory
open scoped ComplexConjugate ComplexOrder
variable {N : Shape}

open Near LocalDet Vacuum.Forest

def regular (β : ℝ) (k : ℤ) (r : ℝ) (P : Field N → ℂ) :=
  filtered β k (ramp r) P / capped N β k (ramp r)

lemma residue_nn (q : ℝ) : 0 ≤ residue q :=
  sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))

lemma probe_err (d : EvenBox N) {D β r q : ℝ} {k : ℤ}
    (p : Prices 1 D) (b : 1 ≤ β) (w : 0 ≤ margin β k)
    (h : q + need N β k D ≤ margin β k * r) (u : 0 < r) :
    Probes (N:=N) (errWeight β k r) (residue q * ‖Z N β k‖) := by
  refine ⟨err_cont β k u,mul_nonneg (residue_nn q) (norm_nonneg _),fun F => ?_⟩
  rw [error_eq β k u F.continuous]
  exact source_replace d p b w h (ramp_bad u) F

lemma divide_error {A B Z W : ℂ} {x t : ℝ} (z : 0 < ‖Z‖) (a : ‖A/Z‖ ≤ x)
    (e : ‖B-A‖ ≤ (t*‖Z‖)*x) (c : ‖W/Z-1‖ ≤ t) (p : t ≤ 1/2) :
    ‖B/W-A/Z‖ ≤ 4*t*x := by
  have n : Z ≠ 0 := norm_pos_iff.mp z
  have y : 0 ≤ x := (norm_nonneg _).trans a
  have k : ‖W-Z‖ ≤ t*‖Z‖ := by
    rwa [div_sub_one n,norm_div,div_le_iff₀ z] at c
  have h : ‖Z‖ ≤ 2*‖W‖ := by
    have m := norm_sub_norm_le Z W
    rw [norm_sub_rev] at m
    linarith [mul_le_mul_of_nonneg_right p z.le]
  have w : 0 < ‖W‖ := by linarith
  have v : B/W-A/Z = ((B-A) - (W-Z)*(A/Z))/W := by
    have r := norm_pos_iff.mp w
    field_simp
    ring
  rw [v,norm_div,div_le_iff₀ w]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  have t' := (norm_nonneg _).trans c
  have f := mul_le_mul k a (norm_nonneg _) (mul_nonneg t' z.le)
  linarith only [e,f,mul_le_mul_of_nonneg_left h (mul_nonneg t' y)]

theorem response (d : EvenBox N) {D β r q x : ℝ} {k : ℤ} {P : Field N → ℂ}
    (p : Prices 1 D) (b : 1 ≤ β) (w : 0 ≤ margin β k)
    (h : q + need N β k D ≤ margin β k * r) (u : 0 < r) (s : residue q ≤ 1/2)
    (j : Cost P x) :
    ‖regular β k r P - expectation β k P‖ ≤ 4 * residue q * x := by
  have e := (j _ _ (probe_err d p b w h u)).read
  have z := zero_le_one.trans b
  have t := partition_pos d p z (radius N b k)
  have g : Continuous P := by
    have a := (j _ _ (probe_density d 0 0)).1
    simpa [density,Torus.gauge,determinant] using a
  rw [error_eq β k u g] at e
  exact divide_error t (Cost.expectation_bound d β k j) e
    (criterion d p b w h (ramp_bad u)) s

end SiteCut

#print axioms SiteCut.residue_nn
#print axioms SiteCut.probe_err
#print axioms SiteCut.divide_error
#print axioms SiteCut.response

end FiveBox
end YMCS.Marked.FiniteLevel
