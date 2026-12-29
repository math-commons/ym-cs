import ScreenExpansion
/-!
# Cutoff error for parallel layers mixed with observables of known source cost
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

namespace Layer
open LocalDet Near Vacuum.Forest
variable {D β r q x : ℝ} {k : ℤ} {P : Field N → ℂ}

lemma probe_diff (d : EvenBox N) (p : Prices 1 D) (b : 1 ≤ β) (w : 0 ≤ margin β k)
    (h : q + need N β k D ≤ margin β k * r) (u : 0 < r)
    (L : List (Layer N i)) :
    Probes (fun U => errWeight β k r U * Layer.eval L U) (residue q * ‖Z N β k‖) := by
  refine ⟨(err_cont β k u).mul (continuous L),
    mul_nonneg (residue_nn q) (norm_nonneg _),fun F => ?_⟩
  simp_rw [mul_assoc]
  erw [error_eq β k u ((continuous L).mul F.continuous)]
  exact replace d p b w h (ramp_bad u) L F

lemma mixed_expectation (d : EvenBox N) (β : ℝ) (k : ℤ)
    (L : List (Layer N i)) (j : Cost P x) :
    ‖expectation β k (fun U => Layer.eval L U * P U)‖ ≤ x := by
  have t := j _ _ (probes d β k L)
  have n := (j _ _ (show Probes (N:=N) (fun _ => 0) 1 from
    ⟨continuous_const,zero_le_one,by intro F; simp⟩)).2.1
  rw [one_mul] at n
  rw [expectation,norm_div]
  by_cases v : Z N β k = 0
  · simpa only [v,norm_zero,div_zero] using n
  rw [div_le_iff₀ (norm_pos_iff.mpr v),mul_comm]
  simpa only [mul_assoc] using t.read

theorem comparison (d : EvenBox N) (p : Prices 1 D) (b : 1 ≤ β) (w : 0 ≤ margin β k)
    (h : q + need N β k D ≤ margin β k * r) (u : 0 < r) (s : residue q ≤ 1/2)
    (L : List (Layer N i)) (j : Cost P x) :
    ‖regular β k r (fun U => Layer.eval L U * P U) -
      expectation β k (fun U => Layer.eval L U * P U)‖ ≤ 4 * residue q * x := by
  have e := (j _ _ (probe_diff d p b w h u L)).read
  have t := partition_pos d p (zero_le_one.trans b) (radius N b k)
  have g : Continuous P := by
    have a := (j _ _ (probe_density d 0 0)).1
    simpa [density,Torus.gauge,determinant] using a
  simp_rw [mul_assoc] at e
  erw [error_eq β k u ((continuous L).mul g)] at e
  rw [← mul_assoc (residue q)] at e
  exact divide_error t (mixed_expectation d β k L j) e
    (criterion d p b w h (ramp_bad u)) s

#print axioms probe_diff
#print axioms mixed_expectation
#print axioms comparison
end Layer

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
