import SignedFiveLocalWord
/-! Rewrite each derivative as a sum of expectations with one additional bounded local mark. -/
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


open Torus.Bridge
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

variable {x : Fin n → Site N} {A : Fin n → Field N → ℂ}

lemma energy_mean (a : LocalWord n F) (β : ℝ) (k : ℤ) :
    Torus.expectation β k (withEnergy F) =
      6 * ∑ x : Site N, Torus.expectation β k (fun U => siteEnergy x U * F U) := by
  have v (U : Field N) : density β k U * withEnergy F U =
      6 * ∑ x, density β k U * (siteEnergy x U * F U) := by
    rw [withEnergy,energy_sites,← mul_sum,← sum_mul]
    ring
  simp only [Torus.expectation,v,integral_const_mul]
  rw [integral_finsetSum _ (fun x _ =>
    integ β k (a.charge x).meas (a.charge x).small),← sum_div,mul_div_assoc]

lemma energy_only (N : Shape) (β : ℝ) (k : ℤ) :
    Torus.expectation β k (fun U : Field N => (Torus.energy U:ℂ)) =
      6 * ∑ x : Site N, Torus.expectation β k (siteEnergy x) := by
  have b : withEnergy (fun _ : Field N => 1) = fun U => (Torus.energy U:ℂ) :=
    by funext U; simp [withEnergy]
  simpa only [b,mul_one] using energy_mean (word_empty N) β k

def localSlope (k : ℤ) (F : Field N → ℂ) (x : Site N) (β : ℝ) :=
  Torus.expectation β k F * Torus.expectation β k (siteEnergy x) -
    Torus.expectation β k (fun U => siteEnergy x U * F U)

lemma local_slope (a : LocalWord n F) (p : 0 < β) (k : ℤ) :
    HasDerivAt (fun b => Torus.expectation b k F)
      (6 * ∑ x, localSlope k F x β) β := by
  have e := mean_slope p k a.meas a.small
  rw [energy_mean a,energy_only] at e
  simp only [localSlope,sum_sub_distrib,← mul_sum]
  rw [mul_sub,mul_left_comm (6:ℂ)]
  exact e

end YMCS.Marked.Shell.LocalPhase
end
