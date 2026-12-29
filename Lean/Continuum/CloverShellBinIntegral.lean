import CloverShellDominance
/-! Integration of the finite sum of incident face counts against the total variation. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Forest Torus.Vacuum.Comparison
variable {w : Field N → ℝ} {C D t u z B : ℝ} {L : Period} {x : Site N}
variable {ι : Type*} {l : Filter ι} {r : ι → Mesh 1}
variable {F H : Field N → ℂ} {s α A : ℝ} {m : ℕ}
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (half_conj)
variable {P : ℝ}

lemma weighted_bins (β : ℝ) (k : ℤ) (x : Fin n → Site N) :
    (fun U => ‖density β k U‖ * bins β x U) = fun U =>
      ‖density β k U‖ + ∑ j ∈ range (⌊β⌋₊+1),
        (j:ℝ)^n * (‖density β k U‖ * hits x (stepSize β j) U) := by
  funext U
  simp only [bins,mul_add,mul_one,mul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun j _ => mul_left_comm _ _ _)

lemma bins_int (β : ℝ) (k : ℤ) (x : Fin n → Site N) :
    Integrable (fun U => ‖density β k U‖ * bins β x U) (prior N) := by
  rw [weighted_bins]
  exact (density_integrable β k).norm.add (integrable_finsetSum _ fun j _ =>
    (hits_int _ _ _ _).const_mul _)

lemma bins_eq (β : ℝ) (k : ℤ) (x : Fin n → Site N) :
    variationOf β k (bins β x) = variationOf β k (fun _ : Field N => 1) +
      ∑ j ∈ range (⌊β⌋₊+1), (j:ℝ)^n * variationOf β k (hits x (stepSize β j)) := by
  have i (j : ℕ) (_ : j ∈ range (⌊β⌋₊+1)) :=
    (hits_int β k x (stepSize β j)).const_mul ((j:ℝ)^n)
  rw [variationOf,weighted_bins,integral_add (density_integrable β k).norm
    (integrable_finsetSum _ i),integral_finsetSum _ i,add_div,Finset.sum_div]
  simp only [variationOf,mul_one,integral_const_mul,mul_div_assoc]

end YMCS.Marked.Shell
end
