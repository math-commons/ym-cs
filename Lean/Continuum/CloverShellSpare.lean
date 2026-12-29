import CloverShellOneNorm
/-! On every retained region estimate one mark in the integrated norm and the other marks pointwise. -/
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

lemma trim_absolute {G : Field N → ℝ} (β : ℝ) (k : ℤ) (s : ℝ)
    (b : Continuous F) (d : Continuous G) (u : ∀ U, 0 ≤ G U)
    (e : ∀ U, U ∉ Stencil.outside N s → ‖F U‖ ≤ G U) :
    ‖trim β k s F‖ ≤ variationOf β k G := by
  let S := (Stencil.outside N s)ᶜ
  have i : IntegrableOn (fun U => density β k U * F U) S (prior N) :=
    (weighted b β k).integrableOn
  have j : Integrable (fun U => ‖density β k U‖ * G U) (prior N) :=
    int_real ((density_continuous β k).norm.mul d)
  rw [trim,norm_div,variationOf]
  refine div_le_div_of_nonneg_right ((norm_integral_le_integral_norm _).trans
    ((setIntegral_mono_on i.norm j.integrableOn (outside_meas N s).compl ?_).trans
      (setIntegral_le_integral j (.of_forall fun U => mul_nonneg (norm_nonneg _) (u U)))))
    (norm_nonneg _)
  intro U h
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (e _ h) (norm_nonneg _)

lemma spare {F' : Fin n → Field N → ℂ} (β : ℝ) (k : ℤ) (s : ℝ) (i : Fin n) (b : ∀ j, Continuous (F' j))
    (z : 0 ≤ B) (e : ∀ j, j ≠ i → ∀ U, U ∉ Stencil.outside N s → ‖F' j U‖ ≤ B) :
    ‖trim β k s (bundle F')‖ ≤
      variationOf β k (fun U => ‖F' i U‖) * B^(n-1) := by
  have t : Continuous (fun U => ‖F' i U‖ * B^(n-1)) := (b i).norm.mul continuous_const
  refine (trim_absolute β k s (bundle_cont b) t (fun _ => by positivity) ?_).trans_eq ?_
  · intro U h
    rw [bundle,norm_prod,← mul_prod_erase _ _ (mem_univ i)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have g := prod_le_prod (s:=univ.erase i) (f:=fun j => ‖F' j U‖) (g:=fun _ => B)
      (fun _ _ => norm_nonneg _) (fun j v => e j (mem_erase.mp v).1 U h)
    simpa using g
  simp only [variationOf,← mul_assoc,integral_mul_const,div_mul_eq_mul_div]

end YMCS.Marked.Shell
end
