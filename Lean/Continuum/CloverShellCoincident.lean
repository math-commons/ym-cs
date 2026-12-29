import CloverShellLogFree
/-! At coincident sites the absolute second moment is exactly the starting Hilbert norm of the unrelaxed observable. -/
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

lemma pure_weight (β : ℝ) (U : Field N) :
    ‖density β 0 U‖ = Torus.gauge β U := by
  rw [zero_density,Complex.norm_real,Real.norm_of_nonneg (gauge_pos β U).le]

lemma coincident (r : Mesh 1) (x : Site r.sides) (p : Label) :
    finiteMoment 0 r (fun _ : Fin 2 => p) (fun _ => x) =
      r.a^6 * power (beta 1 r.a) (localQ r.a (beta 1 r.a) 0 p x) := by
  simp only [finiteMoment,variationOf,pure_weight,array,Fin.prod_univ_two,
    norm_mul,power,Replicas.square,localQ,sq,show 3*2=6 by decide]

theorem initial_power (l : L ∈ sizes) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : Mesh 1 in approach thermalNode L,
      ∀ (x : Site r.sides) (p : Label),
        r.a^6 * power (beta 1 r.a) (localQ r.a (beta 1 r.a) 0 p x) ≤ C := by
  obtain ⟨B,A,_,_,t⟩ := pure_moment l
  refine ⟨|momentBound 1 (2*B) A 2|+1,by positivity,?_⟩
  filter_upwards [t] with r h x p
  rw [← coincident]
  exact (h 2 (by decide) _ _).trans ((le_abs_self _).trans (lt_add_one _).le)

end YMCS.Marked.Shell
end
