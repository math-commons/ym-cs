import CloverShellCoincident
import CloverResponseCritical
/-! No small-field restriction or loss in the initial condition for the shell comparison. -/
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

variable {ρ σ : ℝ}
lemma relax_contraction (β : ℝ) (S : Set (Site N)) (b : Continuous F) :
    power β (relax S β F) ≤ power β F := by
  have d := relax_cont S β b
  have y : Continuous (fun U => conj (relax S β F U)) := d.star
  have h := schwarz β b y
  rw [test_against S β b y (conjugate_detached (relax_fixed S β F)),
    square_power,conj_power,sq] at h
  rcases (power_nn β (relax S β F)).eq_or_lt with q|q
  · exact q.ge.trans (power_nn _ _)
  exact le_of_mul_le_mul_right h q

lemma signal_start (ρ a β : ℝ) (x : Site N) (p : Label) :
    signal ρ a β x p ≤ power β (localQ a β 0 p x) := by
  rw [signal,← pure_relax]
  exact relax_contraction β _ (q_cont _ _ _ _ _)

theorem signal_initial (l : L ∈ sizes) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : Mesh 1 in approach thermalNode L,
      ∀ (ρ : ℝ) (x : Site r.sides) (p : Label),
        r.a^6 * signal ρ r.a (beta 1 r.a) x p ≤ C := by
  obtain ⟨C,v,t⟩ := initial_power l
  refine ⟨C,v,?_⟩
  filter_upwards [t] with r h ρ x p
  exact (mul_le_mul_of_nonneg_left (signal_start _ _ _ _ _) (by positivity)).trans (h x p)

end YMCS.Marked.Shell
end
