import CloverShellRectangular
/-! Count only the at most twelve incident face events per mark, independent of the volume. -/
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

abbrev Incidence (n : ℕ) := Fin n × Axis × Corners

def base (x : Site N) (d : Axis) (t : Corners) :=
  (back (back x (d+2) t.2) (d+1) t.1,d)

def events (x : Fin n → Site N) (s : ℝ) (b : Incidence n) :=
  excess (base (x b.1) b.2.1 b.2.2) s

def hits (x : Fin n → Site N) (s : ℝ) (U : Field N) :=
  ∑ b : Incidence n, (events x s b).indicator (fun _ => (1:ℝ)) U

lemma hits_nn (x : Fin n → Site N) (s : ℝ) (U : Field N) : 0 ≤ hits x s U :=
  sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _

lemma hit_large (g : 0 ≤ β) (p : Label) (x : Fin n → Site N) (i : Fin n)
    (U : Field N) (h : β*(2*s) < ‖Y β U (x i) p‖) : 1 ≤ hits x s U := by
  have b : ∃ d t, s < loss (blades U (x i) d t) := by
    by_contra! a
    apply h.not_ge
    rw [component_eq,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg g,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (local_cap _ _ (a _) (a _)) g
  obtain ⟨d,t,u⟩ := b
  have v : U ∈ events x s (i,d,t) := by
    simp only [blades,leaf,loss,half_conj] at u
    exact u
  unfold hits
  refine le_trans ?_ (single_le_sum (f:=fun b : Incidence n =>
    (events x s b).indicator (fun _ => (1:ℝ)) U)
    (fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _) (mem_univ (i,d,t)))
  rw [Set.indicator_of_mem v]

end YMCS.Marked.Shell
end
