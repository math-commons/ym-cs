import CloverShellLayoutAbsolute
/-! Uniform control of every separated signed sum, including arbitrary subsets of band indices. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}

variable {x : Fin n → Site N} {p : Fin n → Label} {c : Fin n → ℂ}

theorem SummableTerms.size (q : SummableTerms β k p x c D) (w : Wide N) (g : 0 ≤ β) :
    ‖expectation β k (shifted β p x c)‖ ≤ D := by
  rw [develop w g]
  simpa only [neg_zero,zero_div,Real.exp_zero,mul_one,bandTerm] using
    q.tail univ (t:=0) (fun a _ => levels_nn a)

theorem SummableTerms.error (q : SummableTerms β k p x c D) (w : Wide N) (g : 0 ≤ β) (t : ℝ) :
    ‖expectation β k (shifted β p x c) - lowWord β k p x c t‖ ≤ D * Real.exp (-t/64) := by
  rw [develop w g,lowWord]
  have u := sum_filter_add_sum_filter_not (s:=univ) (fun z : Fin n → Choices β => levelsOf z < t)
    (bandTerm k p x c)
  change ‖(∑ z : Fin n → Choices β, bandTerm k p x c z) - _‖ ≤ _
  rw [← u,add_sub_cancel_left]
  exact q.tail _ fun z y => le_of_not_gt (mem_filter.mp y).2

theorem separated_decay (k : ℤ) {X : Samples n} (h : X ∈ separated n) (w : 0 < n) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ o : Observation 1 n in approach fieldNode X,
      Wide o.grid.sides ∧ ∀ p : Fin n → Label,
        SummableTerms (beta 1 o.grid.a) k p o.node (centerList k o.grid p o.node) D := by
  obtain ⟨B,_,v⟩ := separated_bands k h w
  obtain ⟨C,c⟩ := band_cap k h.1
  refine ⟨_,fullPrice_pos B (amplitude_pos C).le n,?_⟩
  filter_upwards [v,(grid_tends X).eventually c] with o u t
  exact ⟨t.1,fun p => sum_decay p _ (fun _ => mean_bound (beta_pos o.grid).le t _ _) (u p)⟩

end Unpaired

end YMCS.Marked.Shell
end
