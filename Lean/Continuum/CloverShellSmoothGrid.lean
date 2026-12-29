import CloverShellSmoothCounts
import CloverShellLayoutReference
/-! Convert between the physical mesh filter and arbitrary arms converging to the prescribed lengths. -/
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
variable (S T A E : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L))

def countFilter (m : ℕ) (L : Period) : Filter (Mesh 1) :=
  approach thermalNode L ⊓ Filter.principal {q : Mesh 1 | ∀ d, m ∣ (q.sides d).val}

theorem counts_of_grid {l : ℕ} {z : ℝ}
    (u : Tendsto (firstReal l) (countFilter m L) (𝓝 z)) : AtCounts L l m (z:ℂ) := by
  intro S A E w s a e
  have v := rect_limit S A E (spacing L)
  rw [w] at v
  have y : Tendsto (rectangle S A E) (approach thermalNode L) (countFilter m L) := by
    refine tendsto_inf.mpr ⟨v,tendsto_principal.mpr (Eventually.of_forall fun q => ?_)⟩
    intro d
    have c (Q : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L)) :
        max 1 (Q.len q) = Q.len q := max_eq_right (by have := Q.big q; omega)
    fin_cases d <;> simp only [rectangle,dim,Torus.Bridge.Chart.length,c]
    · exact a q
    · exact e q
    · exact s q
  exact (u.ofReal.comp y).congr fun q => first_real l (rectangle S A E q)

theorem full_of_counts {l : ℕ} {z : ℝ} (h : L ∈ sizes) (v : AtCounts L l 1 (z:ℂ)) :
    Tendsto (firstReal l) (approach thermalNode L) (𝓝 z) := by
  have t := v (physicalArm h 2) (physicalArm h 0) (physicalArm h 1)
    (by funext j; fin_cases j <;> rfl) (fun _ => one_dvd _) (fun _ => one_dvd _) (fun _ => one_dvd _)
  have c : Tendsto (fun q => (firstReal l q:ℂ)) (approach thermalNode L) (𝓝 (z:ℂ)) := by
    refine t.congr fun q => ?_
    rw [first_real]
    change (armMean (physicalArm h 2) (physicalArm h 0) (physicalArm h 1) l (diag 0) q -
      center (beta 1 q.a) l q.ref (diag 0)) / (q.a:ℂ)^3 = _
    rw [original_arm]
    rfl
  have y := Complex.continuous_re.continuousAt.tendsto.comp c
  simpa only [Function.comp_def,Complex.ofReal_re] using y
end Unpaired

end YMCS.Marked.Shell
end
