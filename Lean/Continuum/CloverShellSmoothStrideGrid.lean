import CloverShellSmoothStrideCycle
/-! Recover every approach from a rectangular grid of target counts with independent prescribed offsets. -/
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

def residueFilter (m : ℕ) (b : Axis → ℕ) (L : Period) : Filter (Mesh 1) :=
  approach thermalNode L ⊓ Filter.principal {q : Mesh 1 | ∀ d, ∃ t, (q.sides d).val = b d + m*t}

theorem residue_of_grid (b : Axis → ℕ) (a₀ : 0 < m) {l : ℕ} {z : ℝ}
    (u : Tendsto (firstReal l) (residueFilter m b L) (𝓝 z)) : AtCounts L l 1 (z:ℂ) := by
  intro S A E w _ _ _
  apply stride_three S A E l m b a₀
  intro i j k
  have v := rect_limit (residueArm S m (b 2) i) (residueArm A m (b 0) j)
    (residueArm E m (b 1) k) (spacing L)
  have g : rect_size (residueArm S m (b 2) i) (residueArm A m (b 0) j)
      (residueArm E m (b 1) k) = rect_size S A E := by simp only [rect_size,residue_size]
  rw [g] at v
  rw [w] at v
  have y : Tendsto (rectangle (residueArm S m (b 2) i) (residueArm A m (b 0) j) (residueArm E m (b 1) k)) (approach thermalNode L) (residueFilter m b L) := by
    refine tendsto_inf.mpr ⟨v,tendsto_principal.mpr (Eventually.of_forall fun q => ?_)⟩
    intro d
    have c (Q : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L)) :
        max 1 (Q.len q) = Q.len q := max_eq_right (by have := Q.big q; omega)
    fin_cases d <;> simp only [rectangle,dim,Torus.Bridge.Chart.length,c]
    · exact residue_count A a₀ (b 0) j q
    · exact residue_count E a₀ (b 1) k q
    · exact residue_count S a₀ (b 2) i q
  exact (u.ofReal.comp y).congr fun q => first_real l (rectangle (residueArm S m (b 2) i) (residueArm A m (b 0) j) (residueArm E m (b 1) k) q)
end Unpaired

end YMCS.Marked.Shell
end
