import CloverShellAcceptedRoom
/-! Uniform physical pointwise bounds for the two shifted insertions at any ordered pair of refinements of arbitrary moving parent meshes. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Comparison Torus.Vacuum.Forest.Repeated
open Torus.Vacuum.Slice.Continuation.Combined.Axial RegularCover
namespace MarkFlow
variable {l : ℕ+} {τ F D γ ε K μ : ℝ} {p : Setup l τ k}
variable {J I : Laws M} {m : ℕ}
open Torus.Cells Torus.Vacuum.Slice.Continuation
variable {W : Laws N} {T : Field N → ℂ}
variable {A : Channel N M} {t : ℝ} {u v : Field N → ℝ}
open Unpaired
variable {q : Mesh 1} {L : Period}
variable {ι : Type*} {G : Filter ι} {Q R₂ : ι → Mesh 1}
variable {m₀ : ℕ+} {B C E K₀ σ D₀ V ρ : ℝ}
open Torus.ObservationGrid (Recipe)
variable {Z₁ Z₂ : ℂ} {j : ℕ} {s : Mesh 1}
variable {A₁ : Channel q.sides M} {A₂ : Channel s.sides M}
variable {T₁ : Field q.sides → ℂ} {T₂ : Field s.sides → ℂ}
variable {d : ℝ} {u₀ : Comparison.Budget}

def PhysicalSizes (k : ℤ) (n : ℕ) (q s : Mesh 1) :=
  (∀ U, s.a^4 * ‖diagonalMark k s U - firstReal k q‖ ≤ 18) ∧
  ∀ (P : Fin n → Label) (x : Fin n → Site q.sides)
    (y : Fin n → Site s.sides) (t : Fin n → Axis → ℤ) (U : Field s.sides),
    s.a^(4*n) * ‖productMark k s P y U - localRead k P ⟨q,x,t⟩‖ ≤ 17^n+1

theorem physical_sizes (l : ℕ+) (k : ℤ) (w : L ∈ sizes) (h : 0 < n) :
    ∀ᶠ o : Mesh 1 in approach thermalNode L, ∀ b m : ℕ, b ≤ m →
      ∀ q s, Refines l b o q → Refines l m o s → PhysicalSizes k n q s := by
  let G := comap (Twins.base (l:=l)) (approach thermalNode L)
  have x : Tendsto Twins.base G (approach thermalNode L) := tendsto_comap
  have y := refine_limit (R₂:=Twins.q) (d:=Twins.n) x (Eventually.of_forall Twins.old)
  have z := refine_limit (R₂:=Twins.s) (d:=Twins.m) x (Eventually.of_forall Twins.fresh)
  have e : ∀ᶠ t in G, t.s.a ≤ t.q.a := Eventually.of_forall fun t =>
    t.old.finer t.fresh t.order
  apply twins_uniform
  filter_upwards [old_means k w h y e,z.eventually (global_marks k w)] with i a b
  refine ⟨fun U => (sub_band i.s.pos (b.1 U) a.1).trans (by norm_num),?_⟩
  intro P x y t U
  exact sub_band i.s.pos (b.2 _ P y U) (a.2 P ⟨i.q,x,t⟩ rfl)

end MarkFlow

end YMCS.Marked.Shell
end
