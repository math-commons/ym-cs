import CloverShellOptWindow
/-! The translated-window price for the actual signed products with the original torus means. Every set of starting vertices is allowed. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum.Forest
variable {f h D : Field N → ℂ} {S T : Set (Site N)} {B C : ℝ}
variable {u v x : Site N} {L : Period} {o : Mesh 1}
variable {A D₀ : Finset (Site N)}
variable {P Q W J : Finset (Site N)} {z : Site N} {m d : ℕ}

def patchRead (k : ℤ) (p : Fin n → Label) (r : Observation 1 n) (W : Finset (Site r.grid.sides)) :=
  let o := r.grid
  let b := beta 1 o.a
  expectation b k (relax (W : Set (Site o.sides)) b (rawArray k o p r.node)) / (o.a:ℂ)^(3*n)

lemma read_distance (k : ℤ) (p : Fin n → Label) (r : Observation 1 n)
    (W : Finset (Site r.grid.sides)) :
    r.grid.a^(3*n) * ‖localRead k p r - patchRead k p r W‖ =
      ‖residue W (beta 1 r.grid.a) k (rawArray k r.grid p r.node)‖ := by
  rw [← array_local,array_raw,avg_div,patchRead]
  rw [← sub_div,norm_div,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg r.grid.pos.le,mul_div_cancel₀ _ (pow_pos r.grid.pos _).ne']
  rfl

theorem word_patch (k : ℤ) {X : Samples n} (l : X ∈ separated n) (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : Observation 1 n in approach fieldNode X,
      ∀ (p : Fin n → Label) (W : Finset (Site r.grid.sides)),
        (r.grid.a^(3*n) * ‖localRead k p r - patchRead k p r W‖)^2 ≤
          best W (printSet r.node) (beta 1 r.grid.a) k * markedCost r.grid k C n := by
  obtain ⟨C,_,y,_,h⟩ := both_faces l.1
  refine ⟨C,y,?_⟩
  filter_upwards [(grid_tends X).eventually h] with r t p W
  rw [read_distance]
  exact best_bound (beta_pos r.grid).le k (shifted_cont _ _ _ _) W
    (confined_shift t.1.1 _ _ _ _) (raw_power_bound k t.1 hn p r.node)

end YMCS.Marked.Shell
end
