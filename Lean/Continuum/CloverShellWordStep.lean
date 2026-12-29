import CloverShellSoftArray
import CloverShellFirstStep
/-! Translation-averaged correction bounds at every level on the actual moving samples, with the full torus centering. -/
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

def moveCost (o : Mesh 1) (k : ℤ) (B C : ℝ) (n : ℕ) :=
  let R := ratio o.sides (beta 1 o.a) k
  (R ^ 2 - 1) * (((n*343:ℕ):ℝ)+16) * momentBound 1 (2*R*B) C (n+n)

theorem soft_grid (k : ℤ) (l : L ∈ sizes) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ᶠ o : Mesh 1 in approach thermalNode L,
      ∀ n : ℕ, 1 ≤ n → ∀ (p : Fin n → Label) (x : Fin n → Site o.sides) (y : Site o.sides),
        Fintype.card (Site o.sides) * (o.a^(3*n) *
          ‖expectation (beta 1 o.a) k (array o.a k p x x) - softArray k o p x y‖)^2 ≤
            moveCost o k B C n := by
  obtain ⟨B,v,b⟩ := tight k
  obtain ⟨C,u,h⟩ := pure_faces l
  refine ⟨B,C,v,u,?_⟩
  filter_upwards [b L l,wide_eventually l,h] with o e w t n hn p x y
  rw [soft_error]
  have g := beta_pos o
  have r := ratio_pos g.le k o.sides
  exact mark_saving g k w t (B:=2*ratio o.sides (beta 1 o.a) k*B)
    (by positivity) hn x p (centerList k o p x) (fun i => target_heat g.le e.1 _ _) y

theorem word_step (k : ℤ) {X : Samples n} (l : X ∈ separated n) (hn : 1 ≤ n) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ᶠ o : Observation 1 n in approach fieldNode X,
      ∀ (p : Fin n → Label) (y : Site o.grid.sides),
        Fintype.card (Site o.grid.sides) * (o.grid.a^(3*n) *
          ‖localRead k p o - softArray k o.grid p o.node y‖)^2 ≤ moveCost o.grid k B C n := by
  obtain ⟨B,C,u,v,t⟩ := soft_grid k l.1
  refine ⟨B,C,u,v,?_⟩
  filter_upwards [(grid_tends X).eventually t] with o e p y
  exact e n hn p o.node y

end YMCS.Marked.Shell
end
