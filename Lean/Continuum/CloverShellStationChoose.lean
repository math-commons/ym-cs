import CloverShellStationJoin
/-! Choose the longest stationary prefix for the particular grid and route, independently of all marks. -/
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
variable {θ : ℝ} {o : Mesh 1}
variable {H₀ : ℕ} {P₀ : ℝ}
variable {p₀ : Setup l τ 0} {X : Samples n}
open Real
variable {P : ℝ}
variable {rule : Protection}
open Torus.Vacuum.Slice

open Forest (Tall)
variable {r b : ℝ} {hr : 0 ≤ r} {plan₀ : Sequence l τ hr b t}
variable {win : Window l M} {δ : ℝ}

def Installed (plan₀ : Sequence l τ hr b t) (ε : ℝ) (p : Setup l τ k)
    (m₀ : ℕ+) (ρ θ : ℝ) (q : Mesh 1) (j : ℕ) (z : Protection) :=
  ∃ h : ∃ A, Available p m₀ ρ θ q A,
    Entrance l ((plan₀.book j).q/2) (beta 1 (parentAt l θ q).a) (parentAt l θ q).sides ∧
    Joined plan₀ ε j q.sides (gridDepth l.val θ q) (parentAt l θ q).sides
      (beta 1 (parentAt l θ q).a) (h.choose.protectedBy z (beta 1 (parentAt l θ q).a))

def feasible (plan₀ : Sequence l τ hr b t) (ε : ℝ) (p : Setup l τ k)
    (m₀ : ℕ+) (ρ θ : ℝ) (q : Mesh 1) :=
  (Finset.range (gridDepth l.val θ q + 1)).filter
    (fun j => ∃ z, Installed plan₀ ε p m₀ ρ θ q j z)

def chosenDepth (plan₀ : Sequence l τ hr b t) (ε : ℝ) (p : Setup l τ k)
    (m₀ : ℕ+) (ρ θ : ℝ) (q : Mesh 1) :=
  (feasible plan₀ ε p m₀ ρ θ q).sup id

def chosenRule (plan₀ : Sequence l τ hr b t) (ε : ℝ) (p : Setup l τ k)
    (m₀ : ℕ+) (ρ θ : ℝ) (q : Mesh 1) : Protection :=
  if v : ∃ z, Installed plan₀ ε p m₀ ρ θ q (chosenDepth plan₀ ε p m₀ ρ θ q) z
  then v.choose else core

theorem chosen_spec (h : j ∈ feasible plan₀ ε p m₀ ρ θ q) :
    j ≤ chosenDepth plan₀ ε p m₀ ρ θ q ∧
    Installed plan₀ ε p m₀ ρ θ q (chosenDepth plan₀ ε p m₀ ρ θ q) (chosenRule plan₀ ε p m₀ ρ θ q) := by
  let v := feasible plan₀ ε p m₀ ρ θ q
  have n : v.Nonempty := ⟨j,h⟩
  have x : chosenDepth plan₀ ε p m₀ ρ θ q = v.max' n := by
    apply le_antisymm
    · exact Finset.sup_le (fun i w => Finset.le_max' v i w)
    exact Finset.le_sup (f := id) (v.max'_mem n)
  have e := (Finset.mem_filter.mp (show chosenDepth plan₀ ε p m₀ ρ θ q ∈
    feasible plan₀ ε p m₀ ρ θ q from x.symm ▸ v.max'_mem n)).2
  exact ⟨Finset.le_sup (f := id) h,by rw [chosenRule,dif_pos e]; exact e.choose_spec⟩

end MarkFlow

end YMCS.Marked.Shell
end
