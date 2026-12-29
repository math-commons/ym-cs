import CloverShellAcceptedMesh
/-! Physical diagonal subtraction and every centered product on the same two histories after removing the entire weighted scalar cost. -/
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

def cloverRest (p : Setup l τ k) (ρ F : ℝ) (q s : Mesh 1) (A₁ : Channel q.sides M)
    (A₂ : Channel s.sides M) (J I : Laws M) (ε : ℝ) :=
  restCost p ρ F q s A₁ A₂ J I ε (fun U => diagonalMark k q U - firstReal k q)
    (fun U => diagonalMark k s U - firstReal k q)

def wordRest (p : Setup l τ k) (ρ F : ℝ) (q s : Mesh 1) (A₁ : Channel q.sides M)
    (A₂ : Channel s.sides M) (J I : Laws M) (ε : ℝ) (P : Fin n → Label)
    (x : Fin n → Site q.sides) (y : Fin n → Site s.sides) (u : Fin n → Axis → ℤ) :=
  let z := localRead k P ⟨q,x,u⟩
  restCost p ρ F q s A₁ A₂ J I ε (fun U => productMark k q P x U - z)
    (fun U => productMark k s P y U - z)

def Joint (p : Setup l τ k) (ρ F : ℝ) (q s : Mesh 1) (A₁ : Channel q.sides M)
    (A₂ : Channel s.sides M) (J I : Laws M) (ε δ : ℝ) :=
  |firstReal k s - firstReal k q| ≤ δ + cloverRest p ρ F q s A₁ A₂ J I ε ∧
  ∀ (n : ℕ) (P : Fin n → Label) (x : Fin n → Site q.sides) (y : Fin n → Site s.sides)
    (u v : Fin n → Axis → ℤ),
    ‖localRead k P ⟨s,y,v⟩ - localRead k P ⟨q,x,u⟩‖ ≤ δ +
      wordRest p ρ F q s A₁ A₂ J I ε P x y u

theorem Matched.joint (b : Matched p m₀ ρ n m F q s A₁ A₂ J I ε)
    (e : 0 ≤ ε) {δ : ℝ} (g : 9 * stopLoss l ρ F ≤ δ) :
    Joint p ρ F q s A₁ A₂ J I ε δ := by
  constructor
  · have v := b.compare e (diagonal_cont k q) (diagonal_cont k s) (diagonal_read k q)
    rw [diagonal_read,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at v
    exact v.trans (add_le_add g le_rfl)
  intro r P x y u v
  exact (b.compare e (product_cont k q P x) (product_cont k s P y)
    (product_read k P ⟨q,x,u⟩)).trans (add_le_add g le_rfl)

end MarkFlow

end YMCS.Marked.Shell
end
