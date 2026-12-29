import BulkBoxAxes

/-!
# Two squares or two cubes control extrapolation to any larger size
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime.Pressure
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}
variable {Q : Period → ℝ} {r m j N : ℕ} {τ : ℝ}
variable {ι I : Type*} [LinearOrder I] {J : Filter ι} {v₀ : I → ℝ} {D : I → I → I → ℝ}
variable {a₀ t₀ t₁ t₂ t₃ x₀ y₀ x₁ y₁ : I}
variable {β : ℝ}

theorem Laws.square (h : Laws a₀ v₀ D) (a : a₀ ≤ t₀) (d : a₀ ≤ t₃)
    (s : t₀ ≤ t₁) (f : v₀ t₁ = 3*v₀ t₀) (u : t₁ ≤ t₂) (e : D t₃ t₀ t₀ ≤ B) :
    B - D t₃ t₂ t₂ ≤ 9/4 * (B - D t₃ t₁ t₁) := by
  have b := a.trans s
  have c := b.trans u
  have x := h.tripling a d b s f u
    ((h.turn d b a).symm.le.trans ((h.down d a a le_rfl s le_rfl).trans e))
  have y := h.tripling a c d s f u
    ((h.turn c d a).symm.le.trans ((h.turn d a c).symm.le.trans
      ((h.down d a a le_rfl le_rfl (s.trans u)).trans e)))
  rw [← h.turn d b c,← h.turn d b b] at x
  rw [← h.turn c d c,← h.turn d c c,← h.turn c d b,← h.turn d b c] at y
  linarith only [x,y]

theorem Laws.cube (h : Laws a₀ v₀ D) (a : a₀ ≤ t₀)
    (s : t₀ ≤ t₁) (f : v₀ t₁ = 3*v₀ t₀) (u : t₁ ≤ t₂) :
    D t₀ t₀ t₀ - D t₂ t₂ t₂ ≤ 27/8 * (D t₀ t₀ t₀ - D t₁ t₁ t₁) := by
  have b := a.trans s
  have c := b.trans u
  have w := h.tripling a b b s f u (h.down a a a le_rfl s s)
  have z := h.square a c s f u (h.mono a a a (s.trans u))
  linarith only [w,z]

theorem Laws.any_cube (h : Laws a₀ v₀ D) (a : a₀ ≤ t₀)
    (s : t₀ ≤ t₁) (f : v₀ t₁ = 3*v₀ t₀) (b : a₀ ≤ t₂) :
    D t₀ t₀ t₀ - D t₂ t₂ t₂ ≤ 27/8 * (D t₀ t₀ t₀ - D t₁ t₁ t₁) := by
  rcases le_total t₁ t₂ with u|u
  · exact h.cube a s f u
  linarith only [h.down b b b u u u,h.down a a a s s s]

#print axioms Laws.square
#print axioms Laws.cube
#print axioms Laws.any_cube

end YMCS.Five.Exterior.Slab.AlongTime.Pressure
