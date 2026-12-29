import BulkBoxLimit

/-!
# Finite two-cube enclosure and a surface-order pressure error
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

lemma Laws.partial (h : Laws a₀ v₀ D) (b : Bulk a₀ D z)
    (a : a₀ ≤ t₀) (u : t₀ ≤ t₁) (w : t₁ ≤ t₂) (x : t₀ ≤ x₀) (y : t₀ ≤ y₀) :
    v₀ t₁ * (D t₁ x₀ y₀ - D t₂ x₀ y₀) ≤ v₀ t₀ * (D t₀ t₀ t₀ - z) := by
  refine (h.outer a (a.trans x) (a.trans y) u w).trans ?_
  exact mul_le_mul_of_nonneg_left (sub_le_sub (h.down a a a le_rfl x y)
    (b.2 _ _ _ (a.trans (u.trans w)) (a.trans x) (a.trans y))) (h.pos _ a).le

theorem Laws.speed (h : Laws a₀ v₀ D) (b : Bulk a₀ D z)
    (a : a₀ ≤ t₀) (u : t₀ ≤ t₁) :
    v₀ t₁ * (D t₁ t₁ t₁ - z) ≤ 3 * v₀ t₀ * (D t₀ t₀ t₀ - z) := by
  haveI : Nonempty I := ⟨a₀⟩
  refine le_of_tendsto ((b.1.const_sub _).const_mul _) ?_
  filter_upwards [eventually_ge_atTop t₁] with j e
  have v := u.trans e
  have x := a.trans u
  have y := a.trans v
  have f := h.partial b a u e u u
  have g := h.partial b a u e v u
  have k := h.partial b a u e v v
  rw [h.turn y x x] at f
  rw [h.turn y y x] at g
  linarith only [f,g,k]

theorem Laws.interval (h : Laws a₀ v₀ D) (b : Bulk a₀ D z)
    (a : a₀ ≤ t₀) (s : t₀ ≤ t₁) (f : v₀ t₁ = 3*v₀ t₀) :
    0 ≤ D t₀ t₀ t₀-z ∧ D t₀ t₀ t₀-z ≤ 27/8 * (D t₀ t₀ t₀-D t₁ t₁ t₁) := by
  haveI : Nonempty I := ⟨a₀⟩
  exact ⟨sub_nonneg.mpr (b.2 _ _ _ a a a),le_of_tendsto (b.1.const_sub _)
    ((eventually_ge_atTop t₁).mono fun _ e => h.cube a s f e)⟩

#print axioms Laws.partial
#print axioms Laws.speed
#print axioms Laws.interval

end YMCS.Five.Exterior.Slab.AlongTime.Pressure
