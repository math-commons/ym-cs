import TripletScalar
import LatticeCross

/-!
# A pressure comparison along one axis for continuous and lattice sizes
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

structure Laws (a : I) (v : I → ℝ) (D : I → I → I → ℝ) : Prop where
  pos : ∀ t, a ≤ t → 0 < v t
  turn : ∀ {t x y}, a ≤ t → a ≤ x → a ≤ y → D t x y = D y t x
  mono : ∀ {s t x y}, a ≤ s → a ≤ x → a ≤ y → s ≤ t → D t x y ≤ D s x y
  outer : ∀ {s t u x y}, a ≤ s → a ≤ x → a ≤ y → s ≤ t → t ≤ u →
    v t * (D t x y - D u x y) ≤ v s * (D s x y - D u x y)

lemma Laws.down (h : Laws a₀ v₀ D) (a : a₀ ≤ t₀) (b : a₀ ≤ x₀) (c : a₀ ≤ y₀)
    (u : t₀ ≤ t₁) (v : x₀ ≤ x₁) (w : y₀ ≤ y₁) :
    D t₁ x₁ y₁ ≤ D t₀ x₀ y₀ := by
  refine (h.mono a (b.trans v) (c.trans w) u).trans ?_
  rw [h.turn a (b.trans v) (c.trans w),h.turn a b c]
  refine (h.mono c a (b.trans v) w).trans ?_
  rw [h.turn c a (b.trans v),h.turn c a b]
  exact h.mono b c a v

lemma Laws.tripling (h : Laws a₀ v₀ D) (a : a₀ ≤ t₀) (b : a₀ ≤ x₀) (c : a₀ ≤ y₀)
    (s : t₀ ≤ t₁) (f : v₀ t₁ = 3*v₀ t₀) (u : t₁ ≤ t₂) (m : D t₀ x₀ y₀ ≤ B) :
    B - D t₂ x₀ y₀ ≤ 3/2 * (B - D t₁ x₀ y₀) := by
  have e := h.outer a b c s u
  rw [f] at e
  have q := h.pos _ a
  apply le_of_mul_le_mul_left _ q
  linarith only [e,mul_le_mul_of_nonneg_left m q.le]

#print axioms Laws.down
#print axioms Laws.tripling

end YMCS.Five.Exterior.Slab.AlongTime.Pressure
