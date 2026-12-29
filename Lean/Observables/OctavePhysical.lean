import SquareGrouped

/-!
# Conditional Poincaré and separation on one sequence of squares
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.SquareSequence
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
open YMCS.Marked InfiniteBox
open Band
variable {l d : ℕ} {S : ℝ}
variable {B C D e b u v w : ℝ}
variable {Y A : ℕ → ℝ}
open Strip.Cutoff Integrated
variable {β prices : ℕ → ℝ}

def ClassTest (β prices : ℕ → ℝ) (g : ℝ) (k : ℤ) (R : ℝ) (d : ℕ) :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
    ∃ T : Tower β prices g k (scale R n/4) 4 4,
      ∃ᶠ i in atTop, Grouped (atUnit T i) d δ

theorem ClassTest.cuts (v : ClassTest β prices g k R d) :
    Often β prices g k R d := by
  intro δ h
  filter_upwards [v δ h] with n w
  obtain ⟨T,e⟩ := w
  exact ⟨T,e.mono fun _ b => b.balance⟩

theorem actual (l : ℕ) :
    ∃ β : ℕ → ℝ, (∀ i, 0 < β i) ∧ Tendsto β atTop (𝓝[>] 0) ∧
      (∀ R x y, Nonempty (Tower β (truePrice β 1 l) 1 l R x y)) ∧
      ∀ d R, 0 < d → 0 < R →
        (Often β (truePrice β 1 l) 1 l R d ∨ ClassTest β (truePrice β 1 l) 1 l R d) →
          ∃ α, Ranked l d α := by
  obtain ⟨P,β,h,_,j,e,a,t,_⟩ := calibrated_gap.{0} (l:ℤ) one_pos
  refine ⟨β,j,e,t,fun _ _ u c v => ?_⟩
  exact ((v.elim id ClassTest.cuts).pins h one_pos a j e c u).clovers h

#print axioms ClassTest.cuts
#print axioms actual

end YMCS.Five.Exterior.Slab.SquareSequence
