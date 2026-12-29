import StripCutMixPSD
import StripCutApprox
/-! One degree and one transfer panel per mesh for every ordered pair of slice masks. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Mixed
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open ObservationGrid (cell roundSize raster round_side Candidate Profile)
open Vacuum.Forest (count)
open scoped Classical
variable {H : Panel} {c δ : ℝ} {m : ℕ}

variable {g β : ℝ} {k : ℤ} {A B : ℕ} {α w : ℕ → ℝ} {G : Period → ℝ}

open Matrix MeasureTheory
open scoped ComplexOrder ComplexConjugate MatrixOrder
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
variable {N : Shape} {I J : Type} [Fintype I] [Fintype J]

variable {T : Tower α w g k R x y} {U : ℕ → Tests α R x y}
    {P : ℕ → ℕ → MatrixEntries} {Q : ℕ → MatrixEntries} {M₁ M₂ : ℕ → ℕ}

lemma choose_mixed (p : 0 ≤ β) (k : ℤ) (A B : ℕ) (c : ℝ) (N i : ℕ) (q : 0 < ε) :
    ∃ (j : ℕ) (H : Panel), i ≤ j ∧ Reads H β k A B j ∧ Accurate β k A B c N ε j ∧
      Realizes H β k A B j ∧ SmallError β k A B N ε j := by
  obtain ⟨j,v,l,y⟩ := ((eventually_ge_atTop i).and
    ((accurate_eventually p k A B c N q).and (small_error p k A B N q))).exists
  obtain ⟨H,u,a⟩ := realize p k A B j
  exact ⟨j,H,v,u,l,a,y⟩

structure Admissible (T : Tower α w g k R x y) : Prop where
  test : ∀ i, Realizes (T.panel i) (beta g (α i)) k (ticksAt α R x i) (ticksAt α R y i) (T.degree i)
  small : ∀ i, SmallError (beta g (α i)) k (ticksAt α R x i) (ticksAt α R y i)
    (ticksAt α R i i) (1/((i:ℝ)+1)) (T.degree i)

theorem mixed_exists (p : ∀ i, 0 < α i) (q : 0 < g) (w : ℕ → ℝ) (k : ℤ) (R x y : ℝ) :
    ∃ T : Tower α w g k R x y, Admissible T := by
  have b (i : ℕ) : 0 ≤ beta g (α i) := (div_pos (by norm_num) (mul_pos (p i) q)).le
  choose j H t using fun i => choose_mixed (b i) k (ticksAt α R x i) (ticksAt α R y i)
    (w i) (ticksAt α R i i) i (show (0:ℝ) < 1/((i:ℝ)+1) by positivity)
  exact ⟨⟨j,H,fun i => (t i).1,fun i => (t i).2.1,fun i => (t i).2.2.1⟩,
    fun i => (t i).2.2.2.1,fun i => (t i).2.2.2.2⟩


def dataTable (g : ℝ) (k : ℤ) (U : ℕ → Tests α R x y) (i m n : ℕ) : Table :=
  exactTable (beta g (α i)) k (fun l => U l i) m n

def draft (T : Tower α w g k R x y) (U : ℕ → Tests α R x y) (i m n : ℕ) : Table :=
  fun l r => approxEntry (beta g (α i)) k (T.degree i) (U l i) (U r i) m n

end Mixed

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
