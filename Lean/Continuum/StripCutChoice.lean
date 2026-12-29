import StripCutOriginal
/-! Degree selection controls all normalized mask insertions simultaneously on a growing finite range of heights. No uniform rate in the lattice spacing is used. -/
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

def SmallError (β : ℝ) (k : ℤ) (A B N : ℕ) (ε : ℝ) (j : ℕ) :=
  ∀ m : ℕ, m ≤ N → variation β k (dim m A B) j < ε

lemma small_error (p : 0 ≤ β) (k : ℤ) (A B N : ℕ) (q : 0 < ε) :
    ∀ᶠ j in atTop, SmallError β k A B N ε j := by
  have b : ∀ᶠ j in atTop, ∀ m ∈ range (N+1), variation β k (dim m A B) j < ε :=
    (eventually_all_finset _).mpr fun m _ => (variation_limit p k _).eventually (gt_mem_nhds q)
  exact b.mono fun _ h m a => h m (mem_range.mpr (Nat.lt_succ_of_le a))

lemma choose_physical (p : 0 ≤ β) (k : ℤ) (A B : ℕ) (c : ℝ) (N i : ℕ) (q : 0 < ε) :
    ∃ (j : ℕ) (H : Panel), i ≤ j ∧ Reads H β k A B j ∧ Accurate β k A B c N ε j ∧
      Inserts H β k A B j ∧ SmallError β k A B N ε j := by
  obtain ⟨j,v,l,y⟩ := ((eventually_ge_atTop i).and
    ((accurate_eventually p k A B c N q).and (small_error p k A B N q))).exists
  obtain ⟨H,u,a⟩ := signed_inserts p k A B j
  exact ⟨j,H,v,u,l,a,y⟩

structure Physical (T : Tower α w g k R x y) : Prop where
  test : ∀ i, Inserts (T.panel i) (beta g (α i)) k (ticksAt α R x i) (ticksAt α R y i) (T.degree i)
  small : ∀ i, SmallError (beta g (α i)) k (ticksAt α R x i) (ticksAt α R y i)
    (ticksAt α R i i) (1/((i:ℝ)+1)) (T.degree i)

theorem physical_exists (p : ∀ i, 0 < α i) (q : 0 < g) (w : ℕ → ℝ) (k : ℤ) (R x y : ℝ) :
    ∃ T : Tower α w g k R x y, Physical T := by
  have b (i : ℕ) : 0 ≤ beta g (α i) := (div_pos (by norm_num) (mul_pos (p i) q)).le
  choose j H t using fun i => choose_physical (b i) k (ticksAt α R x i) (ticksAt α R y i)
    (w i) (ticksAt α R i i) i (show (0:ℝ) < 1/((i:ℝ)+1) by positivity)
  exact ⟨⟨j,H,fun i => (t i).1,fun i => (t i).2.1,fun i => (t i).2.2.1⟩,
    fun i => (t i).2.2.2.1,fun i => (t i).2.2.2.2⟩

abbrev Tests (α : ℕ → ℝ) (R x y : ℝ) :=
  ∀ i, SliceTest (ticksAt α R x i) (ticksAt α R y i)

def observe (g : ℝ) (k : ℤ) (U : Tests α R x y) (i m n : ℕ) :=
  exactPair (beta g (α i)) k (U i) m n

def duration (α : ℕ → ℝ) (R : ℝ) (i m : ℕ) := α i/R * (m+1:ℕ)

def circumference (α : ℕ → ℝ) (R : ℝ) (i m n : ℕ) :=
  α i/R * height2 (m+1) (n+1)

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
