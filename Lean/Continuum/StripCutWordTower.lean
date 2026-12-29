import StripCutWordGrid
import StripCutMixFreeFixed
/-! One degree per mesh controls all signed products at all admissible lattice heights. -/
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
namespace Words
open Mixed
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

variable {T : Tower α w g k R x y} {d : ℕ → ℕ}
    {P : ℕ → ℕ → MatrixEntries} {Q : ℕ → MatrixEntries} {M₁ M₂ : ℕ → ℕ}

abbrev Probes (α : ℕ → ℝ) (R x y : ℝ) (d : ℕ → ℕ) :=
  ∀ i, Word (ticksAt α R x i) (ticksAt α R y i) (d i)

def period (α : ℕ → ℝ) (R : ℝ) (d : ℕ → ℕ) (i m n : ℕ) :=
  α i/R * size (d i) (m+1) (n+1)

lemma choose_word (p : 0 ≤ β) (k : ℤ) (A B : ℕ) (c : ℝ) (N i : ℕ) (q : 0 < ε) :
    ∃ (j : ℕ) (H : Panel), i ≤ j ∧ Reads H β k A B j ∧ Accurate β k A B c N ε j ∧
      RealizesWords H β k A B j ∧ SmallError β k A B N ε j := by
  obtain ⟨j,v,l,y⟩ := ((eventually_ge_atTop i).and
    ((accurate_eventually p k A B c N q).and (small_error p k A B N q))).exists
  obtain ⟨H,u,a⟩ := realize_words p k A B j
  exact ⟨j,H,v,u,l,a,y⟩

structure Admits (T : Tower α w g k R x y) : Prop where
  test : ∀ i, RealizesWords (T.panel i) (beta g (α i)) k (ticksAt α R x i) (ticksAt α R y i) (T.degree i)
  small : ∀ i, SmallError (beta g (α i)) k (ticksAt α R x i) (ticksAt α R y i)
    (ticksAt α R i i) (1/((i:ℝ)+1)) (T.degree i)

theorem word_exists (p : ∀ i, 0 < α i) (q : 0 < g) (w : ℕ → ℝ) (k : ℤ) (R x y : ℝ) :
    ∃ T : Tower α w g k R x y, Admits T := by
  have b (i : ℕ) : 0 ≤ beta g (α i) := (div_pos (by norm_num) (mul_pos (p i) q)).le
  choose j H t using fun i => choose_word (b i) k (ticksAt α R x i) (ticksAt α R y i)
    (w i) (ticksAt α R i i) i (show (0:ℝ) < 1/((i:ℝ)+1) by positivity)
  exact ⟨⟨j,H,fun i => (t i).1,fun i => (t i).2.1,fun i => (t i).2.2.1⟩,
    fun i => (t i).2.2.2.1,fun i => (t i).2.2.2.2⟩


def measurements (g : ℝ) (k : ℤ) (U : ℕ → Probes α R x y d) (i m n : ℕ) : Mixed.Table :=
  table (beta g (α i)) k (fun l => U l i) m n

def provisional (T : Tower α w g k R x y) (U : ℕ → Probes α R x y d) (i m n : ℕ) : Mixed.Table :=
  fun l r => approxWord (beta g (α i)) k (T.degree i) (U l i) (U r i) m n

lemma height_ok (p : ∀ i, 0 < α i) (r : 0 < R) {i : ℕ}
    (e : period α R d i m n ≤ i) :
    size (d i) (m+1) (n+1) ≤ ticksAt α R i i := by
  have a : α i * (size (d i) (m+1) (n+1):ℝ) ≤ (i:ℝ)*R := by
    unfold period at e
    rwa [div_mul_eq_mul_div,div_le_iff₀ r] at e
  have b : ((size (d i) (m+1) (n+1)):ℝ) ≤ ((i:ℝ)*R)/(α i) := by
    rw [le_div_iff₀ (p i),mul_comm]
    exact a
  exact (Nat.le_floor b).trans (Nat.le_succ _)


end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
