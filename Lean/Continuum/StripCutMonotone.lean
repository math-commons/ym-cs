import StripCutExact
/-! On every fixed lattice the exact signed autocorrelation decreases toward the half circle. The proof uses symmetry and the finite second-difference estimate. -/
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

lemma toward_half (F : ℕ → ℕ → ℝ) (s : ∀ m n, F m n = F n m)
    (d : ∀ m n, 2*F (m+1) (n+1) ≤ F (m+2) n + F m (n+2))
    (n m : ℕ) (h : n ≤ m) : F m (n+1) ≤ F (m+1) n := by
  induction m using Nat.strong_induction_on generalizing n with
  | h m ih =>
    rcases Nat.eq_or_lt_of_le h with e|a
    · subst m; exact (s _ _).le
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt a))
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ a) with rfl|b
    · linarith only [d n n,s n (n+2)]
    linarith only [d k n,ih k (Nat.lt_succ_self _) (n+1) b]

theorem exact_decrease (p : 0 ≤ β) (k : ℤ) (u : SliceTest A B)
    (m n d : ℕ) (h : n+d ≤ m) :
    (exactPair β k u m (n+d)).re ≤ (exactPair β k u (m+d) n).re := by
  induction d generalizing n with
  | zero => exact le_rfl
  | succ d ih =>
    rw [show n+d.succ = n+1+d by omega]
    refine (ih (n+1) (by omega)).trans ?_
    exact toward_half (fun i j => (exactPair β k u i j).re)
      (fun i j => congrArg Complex.re (exact_symmetry p k u i j))
      (exact_curvature p k u) n (m+d) (by omega)

def twoGap (β : ℝ) (k : ℤ) (u : SliceTest A B) (m n : ℕ) :=
  (exactPair β k u (m+(n+1)) n).re - (exactPair β k u m (n+(n+1))).re

theorem twoGap_nonneg (p : 0 ≤ β) (k : ℤ) (u : SliceTest A B)
    (m n : ℕ) (h : 2*n+1 ≤ m) : 0 ≤ twoGap β k u m n :=
  sub_nonneg.mpr (exact_decrease p k u m n (n+1) (by omega))

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
