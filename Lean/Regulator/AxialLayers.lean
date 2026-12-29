import CubeEnergy
open Matrix Filter Finset
open scoped Matrix.Norms.L2Operator Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice Comparison YMCS.LatticePaths
noncomputable section
variable {M : Shape} {K R : ℕ} {U V : Field M} {δ r ε : ℝ}
namespace Fold
variable {w : ℕ → ℝ} {x : Site M} {f : Field M → ℂ}

/-- The j-th part is supported inside the (j+1)-cube and quadratic
at the origin. Only the original term, not the individual parts, must
respect changes of representative inside the reserved chart. -/
structure Layers (f : Field M → ℂ) (x : Site M) (r : ℝ) (R : ℕ) (w : ℕ → ℝ) where
  part : ℕ → Field M → ℂ
  invariant : ∀ g V, Small r V → Small (3*r) (rotate g V) → f V = f (rotate g V)
  tail : ∀ K ≤ R, ∀ V, Small (3*r) V →
    ‖f V - ∑ j ∈ range K, part j V‖ ≤ w K * r^2
  local_sq : ∀ j < R, ∀ V, Small (3*r) V → ∀ d : ℝ, 0 ≤ d →
    (∀ y, inner x (j+1) y → ∀ i, op.d (V (y,i)) 1 ≤ d) →
    ‖part j V‖ ≤ w j * d^2

def radius (U : Field M) (x : Site M) (K : ℕ) :=
  ((6*K:ℕ):ℝ) * Real.sqrt (cost U x (6*K+2))

def term (w : ℕ → ℝ) (U : Field M) (x : Site M) (j : ℕ) :=
  w j * radius U x (j+1)^2

lemma radius_nn (U : Field M) (x : Site M) (K : ℕ) :
    0 ≤ radius U x K := by unfold radius; positivity

lemma largest (U : Field M) (x : Site M) (a : 0 < r) (R : ℕ) :
    ∃ K ≤ R, radius U x K ≤ r ∧ (K = R ∨ r < radius U x (K+1)) := by
  let s := (range (R+1)).filter (fun j => radius U x j ≤ r)
  have q : s.Nonempty := ⟨0,by simp [s,radius,a.le]⟩
  let k := s.max' q
  have u : k ∈ s := max'_mem s q
  rw [mem_filter,mem_range] at u
  refine ⟨k,Nat.le_of_lt_succ u.1,u.2,or_iff_not_imp_left.mpr (fun h => ?_)⟩
  by_contra! b
  have m : k+1 ∈ s := mem_filter.mpr ⟨mem_range.mpr (by omega),b⟩
  exact (Nat.not_succ_le_self k) (le_max' _ _ m)
end Fold

end
end YMCS.Torus.Vacuum.Forest
