import StripCutWordOSInvariant
/-! A nested list of finite tables gives one table on all labels, independent of the window used to read an entry. -/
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
namespace Reconstruct
open MeasureTheory
open scoped ComplexOrder ComplexConjugate Classical InnerProductSpace NNReal
variable {C₀ : ℕ → Law} {m : ℝ}

def Consistent (C : ℕ → Law) :=
  ∀ n b, 0 < b → ∀ i j, (C n).data b i j =
    (C (n+1)).data b (min i n) (min j n)

def jointTable (C : ℕ → Law) (b : ℝ) : Mixed.Table :=
  fun i j => (C (max i j)).data b i j

lemma Consistent.entry (c : Consistent C₀) {i j n : ℕ} (p : 0 < b)
    (u : i ≤ n) (v : j ≤ n) : jointTable C₀ b i j = (C₀ n).data b i j := by
  have h := max_le u v
  clear u v
  induction n,h using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    rw [ih,c n b p,min_eq_left (le_max_left _ _ |>.trans h),min_eq_left (le_max_right _ _ |>.trans h)]

lemma Consistent.truncate (c : Consistent C₀) (n : ℕ) (p : 0 < b) (i j : ℕ) :
    (C₀ n).data b i j = jointTable C₀ b (min i n) (min j n) := by
  rw [c n b p,c.entry p (Nat.le_succ_of_le (min_le_right i n))
    (Nat.le_succ_of_le (min_le_right j n))]

theorem Consistent.spectral (c : Consistent C₀) (w : ∀ n, Spectral (C₀ n).data μ) :
    Spectral (jointTable C₀) μ := by
  intro D z
  obtain ⟨ρ,q⟩ := w (D.sup id) D z
  refine ⟨ρ,q.support,q.gap,fun b p => ?_⟩
  rw [← q.value _ p]
  exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => by
    rw [c.entry p (show i ≤ D.sup id from le_sup (f := id) hi) (show j ≤ D.sup id from le_sup (f := id) hj)]

theorem Consistent.reflect (c : Consistent C₀) : Reflection (jointTable C₀) := by
  intro ι τ p D z
  refine le_of_le_of_eq ((C₀ (D.sup ι)).reflect ι τ p D z) ?_
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [reflectedTable,reflectedTable,c.entry (add_pos (p i) (p j))
    (le_sup (f := ι) hi) (le_sup (f := ι) hj)]

end Reconstruct

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
