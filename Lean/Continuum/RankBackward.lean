import RankTail
import RankReverse
/-! A backward inequality for a full heat trace, allowing an exponentially small error from its discarded weights. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

namespace LimitRank
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

variable {d m : ℕ} {S : Spectrum F} {T : ℝ} {I : Set ℝ}

lemma weights_multiple (S : Spectrum F) (z t : ℝ) (hx : 0 < x) (hy : 0 < y)
    (i m : ℕ) :
    weights S z (m*t) x y i = (weights S z t x y i)^m := by
  have w := S.heat x y hx hy
  rw [weights,weights,show z*((m*t)*x*y) = (m:ℝ)*(z*(t*x*y)) by ring,
    exp_nat_mul,div_pow,mul_comm (m:ℝ) t,Real.rpow_mul (w.1 _),rpow_natCast]

def CloseAt (F : Box) (z : ℝ) (d : ℕ) (ε t x y : ℝ) :=
  |Z F z t x y - d| ≤ ε

lemma head_near (p : |Z F z t x y - head S z d t x y| ≤ δ)
    (q : CloseAt F z d ε t x y) : |head S z d t x y - d| ≤ ε+δ := by
  rw [abs_le] at p ⊢
  rw [CloseAt,abs_le] at q
  constructor <;> linarith

def Good (S : Spectrum F) (z : ℝ) (d : ℕ) (δ : ℝ) (I : Set ℝ) :=
  (∀ t ∈ I, 0 < t) ∧
  ∀ t ∈ I, ∀ x ∈ I, ∀ y ∈ I, Pin S z d t x y ∧
    |Z F z t x y - head S z d t x y| ≤ δ ∧ CloseAt F z d 1 t x y

theorem Good.pull (u : Good S z d δ I)
    (a : t ∈ I) (b : x ∈ I) (c : y ∈ I) (q : 32 ≤ m)
    (p : (m:ℝ)*t ∈ I) (l : 2*((m:ℝ)*t) ∈ I)
    (e : CloseAt F z d ε (m*t) x y) (f : CloseAt F z d ε (2*(m*t)) x y) :
    CloseAt F z d (ε/2+2*δ) t x y := by
  have hx := u.1 _ b
  have hy := u.1 _ c
  have w := three S z (u.1 _ a) hx hy
  obtain ⟨k,g,_⟩ := u.2 _ p _ b _ c
  have i := head_near g e
  have j := head_near (u.2 _ l _ b _ c).2.1 f
  have h (r : ℕ) : weights S z (2*(m*t)) x y r = (weights S z t x y r ^ m)^2 := by
    rw [← weights_multiple S z t hx hy]
    simpa using weights_multiple S z (m*t) hx hy r 2
  unfold head at i j
  simp_rw [weights_multiple S z t hx hy] at i
  simp_rw [h] at j
  have o := reverse_head w.nn (d := d) (fun r hr => by
    rw [← weights_multiple S z t hx hy]; exact (k r).mp hr) q i j
  have y' := (u.2 _ a _ b _ c).2.1
  unfold head at y'
  rw [abs_le] at y' o
  rw [CloseAt,abs_le]
  constructor <;> linarith only [y',o]

end LimitRank

end Exterior
end YMCS.Five
end
