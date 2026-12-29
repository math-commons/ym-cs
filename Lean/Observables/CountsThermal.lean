import CornerPrice
import LatticeCooling

/-!
# Exterior moments of a trace known only at integer times of at least two
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Counts
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked
open Slab.AlongTime
open Slab.AlongTime.Lattice (density_bounds)
open Stress (TwoStep leafLog bareList bare_valid unitWeight normalize_sum)
variable {β ε α B C L R η μ z M : ℝ} {k : ℤ} {l d : ℕ}
variable {n j m t s x y a b c i r h K : ℕ}
variable {X D Y : ℕ → ℝ} {P : Period → ℝ} {q : Mesh 1}
variable {G : ℕ → ℕ → ℝ}

def weights (X : ℕ → ℝ) (t : ℕ) := fun i => unitWeight X i ^ t

lemma valid (v : TwoStep D X) (p : 2 ≤ t) : UnitList (weights X t) := by
  refine ⟨fun i => pow_nonneg (div_nonneg (v.1 i) v.top.le) _,?_,fun i j w => ?_,
    (normalize_sum v p).summable⟩
  · simp [weights,unitWeight,v.top.ne']
  exact pow_le_pow_left₀ (div_nonneg (v.1 _) v.top.le)
    (div_le_div_of_nonneg_right (v.2.1 w) v.top.le) _

lemma cool (v : TwoStep D X) (p : 2 ≤ t) (r : ℕ) :
    u (weights X (2*t)) (r+1) ≤ u (weights X t) (r+1)^2 := by
  rw [show weights X (2*t) = (fun i => weights X t i ^ 2) by
    funext i; simp only [weights,← pow_mul,mul_comm t]]
  exact u_square (valid v p) _

lemma moment (v : TwoStep D X) (p : 2 ≤ t) (h : 0 < m) :
    moments (weights X t) m = exp (D (m*t)) / (X 0 ^ t)^m := by
  have k := p.trans (Nat.le_mul_of_pos_left _ h)
  simp only [moments,weights,← pow_mul,Nat.mul_comm t m]
  exact (normalize_sum v k).tsum_eq

lemma copies (v : TwoStep D X) (p : 2 ≤ t) (h : 0 < m) : D (m*t) ≤ m*D t := by
  have e := (density_bounds v p (Nat.le_mul_of_pos_left t h)).1
  push_cast at e
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < t)
  linarith only [e]

#print axioms valid
#print axioms cool
#print axioms moment
#print axioms copies

end YMCS.Five.Exterior.Counts
