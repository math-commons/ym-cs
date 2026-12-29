import SquareMesh
import ProbeChoice
import BinFit
import JensenBoxes
/-!
# From the three absolute readings to the original Wilson fit
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

open Torus.ShortTrace ConvexMesh
namespace SingleCut

variable {B : Schedule} {l j r d : ℕ} {a : ℝ}

def window (r : ℕ) := allowance (pAt r)/512

def Ready (h r : ℕ) := pAt r ≤ h*2 ∧ qAt r ≤ h*2

lemma ready (B : Schedule) (r : ℕ) : ∀ᶠ j in atTop, Ready (B.count j) r := by
  have a : Tendsto B.count atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_left _ (two_pos.trans_le B.many))
      (tendsto_pow_atTop_atTop_of_one_lt B.grows)
  filter_upwards [a.eventually (eventually_ge_atTop (pAt r)),
    a.eventually (eventually_ge_atTop (qAt r))] with j h g
  exact ⟨by change pAt r ≤ B.count j at h; omega,by change qAt r ≤ B.count j at g; omega⟩

theorem window_power (z : d ≤ r) (u : Ready (B.count j) r)
    (v : ThreeNear (origin (B.signedGrid l j a) (B.count j)) d (window r))
    {t x y : ℕ} (i : 1 ≤ t) (i' : t ≤ 3) (k : 1 ≤ x) (k' : x ≤ 3) (m : 1 ≤ y) (m' : y ≤ 3) :
    |exp (B.four.logs l j (t,x,y)-(a*64)*vol (t,x,y))-d| ≤ tolerance r/256 := by
  have w := (B.block l j a).all (choices z) v u.1 u.2 i i' k k' m m'
  rwa [B.sample_four l j a i k m,exact_price] at w

theorem window_fit (p : 0 < d) (z : d ≤ r) (u : Ready (B.count j) r)
    (v : ThreeNear (origin (B.signedGrid l j a) (B.count j)) d (window r)) :
    Fit (B.four.logs l j) r := by
  apply fit_from_power (a:=a*64) p z
  intro s b
  rcases b with rfl|rfl|rfl|rfl|rfl <;>
    exact window_power z u v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end SingleCut

#print axioms SingleCut.ready
#print axioms SingleCut.window_power
#print axioms SingleCut.window_fit

end FiveBox
end YMCS.Marked.FiniteLevel
