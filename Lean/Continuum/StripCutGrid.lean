import StripCutDegree
/-! Work at a fixed physical spatial rectangle. A panel uses one coupling, one polynomial degree and one eigenbasis for every time. -/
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

def ticksAt (α : ℕ → ℝ) (R t : ℝ) (i : ℕ) := (roundSize (t*R) (α i)).val

def reading (α : ℕ → ℝ) (R t : ℝ) (i : ℕ) := α i / R * ticksAt α R t i

lemma positive_ticks (α : ℕ → ℝ) (R t : ℝ) (i : ℕ) : 0 < ticksAt α R t i :=
  (roundSize (t*R) (α i)).pos

lemma reading_limit (p : ∀ i, 0 < α i) (e : Tendsto α atTop (𝓝[>] 0))
    (r : 0 < R) (q : 0 < t) : Tendsto (reading α R t) atTop (𝓝 t) := by
  have u := (round_side p e (mul_pos q r)).div_const R
  rw [mul_div_cancel_right₀ _ r.ne'] at u
  exact u.congr' (.of_forall fun i => by unfold reading ticksAt; ring)

lemma enough_ticks (p : ∀ i, 0 < α i) (r : 0 < R) (t : ℝ) :
    ∀ᶠ i in atTop, ticksAt α R t i ≤ ticksAt α R i i := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t)] with i h
  exact Nat.succ_le_succ (Nat.floor_mono (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right h r.le) (p i).le))

structure Tower (α w : ℕ → ℝ) (g : ℝ) (k : ℤ) (R x y : ℝ) where
  degree : ℕ → ℕ
  panel : ℕ → Panel
  high : ∀ i, i ≤ degree i
  read : ∀ i, Reads (panel i) (beta g (α i)) k (ticksAt α R x i) (ticksAt α R y i) (degree i)
  close : ∀ i, Accurate (beta g (α i)) k (ticksAt α R x i) (ticksAt α R y i) (w i)
    (ticksAt α R i i) (1/((i:ℝ)+1)) (degree i)

def Tower.list (T : Tower α w g k R x y) (i : ℕ) :=
  weights (T.panel i) (price (ticksAt α R x i) (ticksAt α R y i) (w i)) (α i/R)

theorem towers (p : ∀ i, 0 < α i) (q : 0 < g) (w : ℕ → ℝ) (k : ℤ) (R x y : ℝ) :
    Nonempty (Tower α w g k R x y) := by
  have b (i : ℕ) : 0 ≤ beta g (α i) := (div_pos (by norm_num) (mul_pos (p i) q)).le
  choose j H t using fun i => choose_degree (b i) k (ticksAt α R x i) (ticksAt α R y i)
    (w i) (ticksAt α R i i) i (show (0:ℝ) < 1/((i:ℝ)+1) by positivity)
  exact ⟨j,H,fun i => (t i).1,fun i => (t i).2.1,fun i => (t i).2.2⟩

lemma Tower.approx (T : Tower α w g k R x y) (p : ∀ i, 0 < α i) (r : 0 < R) (t : ℝ) :
    ∀ᶠ i in atTop, dist (traceAt (T.list i) (reading α R t i))
      (exp (ShortTrace.normalized (beta g (α i)) k (w i)
        (raster (t*R) (x*R) (y*R) α 1 i))) < 1/((i:ℝ)+1) := by
  filter_upwards [enough_ticks p r t] with i a
  rw [Tower.list,reading,(T.read i).exact (positive_ticks _ _ _ _) (div_pos (p i) r),
    raster,one_mul]
  exact T.close i _ (positive_ticks _ _ _ _) a

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
