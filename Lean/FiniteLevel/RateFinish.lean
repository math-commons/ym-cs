import RateLate
/-!
# Pass the dilation estimate to the existing square criterion
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Rectangle.Quant
open Torus Torus.ShortTrace Torus.ObservationGrid
open Five Five.Exterior Five.Exterior.LimitRank Five.Exterior.Slab InfiniteBox
open Stress.Time (share scale_list tail_power)
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
variable {l d : ℕ} {S : ℝ}
variable {a b c h p q r u v w : ℝ}

variable {m d₀ A B C H D E G U : ℝ}
theorem Pace.finish (w : Pace a s q E K) (i : a ≤ 2) (h : Trace F) (p : 0 < t)
    (m : 0 < μ) (b : 0 < α) (k : α < μ)
    (u : Room a q E (profile K μ t)) (g : Wins F t a (profile K μ t)) :
    ∃ T, SquareAt F T α := by
  have j := w.dilate.trans_le w.fits
  have v := (tendsto_pow_atTop_atTop_of_one_lt w.dilate).const_mul_atTop p
  obtain ⟨n,r,y,z⟩ := (v.eventually ((late_room K m j).and (late_start K m k))).exists
  have f := one_pos.trans w.dilate
  have e := exit j i h (show 0 < t*s^n by positivity) r (w.iterate u h p m g n)
  exact ⟨_,by positivity,b,e.trans y,e.trans z⟩

theorem Pace.at_rate (w : Pace a s q E K) (i : a ≤ 2) (h : Trace F) (p : 0 < t)
    (b : 0 < α) (z : 0 < v) (k : K+α*t < -log v)
    (u : Room a q E v) (g : Wins F t a v) : ∃ T, SquareAt F T α := by
  let μ := (-log v-K)/t
  have m : α < μ := (lt_div_iff₀ p).mpr (by linarith)
  have e : profile K μ t = v := by
    unfold profile μ
    rw [div_mul_cancel₀ _ p.ne',show -K-(-log v-K) = log v by ring,exp_log z]
  exact w.finish i h p (b.trans m) b m (by rw [e]; exact u) (by rw [e]; exact g)

#print axioms Pace.finish
#print axioms Pace.at_rate
end YMCS.Marked.FiniteLevel.Rectangle.Quant
