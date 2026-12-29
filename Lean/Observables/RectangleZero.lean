import RectangleBlock

/-!
# Cooling the degree-p exterior sum at moving input shapes
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare.Rectangle
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}


open Slab LimitRank Torus.ObservationGrid
open YMCS.Marked
variable {P : Period → ℝ} {k : ℤ} {g₂ S z M : ℝ} {l d : ℕ}

variable {N V u B : ℝ} {w : ℕ → ℝ}
variable {m : ℕ}

open Slab.AlongTime.Pressure
open LimitRank (dens)
variable {A D H K a c : ℝ} {G : ι → Box} {v v' : ι → ℝ}

lemma Block.cold (h : Block U G p A D v v') : Vanish U G p D v v' := by
  let B := ceiling A p * (D*D*D)
  have q : (0:ℝ) < 1/4 := by norm_num
  have k := q.trans h.order
  have m := h.order.le.trans h.size
  have a i := k.trans_le (h.left i).1
  have b i := k.trans_le (h.right i).1
  have z i := ((adjusted_trace (h.trace i)).lists (a i) (b i)).choose_spec
  have l := h.limit.mul_const ((exp B / p)^p)
  rw [zero_mul] at l
  have f : Tendsto (fun i => wedge (fun s => adjusted (G i) s (v i) (v' i)) p (1/4))
      (U:Filter ι) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l
    · exact fun i => wedge_nn (z i) q p
    intro i
    dsimp only
    rw [score_recover h.degree_pos,score_adjusted]
    have d := h.bound i le_rfl le_rfl le_rfl m (h.left i).2 (h.right i).2
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (exp_le_exp.mpr d) (by positivity)) _)
      (score_nn ((h.trace i).lists (a i) (b i)).choose_spec q p)
  intro t u
  have j := m.trans (h.dilate u).le
  have d := div_pos (q.trans_le j) q
  have e := f.rpow_const (.inr d.le)
  rw [zero_rpow d.ne'] at e
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds e
    (fun i => wedge_nn (z i) (q.trans_le j) p) (fun i => wedge_cool (z i) q j p)

#print axioms Block.cold

end YMCS.Five.Exterior.OneSquare.Rectangle
