import SingleJoint

/-!
# A bound for the excluded population from the first three traces
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}

open Slab LimitRank Torus.ObservationGrid
open YMCS.Marked
variable {P : Period → ℝ} {k : ℤ} {g₂ S z M : ℝ} {l d : ℕ}

variable {N V u : ℝ} {w : ℕ → ℝ}

lemma defect_sum (a : Moments w N V) (i : 0 ≤ u) (b : N ≤ (r+1:ℝ)*(1-u)) :
    (∑' j, w (j+r))*u^2 ≤ N*(exp V-1) := by
  have z : Summable (fun j => w (j+r)) := (summable_nat_add_iff _).mpr a.one.summable
  rw [← a.defect.tsum_eq,← tsum_mul_right]
  refine Summable.tsum_le_tsum_of_inj (fun j => j+r) (fun _ _ h => Nat.add_right_cancel h)
    (fun j _ => mul_nonneg (a.nn j) (sq_nonneg _)) ?_ (z.mul_right _) a.defect.summable
  intro j
  have c : (r+1:ℝ)*w (j+r) ≤ N := by
    calc
      _ = ∑ _ ∈ range (r+1), w (j+r) := by simp
      _ ≤ ∑ k ∈ range (r+1), w k :=
        sum_le_sum fun k p => a.order (by have := mem_range.mp p; omega)
      _ ≤ N := a.one.summable.sum_le_tsum _ (fun k _ => a.nn k) |>.trans_eq a.one.tsum_eq
  have e := le_of_mul_le_mul_left (c.trans b) (by positivity)
  exact mul_le_mul_of_nonneg_left (by nlinarith : u^2 ≤ (w (j+r)-1)^2) (a.nn _)

lemma defect_heat (a : HeatList (fun t => F t x y) X) :
    Moments (fun i => X i * exp (F 1 x y - F 2 x y)) (purityInv F x y) (bend F x y) := by
  let D := exp (F 1 x y - F 2 x y)
  have d : 0 < D := exp_pos _
  have m (j : ℕ) (h : 0 < j) :
      HasSum (fun i => (X i*D)^j) (exp (F j x y + j*(F 1 x y-F 2 x y))) := by
    have t := (a.2.2 j (by exact_mod_cast h)).mul_right (D^j)
    simp only [Real.rpow_natCast] at t
    simp only [mul_pow,exp_add,Real.exp_nat_mul]
    exact t
  refine ⟨exp_pos _,fun i => mul_nonneg (a.1 i) d.le,
    fun _ _ e => mul_le_mul_of_nonneg_right (a.2.1 e) d.le,?_,?_,?_⟩
  · have h := m 1 (by decide)
    norm_num only [pow_one,Nat.cast_one,one_mul] at h
    rwa [show F 1 x y + (F 1 x y - F 2 x y) = 2*F 1 x y-F 2 x y by ring] at h
  · have h := m 2 (by decide)
    norm_num only [Nat.cast_ofNat] at h
    rwa [show F 2 x y + 2*(F 1 x y - F 2 x y) = 2*F 1 x y-F 2 x y by ring] at h
  have h := m 3 (by decide)
  norm_num only [Nat.cast_ofNat] at h
  unfold purityInv bend
  rw [← exp_add,show 2*F 1 x y-F 2 x y+(F 1 x y+F 3 x y-2*F 2 x y) =
    F 3 x y+3*(F 1 x y-F 2 x y) by ring]
  exact h

theorem defect_tail (a : HeatList (fun t => F t x y) X)
    (i : 0 ≤ u) (b : purityInv F x y ≤ (r+1:ℝ)*(1-u)) :
    fraction X r 1 * u^2 ≤ exp (bend F x y) - 1 := by
  have m := defect_heat (F:=F) (x:=x) (y:=y) a
  have h := defect_sum m i b
  have t := a.top
  have q : 0 < exp (F 1 x y - F 2 x y) := exp_pos _
  have p := m.positive
  have c := m.one.tsum_eq
  rw [tsum_mul_right] at h c
  rw [fraction,tail,mass]
  simp only [thermal,rpow_one,tsum_div_const]
  rw [div_div_div_cancel_right₀ t.ne',div_mul_eq_mul_div]
  rw [← c] at h p
  have j := pos_of_mul_pos_left p q.le
  rw [div_le_iff₀ j]
  apply le_of_mul_le_mul_right _ q
  simpa only [mul_assoc,mul_comm,mul_left_comm] using h

#print axioms defect_sum
#print axioms defect_heat
#print axioms defect_tail

end YMCS.Five.Exterior.OneSquare
