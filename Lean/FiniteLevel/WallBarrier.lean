import WallShareLimit
/-!
# If rank fails every fixed wall comparison has a linear aspect-ratio obstruction
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Matrix Finset
open scoped Topology Classical ComplexConjugate MatrixOrder ComplexOrder
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.Bridge Torus.Bridge.Strip WilsonSlice

namespace Wall
variable {X G J : Type} [Fintype J] [TopologicalSpace X] [TopologicalSpace G]

open Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open CapSignal
variable {l n m r M : ℕ} {C : ℝ} {P : Period → ℝ}
variable {b t : ℝ} {Y : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior (thermal)
lemma top_bound (o : 0 < r) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {l n m : ℕ} {P : Period → ℝ} {Y : ℕ → ℝ},
      Candidate 1 l P → ¬ ThermalBound.Scalar l r → aspect n ≤ 1/2 →
      HeatList (fun s => Five.box P (scale (regularGrid m) n) s 2 2) Y →
      ((r:ℝ)+1) * (1-D*aspect n) < mass (Five.Exterior.thermal Y (aspect n)) := by
  obtain ⟨ε,e,h⟩ := positive o
  have u : Tendsto (fun x : ℝ => x/2) atTop atTop := tendsto_id.atTop_div_const two_pos
  have y := (tendsto_exp_neg_atTop_nhds_zero.comp u).const_mul ((r:ℝ)+1)
  rw [mul_zero] at y
  obtain ⟨D,p,j⟩ := ((eventually_ge_atTop 0).and (y.eventually
    (gt_mem_nhds (show 0 < r.factorial * ε by positivity)))).exists
  refine ⟨D,p,?_⟩
  intro l n m P Y a no b q
  by_contra! low
  have k := (AlongTime.Window.standard_iff (l:=l) (r:=r) a).not.mpr no
  apply k
  refine h.population a one_pos (scale_pos (regularGrid m) n)
    ⟨Y,q,(Thin.top_cover q (aspect_pos n) b p low).trans ?_⟩
  rw [neg_div]
  exact le_of_lt j

def barrier (r n : ℕ) (D : ℝ) := 1/((r:ℝ)+1) + D*aspect n

theorem wall_barrier (o : 0 < r) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n in atTop, ∀ l : ℕ, ¬ ThermalBound.Scalar l r →
      ∀ m, ∀ᶠ j in atTop, ¬ wins l n m j (barrier r n D) := by
  obtain ⟨D,d,h⟩ := top_bound o
  have u := (tendsto_nhdsWithin_iff.mp aspect_zero).1.const_mul D
  rw [mul_zero] at u
  refine ⟨D,d,?_⟩
  filter_upwards [aspect_zero.eventually Thin.short,
    u.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n b w
  intro l no m
  rw [← not_frequently]
  intro f
  obtain ⟨P,a,_⟩ := Descent.common_profile (l:ℤ) one_pos
  obtain ⟨Y,q⟩ := (unpriced one_pos a (scale_pos (regularGrid m) n)).lists two_pos two_pos
  have j := h a no b.2 q
  have i : 0 ≤ D * aspect n := mul_nonneg d (aspect_pos n).le
  have c : 0 < barrier r n D := add_pos_of_pos_of_nonneg (by positivity) i
  have t := (mul_lt_mul_of_pos_left j c).trans_le (Wall.share_limit a c f q)
  have y : 2 ≤ (r:ℝ)+1 := by exact_mod_cast (show 2 ≤ r+1 by omega)
  have z : D*aspect n < 1/2 := w
  have v : (r:ℝ)+1 ≠ 0 := by positivity
  unfold barrier at t
  rw [← mul_assoc,add_mul,one_div,inv_mul_cancel₀ v] at t
  have g : 1 ≤ ((r:ℝ)+1) * (1-D*aspect n) := by
    nlinarith only [mul_le_mul_of_nonneg_right y (by linarith : 0 ≤ 1-D*aspect n),z]
  linarith only [t,mul_le_mul_of_nonneg_left g i]

#print axioms top_bound
#print axioms wall_barrier

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
