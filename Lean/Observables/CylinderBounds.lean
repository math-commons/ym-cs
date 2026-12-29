import CylinderCooling

/-!
# Uniform control of both prices for arbitrarily long time extensions
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}

lemma length_top : Tendsto BoxControl.length atTop atTop :=
  (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<2)).atTop_div_const
    (by norm_num : (0:ℝ)<3)

lemma Cooling.control (h : Cooling Z₀ X Y z d μ C) (p : 0 < d) (v : 0 < μ) :
    ∀ᶠ T : ℝ in atTop, C*exp (-μ*T) ≤ d/2 ∧ ∀ U, T ≤ U →
      |Z (Stress.rect Z₀) z U X Y - d| ≤ C*exp (-μ*T) := by
  have r : (0:ℝ)<d/2 := by positivity
  exact (((exp_fades v C).eventually (gt_mem_nhds r)).mono fun _ b => b.le).and h

theorem Cooling.price (h : Cooling Z₀ X Y z d μ C) (p : 0 < d) (v : 0 < μ) :
    ∀ᶠ T : ℝ in atTop, ∀ u : ℝ, 0 ≤ u →
      |LengthChange.factor Z₀ X Y T (T+u+u)| ≤ 16*(C*exp (-μ*T)) := by
  filter_upwards [h.control p v] with t a
  intro u b
  rw [BoxControl.ratio_identity _ _ _ _ _ z,show (t+(t+u+u))/2=t+u by ring]
  exact BoxControl.ratio (by exact_mod_cast p) a.1 (a.2 _ le_rfl) (a.2 _ (by linarith))
    (a.2 _ (by linarith))

theorem Cooling.pad (h : Cooling Z₀ A.size B.size z d μ C) (p : 0 < d) (v : 0 < μ) :
    ∀ᶠ n in atTop, ∀ u : ℝ, length n ≤ u → weight Z₀ A B n u ≤ (3*(d:ℝ))^2 := by
  filter_upwards [length_top.eventually (h.control p v),eventually_gt_atTop 0] with n a q
  intro u b
  have i := BoxControl.positive q
  rw [weight_eq _ _ _ _ _ z]
  exact (ratio_bound (by exact_mod_cast p) a.1 (a.2 _ le_rfl) (a.2 _ b)
    (a.2 _ (by linarith only [i,b]))).le

#print axioms length_top
#print axioms Cooling.control
#print axioms Cooling.price
#print axioms Cooling.pad

end YMCS.Marked.InfiniteBox.Cylinder
