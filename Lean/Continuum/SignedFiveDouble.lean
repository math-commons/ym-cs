import SignedFiveMask
/-! Double the time support across an actual reflection plane, then put it back at the origin. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


def offset (N : Shape) (r : ℕ) : Site N := Pi.single 2 ((r+1:ℕ) : ZMod (N 2).val)

def doubled (r : ℕ) (F : Field N → ℂ) (U : Field N) :=
  let V := slide (offset N r) U
  F V * conj (F (reflectField V))

lemma front_position (x : Site N) (a : ∀ i, (x i).val < r) (d : Axis) :
    ((addr (offset N r) x) d).val < 2*r+1 := by
  change (x d + offset N r d).val < _
  by_cases h : d = 2
  · subst d
    rw [offset,Pi.single_eq_same]
    have b := a 2
    rw [← ZMod.natCast_zmod_val (x 2),← Nat.cast_add,ZMod.val_natCast]
    exact lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  rw [offset,Pi.single_eq_of_ne h,add_zero]
  have := a d
  omega

lemma back_position (x : Site N) (a : ∀ i, (x i).val < r) (d : Axis) (i : ℕ) (b : i ≤ 1) :
    ((addr (offset N r) (reflectSite x - Pi.single 2 (i : ZMod (N 2).val) : Site N)) d).val <
      2*r+1 := by
  change ((reflectSite x - Pi.single 2 (i : ZMod (N 2).val) : Site N) d + offset N r d).val < _
  by_cases h : d = 2
  · subst d
    have t := a 2
    have w : (reflectSite x - Pi.single 2 (i : ZMod (N 2).val) : Site N) 2 + offset N r 2 =
        ((r - (x 2).val - i : ℕ) : ZMod (N 2).val) := by
      simp only [Pi.sub_apply,Pi.single_eq_same,offset,reflectSite,Reversal.rev,Half.mirror,
        if_true,Nat.cast_sub (show i ≤ r - (x 2).val by omega),Nat.cast_sub t.le,
        ZMod.natCast_zmod_val,Nat.cast_add,Nat.cast_one]
      abel
    rw [w,ZMod.val_natCast]
    exact lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  have w : (reflectSite x - Pi.single 2 (i : ZMod (N 2).val) : Site N) d + offset N r d = x d := by
    simp only [offset,Pi.sub_apply,Pi.single_eq_of_ne h,reflectSite,Reversal.rev,Half.mirror,
      if_neg h]
    abel
  rw [w]
  have := a d
  omega

lemma Box.double (h : Box r F) : Box (2*r+1) (doubled r F) := by
  have t := (slide_law (offset N r)).measurable
  refine ⟨(h.meas.comp t).mul (continuous_star.measurable.comp
    (h.meas.comp (reflect_cont.measurable.comp t))),?_,?_⟩
  · intro U
    simp only [doubled,norm_mul,RCLike.norm_conj]
    exact mul_le_one₀ (h.small _) (norm_nonneg _) (h.small _)
  intro U V e
  have j : F (slide (offset N r) U) = F (slide (offset N r) V) :=
    h.localize _ _ fun x i a => e _ i (front_position x a)
  have q : F (reflectField (slide (offset N r) U)) = F (reflectField (slide (offset N r) V)) := by
    apply h.localize
    intro x i a
    by_cases z : i = 2
    · subst i
      rw [LinkRP.time,LinkRP.time]
      exact congrArg Inv.inv (e _ _ (fun d => by simpa using back_position x a d 1 le_rfl))
    rw [LinkRP.space _ _ z,LinkRP.space _ _ z]
    exact e _ _ (fun d => by simpa using back_position x a d 0 zero_le_one)
  simp only [doubled,j,q]

lemma translated (β : ℝ) (k : ℤ) (f : Measurable F) (v : Site N) :
    expectation β k F = expectation β k (fun U => F (slide v U)) := by
  have a := slide_law v
  unfold expectation
  congr 1
  conv_lhs => rw [← a.map_eq]
  rw [integral_map a.measurable.aemeasurable]
  · simp only [density_slide]
  rw [a.map_eq]
  exact ((density_continuous β k).measurable.mul f).aestronglyMeasurable

lemma Box.square (h : Box r F) (p : 0 ≤ β) (k : ℤ)
    (e : (N 2).val = m+1+m+1) (g : r ≤ m) :
    ‖expectation β k F‖^2 ≤ ‖expectation β k (doubled r F)‖ := by
  have w (U : Field N) : F (LinkRP.fill (Torus.Bridge.Plane.early e U)) = F U :=
    h.localize _ _ fun x i u => fill_slice e U x i ((u 2).trans_le g)
  have b := reflected_square e p k h.meas h.small w
  rw [translated (F := fun U => F U * conj (F (reflectField U))) β k (h.meas.mul
    (continuous_star.measurable.comp (h.meas.comp reflect_cont.measurable))) (offset N r)] at b
  exact b

end YMCS.Marked.Shell.LocalPhase
end
