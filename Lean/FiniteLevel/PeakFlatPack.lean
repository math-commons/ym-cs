import PeakFlatHops
/-!
# The inner average uses distinct sites in a periodic ball
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
variable {M : Shape} {h c b r : ℝ} {U : Field M} {x y : Site M} {i j : Axis} {g : SU}
variable {v : Sections M}
variable {V : Axis → Sections M} {δ m : ℝ}
variable {n : ℕ} {t q l : ℝ} {J : Uniform M →ₗ[ℝ] Uniform M} {W : Axis → Uniform M}
open YMCS.Torus.Prediction
variable {F : Axis → Uniform M} {χ ζ : Site M → ℝ} {p : ℝ} {v₀ : Uniform M}
variable {R L s a : ℝ} {ρ : Site M → ℝ} {C : ℝ → Uniform M → ℝ}
variable {A T : Finset (Site M)} {ω : List Axis}
variable {N k u : ℕ}
variable {o : Site M} {d₀ : ℝ}
variable {K G : ℝ} {w : Uniform M}
variable {α β : Type} [Fintype α] [Fintype β]

lemma corner_inj (hh : 0 < h) (wide : Wide M h (n*h)) :
    Function.Injective (corner (n:=n) M) := by
  intro z w e
  funext i
  apply Fin.ext
  have a := congrArg ZMod.val (congrFun e i)
  have b : n ≤ (M i).val := by exact_mod_cast le_of_mul_le_mul_right (wide i) hh
  simpa only [corner,ZMod.val_natCast,Nat.mod_eq_of_lt ((z i).isLt.trans_le b),
    Nat.mod_eq_of_lt ((w i).isLt.trans_le b)] using a

theorem inner_pack (hh : 0 < h) (wide : Wide M h (n*h))
    (w : Uniform M) (x : Site M) (a : Coords n) :
    ∑ b : Coords n, ‖w (x + corner M b - corner M a)‖^2 ≤
      mass (radius h x) (6*(n*h)) w := by
  let g (b : Coords n) := x + corner M b - corner M a
  have inj : Function.Injective g :=
    fun _ _ e => corner_inj hh wide (add_left_cancel (sub_left_inj.mp e))
  have sub : univ.image g ⊆ zone (radius h x) (6*(n*h)) := by
    intro y hy
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    have e := (tent_hops M hh a b).distance (radius_radial hh x) x
    rw [radius_base,zero_add,← add_sub_assoc] at e
    exact mem_filter.mpr ⟨mem_univ _,e.trans_eq (by ring)⟩
  have a₀ := sum_le_sum_of_subset_of_nonneg (f:=fun y => ‖w y‖^2) sub
    (fun _ _ _ => sq_nonneg _)
  rw [sum_image inj.injOn] at a₀
  exact a₀

theorem tent_pack (hh : 0 < h) (hn : 0 < n) (wide : Wide M h (n*h))
    (hb : 0 ≤ b) (e : h^3*mass (radius h x) (6*(n*h)) w ≤ (n*h)^3*b^2) :
    ‖tentMean n w x‖ ≤ b := by
  letI : NeZero n := ⟨hn.ne'⟩
  apply bary_le
  intro a
  have d := (bary_sq _).trans (inner_pack hh wide w x a)
  rw [show Fintype.card (Coords n) = n^3 by simp [Coords,Axis],Nat.cast_pow] at d
  apply (sq_le_sq₀ (norm_nonneg _) hb).mp
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((n:ℝ)*h)^3)
  refine le_trans ?_ e
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ h^3))

#print axioms inner_pack
#print axioms tent_pack

end YMCS.Peak.Lattice
