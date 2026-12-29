import PeakLocalBlock
/-!
# A cubic number of accessible sites on sufficiently wide periodic grids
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

def Wide (M : Shape) (h R : ℝ) := ∀ i, R ≤ (M i).val*h

theorem many (hh : 0 < h) (low : 6*h ≤ R) (wide : Wide M h R) :
    ∃ T : Finset (Site M), T.Nonempty ∧ (R/6)^3 ≤ h^3*T.card ∧ ∀ y ∈ T, Reach h R y := by
  have hr : 0 < R := by linarith
  obtain ⟨n,hn,high⟩ := show ∃ n : ℕ, (R/6)/h ≤ n ∧ (n:ℝ) < (R/6)/h + 1 from
    ⟨_,Nat.le_ceil _,Nat.ceil_lt_add_one (by positivity)⟩
  have plus : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) hn
  have hi := mul_lt_mul_of_pos_right high hh
  rw [add_mul,div_mul_cancel₀ _ hh.ne',one_mul] at hi
  have fit : 3*(n*h) ≤ R := by linarith only [low,hi]
  have len (i : Axis) : n ≤ (M i).val := by
    have u : (n:ℝ)*h ≤ (M i).val*h := by linarith only [hr,fit,wide i]
    exact_mod_cast le_of_mul_le_mul_right u hh
  refine ⟨block M n,card_pos.mp ?_,?_,?_⟩
  · rw [block_card len]
    have : 0 < n := by exact_mod_cast plus
    positivity
  · rw [block_card len,Nat.cast_pow,← mul_pow,mul_comm h]
    exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hh).mp hn) _
  intro y a
  obtain ⟨z,b,c⟩ := block_reach hh a
  exact ⟨z,b,c.trans fit⟩

theorem Radial.volume (f : Radial ρ h) (base : ρ x = 0)
    (hh : 0 < h) (low : 6*h ≤ s) (wide : Wide M h s) :
    (s/6)^3 ≤ h^3*(zone ρ s).card := by
  obtain ⟨T,_,large,d⟩ := many hh low wide
  have sub : T.image (fun y => x+y) ⊆ zone ρ s := by
    intro u hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
    have a := Reach.hit f (d y hy) base.le
    rw [zero_add] at a
    exact mem_filter.mpr ⟨mem_univ _,a⟩
  have a := card_le_card sub
  rw [card_image_of_injective _ (add_right_injective x)] at a
  exact large.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast a) (by positivity))

#print axioms many
#print axioms Radial.volume

end YMCS.Peak.Lattice
