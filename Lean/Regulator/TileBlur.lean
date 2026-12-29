import TileLength
set_option autoImplicit false
open Finset Real
open scoped Classical
namespace YMCS.Torus.Squares
noncomputable section
open Cells Prediction
variable {M N P : Shape} {b l : ℕ} {I J : Type}

/-- A periodic averaging operator at stride b. The sum statement
retains multiplicity when several points in a patch coincide. -/
structure Blur (M N : Shape) (b : ℕ) where
  pos : 0 < b
  E : (Site N → ℝ) →ₗ[ℝ] (Site M → ℝ)
  one : E 1 = 1
  nonneg : ∀ f, (∀ x, 0 ≤ f x) → ∀ y, 0 ≤ E f y
  total : ∀ f, (∑ y, E f y) * (b:ℝ)^3 = ∑ x, f x
  equiv : ∀ i f, shift (d M i) (E f) = E (shift (b • d N i) f)

variable (A : Blur M N b) (B : Blur N P l)

def Blur.id (M : Shape) : Blur M M 1 where
  pos := by decide
  E := LinearMap.id
  one := rfl
  nonneg := fun _ h => h
  total := by simp
  equiv := by simp

lemma Blur.shift_many (i : Axis) (j : ℕ) (f : Site N → ℝ) :
    shift (j • d M i) (A.E f) = A.E (shift ((j*b) • d N i) f) := by
  induction j with
  | zero =>
    have k {R : Shape} (g : Site R → ℝ) : shift 0 g = g := by funext; simp [shift]
    simp [k]
  | succ j ih =>
    have h {Q : Shape} (v w : Site Q) (g : Site Q → ℝ) :
        shift (v+w) g = shift w (shift v g) := by
      funext
      simp only [shift]
      congr 1
      abel
    rw [succ_nsmul,Nat.succ_mul,add_smul,h,h,ih,A.equiv]

def Blur.comp : Blur M P (b*l) where
  pos := Nat.mul_pos A.pos B.pos
  E := A.E.comp B.E
  one := by simp [B.one,A.one]
  nonneg := fun f h => A.nonneg _ (B.nonneg f h)
  total f := by
    simp only [LinearMap.comp_apply,Nat.cast_mul,mul_pow,← mul_assoc,A.total,B.total]
  equiv i f := by rw [LinearMap.comp_apply,A.equiv,B.shift_many]; rfl

theorem Blur.bound (f : Site N → ℝ) :
    L (A.E f) * ((b:ℝ)*√b) ≤ L f := by
  have h (y : Site M) : (A.E f y)^2 ≤ A.E (fun x => f x ^ 2) y := by
    let t := A.E f y
    let g := fun x => f x ^ 2
    have u := A.nonneg (g - (2*t) • f + t^2 • (1 : Site N → ℝ))
      (fun x => by
        simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,g,Pi.one_apply]
        linarith only [sq_nonneg (f x-t)]) y
    simp only [map_add,map_sub,map_smul,A.one,Pi.add_apply,Pi.sub_apply,
      Pi.smul_apply,smul_eq_mul,Pi.one_apply,t,g] at u
    linarith only [u]
  apply le_of_sq_le_sq _ (nn f)
  rw [mul_pow,square,square,mul_pow,sq_sqrt (Nat.cast_nonneg b),← pow_succ,← A.total]
  exact mul_le_mul_of_nonneg_right (sum_le_sum (fun y _ => h y)) (by positivity)

end
end YMCS.Torus.Squares
