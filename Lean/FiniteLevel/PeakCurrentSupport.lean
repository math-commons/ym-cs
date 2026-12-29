import PeakCurrentSize
/-!
# The support cost counts the changed faces once, including the forward boundary
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
open YMCS.Torus.Prediction
variable {M : Shape} {U : Field M} {o x y : Site M} {i j : Axis} {g f : SU}
variable {h t s r a b c l K G L R m q : ℝ} {n N : ℕ}
variable {u v w z : Colour.Triple} {X Y A B : Block}
variable {F : Axis → Uniform M} {V : Axis → Sections M}
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)} {paths : Axis → List (Tap Axis)}
variable {D E H B₀ : Axis → Uniform M} {δ : ℝ}
variable {J d : ℝ} {W : Field M} {A₀ : Field M → ℝ}
variable {χ : Site M → ℝ} {Y₀ : Field M}
variable {g₀ g₁ f₀ f₁ : SU}
variable {T : Finset (Site M)}

def Agrees (T : Finset (Site M)) (U W : Field M) :=
  ∀ x, x ∉ T → ∀ i, W (x,i) = U (x,i)

def CoversFaces (T : Finset (Site M)) (U W : Field M) :=
  ∀ x, x ∉ T → ∀ i, W (x,i) = U (x,i) ∧
    ∀ j, W (Torus.step x j,i) = U (Torus.step x j,i)

lemma CoversFaces.agrees (z : CoversFaces T U W) : Agrees T U W :=
  fun x hx i => (z x hx i).1

theorem CoversFaces.raw_off (z : CoversFaces T U W) (x : Site M) (hx : x ∉ T) (i : Axis) :
    (raw W - raw U) i x = 0 := by
  rw [Pi.sub_apply,Pi.sub_apply,raw,raw,same_dual (z.agrees x hx)
    (fun j k => (z x hx k).2 j),sub_self]

lemma spin_off (e : W (x,i) = U (x,i)) : spin U W i x = 0 := by
  rw [spin,changeLink,e,mul_inv_cancel]
  rw [← norm_eq_zero,← lie_isometry,← project_sine,show (1:SU).val = 1 from rfl,
    sub_self,map_zero,norm_zero]

theorem CoversFaces.curl_off (z : CoversFaces T U W) (x : Site M) (hx : x ∉ T) (i : Axis) :
    rawCurl U (spin U W) i x = 0 := by
  have a (j) := spin_off (z.agrees x hx j)
  have b₁ (j k) := spin_off ((z x hx k).2 j)
  simp only [rawCurl,Shift.curl,Shift.D,inv_one,one_smul,Pi.sub_apply,direct_at,a,b₁,map_zero,
    sub_zero]

lemma bound_support {w : Uniform M} (T : Finset (Site M)) (size : ∀ x, ‖w x‖ ≤ b)
    (off : ∀ x, x ∉ T → w x = 0) : oneMass 1 w ≤ T.card*b := by
  have a := sum_subset (f:=fun x => ‖w x‖) (subset_univ T)
    (fun x _ hx => by rw [off x hx,norm_zero])
  rw [oneMass,one_pow,one_mul,← a]
  exact (sum_le_sum fun x _ => size x).trans_eq (by rw [sum_const,nsmul_eq_mul])

#print axioms CoversFaces.raw_off
#print axioms CoversFaces.curl_off
#print axioms bound_support

end YMCS.Peak.Lattice
