import PeakClearWilson
/-!
# The cost of the two model comparisons is paid on the shell scale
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

def Holds (o : Site M) (h R b c : ℝ) (U : Field M) (A₀ : Field M → ℝ) :=
  ∀ W, Edit o h R b c U W → A₀ U ≤ A₀ W + h^8

def LocalFloor (o : Site M) (h R b c q : ℝ) (A₀ : Field M → ℝ) :=
  ∀ W, Edit o h R b c 1 W → q*energy W ≤ A₀ W - A₀ 1

lemma flat_blank (P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)) (h : ℝ) :
    flatAction P h 1 = 0 := by
  have e : dual (1 : Field M) h = 0 := funext fun i => funext fun x => vacuum_dual h x i
  simp [flatAction,e,quadratic,form,pairing,pair]

theorem saving (hh : 0 < h) (hs : h ≤ 1) (hz : 1 ≤ s) (fee : 2*J*h ≤ 1)
    (floor₀ : LocalFloor o h R b c q A₀) (stable : Holds o h R b c U A₀)
    (copy : Edit o h R b c 1 Y₀) (clear : Edit o h R b c U W)
    (at₀ : Compares P o h R b c J 1 A₀) (atU : Compares P o h R b c J U A₀)
    (split₀ : quadratic P h (dual Y₀ h) + quadratic P h (dual W h) -
      quadratic P h (dual U h) ≤ K*s^2) :
    q*energy Y₀ ≤ h*((K+2)*s^2) := by
  have p := at₀ _ copy
  have z := atU _ clear
  rw [flat_blank,sub_zero] at p
  unfold flatAction at p z
  have low : h^8 ≤ h := pow_le_of_le_one hh.le hs (by decide)
  have su : 1 ≤ s^2 := one_le_pow₀ hz
  linarith only [p,z,floor₀ _ copy,stable _ clear,low,mul_le_mul_of_nonneg_left split₀ hh.le,
    mul_le_mul_of_nonneg_right fee hh.le,mul_le_mul_of_nonneg_left su hh.le]

#print axioms flat_blank
#print axioms saving

end YMCS.Peak.Lattice
