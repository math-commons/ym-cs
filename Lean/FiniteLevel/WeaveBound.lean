import WeaveSplit
/-!
# Norm-one insertions preserve every uniform even trace bound
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.L2Operator
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]
variable [DecidableEq I] {A B C V : Mat I} {i j m n : ℕ}

variable {P : Mat I → Prop} {s t : ℕ}

theorem Run.contract {L K : ℝ} (r : ∀ X, P X → P Xᴴ)
    (l : 0 ≤ L) (d : ∀ X, P X → ‖X‖ ≤ L)
    (base : ∀ X, Run P (n+n) 0 X → ‖trace X‖ ≤ K)
    (a : Run P (n+n) s A) : ‖trace A‖ ≤ K := by
  let W := {p : ℕ × Mat I // Run P (n+n) p.1 p.2}
  let f : Mat I →L[ℂ] ℂ := (Matrix.traceLinearMap I ℂ ℂ).toContinuousLinearMap
  refine Layer.remove (fun p : W => p.val.1) (fun p => ‖trace p.val.2‖)
    (M:=‖f‖ * (L^(n+n)*‖(1:Mat I)‖)) ?_ ?_ ?_ ⟨(s,A),a⟩
  · rintro ⟨⟨t,X⟩,h⟩
    exact (f.le_opNorm X).trans (mul_le_mul_of_nonneg_left (h.bound l d) (norm_nonneg _))
  · rintro ⟨⟨t,X⟩,h⟩ q
    change t = 0 at q
    subst t
    exact base _ h
  · rintro ⟨⟨t,X⟩,h⟩ q
    change 0 < t at q
    obtain ⟨V,Y,v,y,z⟩ := h.rotate q
    obtain ⟨i,j,U,T,e,u,w,b⟩ := y.split (Nat.le_add_right n n)
    rw [Nat.add_sub_cancel_left] at w
    refine ⟨⟨(i+i,Uᴴ*U),(u.adj r).join u⟩,⟨(j+j,Tᴴ*T),(w.adj r).join w⟩,?_,?_⟩
    · change 2 * ‖trace X‖ ≤ _
      rw [z,b]
      exact cut v U T
    · change i+i+(j+j)+2 ≤ 2*t
      change i+j=t-1 at e
      omega

#print axioms Run.contract

end Interlace
end YMCS.Torus.WilsonLoop.Time
