import WatchToll
/-!
# A product comparison uniform in every parallel spatial history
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

namespace Watch
open Pulse Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

variable {β A B c D : ℝ} {k : ℤ} {f g u v : Field N → ℂ}
open Vacuum.Forest
variable {S : Finset (Place N)} {s t : ℝ}

variable {i : Axis} {H : List (Layer N i)}
structure WithLayers {i : Axis} (H : List (Layer N i)) (β : ℝ) (k : ℤ) (c : ℝ) (S : Finset (Place N))
    (f g : Field N → ℂ) (A s : ℝ) : Prop where
  left : Budget f A
  right : Budget g A
  bound : ∀ {h : Field N → ℂ} {C : ℝ}, Budget h C →
    ‖combine H S β k (fun U => f U * h U) - combine H S β k (fun U => g U * h U)‖ ≤
      (s*A*C) * (Real.exp (c*S.card) * ‖Z N β k‖)

lemma WithLayers.single (d : EvenBox N) (p : Prices 1 D) (b : 4 ≤ β)
    (w : Mirror.Funded N β k D c) (S : Finset (Place N))
    (a : Budget f A) (y : Budget g A) (j : Budget (fun U => f U - g U) (s*A)) :
    WithLayers H β k c S f g A s := by
  refine ⟨a,y,?_⟩
  intro h C l
  rw [combine_sub H S β k (a.mul l).cont (y.mul l).cont]
  simp only [← sub_mul]
  exact combine_bound H S d p b w (j.mul l)

lemma WithLayers.mul (a : WithLayers H β k c S f g A s) (b : WithLayers H β k c S u v B t) :
    WithLayers H β k c S (fun U => f U*u U) (fun U => g U*v U) (A*B) (s+t) := by
  refine ⟨a.left.mul b.left,a.right.mul b.right,?_⟩
  intro h C l
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (combine H S β k (fun U => g U*u U*h U)) _).trans ?_
  have x := a.bound (b.left.mul l)
  have y := b.bound (a.right.mul l)
  simp only [← mul_assoc,mul_comm _ (g _)] at y
  simp only [← mul_assoc] at x
  exact (add_le_add x y).trans_eq (by ring)

lemma WithLayers.total (a : WithLayers H β k c S f g A s) :
    ‖combine H S β k f - combine H S β k g‖ ≤ (s*A) * (Real.exp (c*S.card) * ‖Z N β k‖) := by
  have h : Budget (fun _ : Field N => 1) 1 := ⟨zero_lt_one,by simpa using Factor.unit N⟩
  simpa using a.bound h

#print axioms WithLayers.single
#print axioms WithLayers.mul
#print axioms WithLayers.total


end Watch
end YMCS.Torus.WilsonLoop.Time
