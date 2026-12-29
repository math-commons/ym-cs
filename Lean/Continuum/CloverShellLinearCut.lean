import CloverShellEarly
/-! Pairs of early observables with their reflected conjugates are closed under subtraction. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical ComplexOrder
open Half Reversal LinkRP
variable {r : ℕ} {e : (N 2).val = r+1+r+1} {u v w : ℤ}
variable {F G H : Field N → ℂ}
variable {p : Fin n → Label} {x : Fin n → Site N}
variable {m : ℕ} {q : Fin m → Label} {y : Fin m → Site N}
variable {A B C : ℝ}

structure MirrorPair (e : (N 2).val = r+1+r+1) (F G : Field N → ℂ) : Prop where
  left : Continuous F
  right : Continuous G
  early : ∀ U, F (LinkRP.fill (Bridge.Plane.early e U)) = F U
  image : ∀ U, conj (F (reflectField U)) = G U

variable {J : Field N → ℂ}

lemma MirrorPair.sub (h : MirrorPair e F G) (d : MirrorPair e H J) :
    MirrorPair e (fun U => F U-H U) (fun U => G U-J U) :=
  ⟨h.left.sub d.left,h.right.sub d.right,fun U => by rw [h.early,d.early],
    fun U => by rw [map_sub,h.image,d.image]⟩

def bil (β : ℝ) (k : ℤ) (F G : Field N → ℂ) :=
  expectation β k (fun U => F U * G U)

lemma bil_sub_left (β : ℝ) (k : ℤ) (a : Continuous F) (b : Continuous G) (c : Continuous H) :
    bil β k (fun U => F U-G U) H = bil β k F H - bil β k G H := by
  simp only [bil,sub_mul]
  exact avg_sub (a.mul c) (b.mul c) β k

lemma bil_sub_right (β : ℝ) (k : ℤ) (a : Continuous F) (b : Continuous G) (c : Continuous H) :
    bil β k F (fun U => G U-H U) = bil β k F G - bil β k F H := by
  simp only [bil,mul_sub]
  exact avg_sub (a.mul b) (a.mul c) β k

lemma MirrorPair.cauchy (g : 0 ≤ β) (k : ℤ) (h : MirrorPair e F G) (d : MirrorPair e H J) :
    ‖bil β k F J‖^2 ≤ (bil β k F G).re * (bil β k H J).re := by
  let f : Bool → Field N → ℂ := fun b => if b then F else H
  let z : Bool → Field N → ℂ := fun b => if b then G else J
  have t : ∀ b, MirrorPair e (f b) (z b) := by
    rintro (_|_)
    · exact d
    · exact h
  exact LinkRP.schwarz (link_form e g k f z (fun i => (t i).left) (fun i => (t i).right)
    (fun i => (t i).early) (fun i => (t i).image)) true false

end YMCS.Marked.Shell
end
