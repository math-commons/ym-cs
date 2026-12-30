import WOffsetResidual
/-! Average in the direction transverse to one chosen coordinate. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Time.Separation
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Profile
variable {N : Shape} {β : ℝ} {k r n a b : ℕ}

open Profile.Quadrature.Reconstruction
open scoped InnerProductSpace
variable {M : ℕ → Shape} {b₀ : ℕ → ℝ} {θ α γ : ℝ} {u : ℕ → ℤ}
    {v : ∀ i, Plane.Base (M i)}

inductive Projection | first | second

namespace Projection

variable (J : Projection)

def splice {X Y : Type} (x y : X × Y) :=
  match J with
  | first => (x.1,y.2)
  | second => (y.1,x.2)

def normal (x : Area) := match J with
  | first => x.1
  | second => x.2

def side (x : Area) := match J with
  | first => x.2
  | second => x.1

lemma normal_cont : Continuous J.normal := by cases J;exacts [continuous_fst,continuous_snd]

lemma side_cont : Continuous J.side := by cases J;exacts [continuous_snd,continuous_fst]

lemma continuous_slice : Continuous (fun y : Area => J.splice 0 y) := by
  cases J <;> simp only [splice] <;> fun_prop

lemma project (x y : Plane.Base N) :
    chart N (J.splice x y) = J.splice (chart N x) (chart N y) := by cases J <;> rfl

lemma select (x y : Area) :
    J.normal (J.splice x y) = J.normal x ∧ J.side (J.splice x y) = J.side y := by
  cases J <;> exact ⟨rfl,rfl⟩

lemma vanish : J.normal 0 = 0 := by cases J <;> rfl

def cross {X Y : Type} : Equiv.Perm ((X × Y) × (X × Y)) where
  toFun a := (J.splice a.1 a.2,J.splice a.2 a.1)
  invFun a := (J.splice a.1 a.2,J.splice a.2 a.1)
  left_inv x := by cases J <;> rfl
  right_inv x := by cases J <;> rfl

def line (F : UnitAddCircle → ℂ) (D : Plane.Base N → ℂ) (x : Plane.Base N) :=
  probeSum N (fun y => F (J.side y)) (fun y => D (J.splice x y))

theorem integrate_line (f F : UnitAddCircle → ℂ) (D : Plane.Base N → ℂ) :
    probeSum N (fun x => f (J.normal x)) (J.line F D) =
      probeSum N (fun x => f (J.normal x) * F (J.side x)) D := by
  let c := (Fintype.card (Plane.Base N):ℂ)
  let G := fun x : Plane.Base N =>
    f (J.normal (chart N x)) * F (J.side (chart N x)) / c * D x
  have e (x : Plane.Base N) : ∑ _ : Plane.Base N, G x / c = G x := by
    have p : c ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_div_cancel₀ _ p
  change _ = ∑ x, G x
  conv_rhs => arg 2;ext x;rw [← e x]
  simp only [probeSum,line,mul_sum]
  rw [← Fintype.sum_prod_type',← Fintype.sum_prod_type']
  refine Fintype.sum_equiv J.cross _ _ ?_
  rintro ⟨x,y⟩
  change _ = G (J.splice x y) / c
  dsimp only [G,c]
  rw [project,(select J _ _).1,(select J _ _).2]
  ring

end Projection
#print axioms Projection.integrate_line

end YMCS.Torus.WilsonLoop.Time.Separation
