import RepeatMarked
import CoupledDomain
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open WilsonFree
namespace Repeated
variable {ε : ℝ} {U : Field M} {V : Field N} {x : Site M} {y : Site N} {m : ℕ}

def pad (f : Slice.Free l M → ℝ) (i : Edge l M) :=
  if h : Slice.marked l M i then 1 else f ⟨i,h⟩

lemma padded (f : Slice.Free l M → ℝ) : (∏ i, f i) = ∏ i, pad f i := by
  have e := Fintype.prod_subtype_mul_prod_subtype (Slice.marked l M) (pad f)
  have x : (∏ i : Fixed l M, pad f i.val) = 1 := prod_eq_one fun i _ =>
    dif_pos i.property
  have y : (∏ i : Slice.Free l M, pad f i.val) = ∏ i, f i :=
    prod_congr rfl fun i _ => dif_neg i.property
  rw [x,y,one_mul] at e
  exact e

lemma Double.replicate (a : Double M N) (f : Slice.Free l M → ℝ) :
    (∏ j : Slice.Free l N, f (a.slot j)) = (∏ i, f i)^2 := by
  rw [padded (fun j => f (a.slot j)),padded f,Fintype.prod_prod_type,Fintype.prod_prod_type,
    ← (a.finer l).product (fun x => ∏ i, pad f (x,i))]
  refine prod_congr rfl fun x _ => prod_congr rfl fun i _ => ?_
  by_cases h : Slice.marked l N (x,i)
  · simp only [pad,dif_pos h,dif_pos ((a.marked _ _).mpr h)]
  · have q := mt (a.marked x i).mp h
    simp only [pad,dif_neg h,dif_neg q]
    rfl

lemma Double.jac (a : Double M N) (X : Modes l M) :
    Angular.jac (X ∘ a.slot) = Angular.jac X ^ 2 :=
  a.replicate (fun i => Angular.weight (X i))

lemma Double.charge (a : Double M N) {A : Field (fine l M) → ℝ} {D₀ : Field (fine l N) → ℝ}
    (h : ∀ U, D₀ ((a.finer l).copy U) = 2*A U) (β τ : ℝ) (V : Field M) (U : Field (fine l M)) :
    Vacuum.charge l N β τ D₀ (a.copy V) ((a.finer l).copy U) =
      2 * Vacuum.charge l M β τ A V U := by
  rw [Vacuum.charge,Vacuum.charge,h,a.distance]
  ring

end Repeated

end
end YMCS.Torus.Vacuum.Forest
