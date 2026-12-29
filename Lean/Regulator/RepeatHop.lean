import BareDet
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

abbrev Internal := Color × Spin
abbrev SpinBlock := Spin → Spin → ℂ

def advance (U : Field M) (i : Axis) (a : SpinBlock) : Kernel M :=
  Matrix.of fun x y => a x.2.2 y.2.2 * Torus.shift U i x.1 y.1 x.2.1 y.2.1

def plus (i : Axis) : SpinBlock := fun s t => (1-gamma i) s t/2
def minus (i : Axis) : SpinBlock := fun s t => star ((1+gamma i) t s/2)

lemma stencil (U : Field M) :
    dirac U = 1+1-∑ i, (advance U i (plus i) + (advance U i (minus i))ᴴ) := by
  rw [WilsonFree.twice]
  congr 1
  exact sum_congr rfl fun i _ => by
    ext x y
    simp only [WilsonFree.kernel,advance,plus,minus,Matrix.add_apply,conjTranspose_apply,
      of_apply,hop,star_mul,star_star]
    ring

lemma forwards (U : Field M) (i : Axis) (a : SpinBlock) (v : State M → ℂ)
    (x : Site M) (c : Internal) :
    (advance U i a *ᵥ v) (x,c) =
    ∑ d : Internal, a c.2 d.2 * (seam x i * (U (x,i)).val c.1 d.1) * v (step x i,d) := by
  simp [mulVec,dotProduct,Fintype.sum_prod_type,advance,Torus.shift,mul_ite,ite_mul]

lemma backwards (U : Field M) (i : Axis) (a : SpinBlock) (v : State M → ℂ)
    (x : Site M) (c : Internal) :
    ((advance U i a)ᴴ *ᵥ v) (x,c) =
    ∑ d : Internal, star (a d.2 c.2 * (seam (x-Pi.single i 1) i *
      (U (x-Pi.single i 1,i)).val d.1 c.1)) * v (x-Pi.single i 1,d) := by
  have w (z : Site M) : step z i = x ↔ z = x-Pi.single i 1 := by
    rw [eq_sub_iff_add_eq]; rfl
  simp [mulVec,dotProduct,Fintype.sum_prod_type,advance,Torus.shift,w,mul_ite,ite_mul,
    apply_ite star]

end Repeated

end
end YMCS.Torus.Vacuum.Forest
