import LoopTimeChargeMirror
/-!
# Reflected polynomial histories converge together on the original filter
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

namespace Charge
open scoped NNReal InnerProductSpace
open Grid (Data)
open History
open Polynomial
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (A : Model S E)

variable {I : Type} {G : Grid I} {f : Filter I} {k : ℕ} {t : ℝ≥0}

variable {i m : ℕ}

namespace Presents
variable {A} {x y : E} {F H : ObservableAt G}

lemma basic (u v : History) (h : G.HasLimit f k S) :
    Tendsto (mirror k (observedAt G u) (observedAt G v)) f
      (𝓝 ⟪A.state u,A.state v⟫_ℂ) := by
  rw [A.basis.inner,overlap]
  refine (h.all _).congr fun j => ?_
  simp only [Grid.thermal,Grid.sample,Time.moment,mirror,observedAt,retime_append,
    Time.read_real,reverse,retime_retime,Function.comp_def,id]
  exact congrArg _ (funext (read_append _ _ _))

lemma pairing (h : G.HasLimit f k S) (u : Presents A G x F) (v : Presents A G y H) :
    Tendsto (mirror k F H) f (𝓝 ⟪x,y⟫_ℂ) := by
  induction u with
  | atom a =>
    induction v with
    | atom b => exact basic a b h
    | add v w p q =>
      rw [inner_add_right]
      exact (p.add q).congr fun j => (mirror_add_right _ _ (.atom _) v w).symm
    | scale c v p =>
      rw [inner_smul_right]
      exact (p.const_mul c).congr fun j => (mirror_scale_right _ _ _ _ _).symm
  | add u w p q =>
    rw [inner_add_left]
    exact (p.add q).congr fun j => (mirror_add_left _ _ u w v).symm
  | scale c u p =>
    rw [inner_smul_left]
    exact (p.const_mul _).congr fun j => (mirror_scale_left _ _ _ _ _).symm

end Presents
end Charge

#print axioms Charge.Presents.basic
#print axioms Charge.Presents.pairing

end YMCS.Torus.WilsonLoop.Time
