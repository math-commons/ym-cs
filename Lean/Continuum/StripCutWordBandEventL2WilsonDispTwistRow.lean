import StripCutWordBandEventL2WilsonDispTwistLine
/-! Embedding a spatial row in a specified time slice of the periodic three-dimensional field. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
namespace Band
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open MeasureTheory
open scoped Classical ComplexOrder ComplexConjugate MatrixOrder
variable {H : Panel} {m n s d : ℕ} {η κ : ℝ}
namespace Event
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
open MeasureTheory.SignedMeasure
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {ν : SignedMeasure X}
namespace Density
variable {ρ : Measure X} {w g : X → ℝ} {c : ℝ}
namespace Wilson
open Vacuum Vacuum.Slice.Continuation
variable {N : Shape} {ρ : Measure X} {c : ℝ}
namespace Dispersion
variable {J I : Type} [Fintype J]
namespace Twist
open Rectangle Function
variable {β : ℝ}
variable {l : ℕ} (e : (N 2).val = l+1) (t : Fin (l+1)) (x : Plane.Base N) (o : Fin 2)

def row (i : ℕ) : Site N × Axis :=
  (Plane.point e (Rectangle.advance o i x,t),o.castSucc)

lemma row_simple (h : m < (N o.castSucc).val) : Simple (row e t x o) m := by
  intro i p j q y
  have b := (Plane.point e).injective (show Plane.point e (Rectangle.advance o i x,t) =
    Plane.point e (Rectangle.advance o j x,t) from congrArg Prod.fst y)
  have f : Set.InjOn (lineEdge x o) (↑(Finset.range m)) := by
    fin_cases o
    · exact inject_x _ h
    exact inject_y _ h
  exact f p q (Prod.ext (Prod.mk.inj b).1 rfl)

lemma row_flat (i j : ℕ) (a : Axis) (h : a ≠ o.castSucc) :
    (row e t x o i).1 a = (row e t x o j).1 a := by
  change Plane.join (Rectangle.advance o i x) (clock e t) a = Plane.join (Rectangle.advance o j x) (clock e t) a
  fin_cases o <;> fin_cases a <;> first | exact (h rfl).elim | simp [advance_x,advance_y,Plane.join]

lemma row_straight (h : m < (N o.castSucc).val) (z : ∀ a, 1 < (N a).val) :
    Straight (row e t x o) m o.castSucc := by
  refine ⟨row_simple e t x o h,fun _ => rfl,?_⟩
  intro y q a u w
  obtain ⟨i,_,rfl⟩ := mem_image.mp q
  obtain ⟨j,_,v⟩ := mem_image.mp w
  have g := congrFun v a
  rw [Torus.step,Pi.add_apply,Pi.single_eq_same,row_flat e t x o j i a u] at g
  haveI : Fact (1 < (N a).val) := ⟨z a⟩
  exact one_ne_zero (add_left_cancel (show (row e t x o i).1 a + 1 =
    (row e t x o i).1 a + 0 by rw [add_zero]; exact g.symm))

end Twist

end Dispersion

end Wilson

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
