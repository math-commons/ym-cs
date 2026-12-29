import FlagMetric
/-!
# Testing a spatial holonomy against all the other layers in a signed history
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

open Torus.WilsonLoop Torus.WilsonLoop.Time MomentCap Mirror
open LatticePaths Torus.Vacuum Bridge Torus.WilsonLoop.Average
open scoped Matrix.Norms.L2Operator
namespace Detour
variable {β r d δ : ℝ} {k : ℤ} {e : Place N}

variable {t : Stamp N} {L : List (Layer N 2)}

def layer (t : Stamp N) (f : States N) : Layer N 2 where
  atSite := Plane.join 0 t
  fn U := Average.trace f (slice t U)
  cont := (f.continuous.comp (slice_cont t)).subtype_val.matrix_trace.div_const _
  bound U := by
    let v := f (slice t U)
    change ‖v.val.trace / 2‖ ≤ 1
    rw [norm_div,Matrix.trace_fin_two,Complex.norm_ofNat,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact (norm_add_le _ _).trans ((add_le_add (entry_le v.property 0 0)
      (entry_le v.property 1 1)).trans_eq (by norm_num))
  depends U V h := by
    apply congrArg (Average.trace f)
    funext a
    exact h _ _ rfl ((by decide : ∀ j : Fin 2, j.castSucc ≠ 2) a.2)

def reader (β : ℝ) (k : ℤ) (t : Stamp N) (L : List (Layer N 2)) (f : States N) :=
    expectation β k (Layer.eval (layer t f::L))

def probe (z : EvenBox N) (β : ℝ) (k : ℤ) (t : Stamp N) (L : List (Layer N 2)) :
    Test (States N) :=
  ⟨reader β k t L,fun _ => Layer.expectation_bound z β k _⟩

lemma trace_eq (f : States N) (C : Spatial N) (g : Average.trace f = C.eval)
    (β : ℝ) (k : ℤ) (t : Stamp N) (L : List (Layer N 2)) :
    reader β k t L f = expectation β k (Layer.eval (insertion C t::L)) := by
  unfold reader
  simp only [show Layer.eval (layer t f::L) = Layer.eval (insertion C t::L) from
    funext fun U => congrArg (· * Layer.eval L U) (congrFun g (slice t U))]

lemma read_one (β : ℝ) (k : ℤ) (t : Stamp N) (L : List (Layer N 2)) :
    reader β k t L 1 = expectation β k (Layer.eval L) := by
  unfold reader
  have g : Layer.eval (layer t 1::L) = Layer.eval L := by
    funext U
    simp [layer,Average.trace]
  rw [g]

#print axioms probe
#print axioms trace_eq
#print axioms read_one

end Detour

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
