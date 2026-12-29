import CellRelabel
import CellHaarPlane
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

namespace Bridge
open scoped ComplexOrder MatrixOrder
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]

namespace Chart
open Strip
variable {r j k : ℕ} {d e : Axis}

open Plane
variable {N : Shape} {n : ℕ}

def input (U : Field N) : Input := fun a => U ((fun i => (a.1 i : ZMod (N i).val)),a.2)

lemma input_cont : Continuous (input (N := N)) := by
  unfold input
  fun_prop

def ground (N : Shape) (x : Index) : Base N := (x 0,x 1)
abbrev StripAt (N : Shape) (r : ℕ) := Patch (Links N) (Line N) r

def tape (N : Shape) (a : StripAt N r) : Input := fun z =>
  Fin.lastCases (read a.2 (z.1 2) (ground N z.1))
    (fun i => read a.1 (z.1 2) (ground N z.1,i)) z.2

lemma tape_space (a : StripAt N r) (x : Index) (i : Fin 2) :
    tape N a (x,i.castSucc) = read a.1 (x 2) (ground N x,i) := by
  simp only [tape,Fin.lastCases_castSucc]

lemma tape_time (a : StripAt N r) (x : Index) :
    tape N a (x,2) = read a.2 (x 2) (ground N x) := rfl

lemma tape_cont (N : Shape) : Continuous (tape (r := r) N) := by
  apply continuous_pi
  rintro ⟨x,i⟩
  cases i using Fin.lastCases
  · simp only [tape,Fin.lastCases_last]
    exact (continuous_apply _).comp ((read_cont _ _).comp continuous_snd)
  · simp only [tape,Fin.lastCases_castSucc]
    exact (continuous_apply _).comp ((read_cont _ _).comp continuous_fst)

def probe (N : Shape) (r : ℕ) (f : Probe) : Mask (StripAt N r) :=
  f.pull (tape_cont N).measurable

lemma coords (e : (N 2).val = n+1) (x : Index) (h : x 2 < n+1) :
    point e (ground N x,⟨x 2,h⟩) = fun i => (x i : ZMod (N i).val) := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · change clock e ⟨x 2,h⟩ = (x 2 : ZMod (N 2).val)
    have a := ZMod.natCast_zmod_val (clock e ⟨x 2,h⟩)
    rwa [clock_val,eq_comm] at a

end Chart

end Bridge

end
end YMCS.Torus
