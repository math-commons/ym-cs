import CellIdentity
import CellHaar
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

namespace Plane
open WilsonSlice
variable {N : Shape} {n : ℕ}

variable (e : (N 2).val = n+1)

abbrev Ribbon (N : Shape) (n : ℕ) :=
  (Fin (n+1) → Links N) × (Fin (n+1) → Line N)

def slices (U : Field N) : Ribbon N n := (links e U,line e U)

def assemble (a : Ribbon N n) : Field N := fun p =>
  let x := (point e).symm p.1
  Fin.lastCases (a.2 x.2 x.1) (fun i => a.1 x.2 (x.1,i)) p.2

lemma restore (a : Ribbon N n) : slices e (assemble e a) = a := by
  apply Prod.ext
  · funext t x
    simp [slices,assemble,links]
  · funext t x
    have h : (2 : Axis) = Fin.last 2 := rfl
    simp only [slices,assemble,line,h,Equiv.symm_apply_apply,Fin.lastCases_last]

lemma rebuild (U : Field N) : assemble e (slices e U) = U := by
  funext p
  rcases p with ⟨x,i⟩
  obtain ⟨⟨a,t⟩,rfl⟩ := (point e).surjective x
  cases i using Fin.lastCases <;>
    simp [assemble,slices,links,line]
  rfl

lemma slices_cont : Continuous (slices e) := by
  unfold slices links line
  fun_prop

lemma assemble_cont : Continuous (assemble e) := by
  apply continuous_pi
  rintro ⟨x,i⟩
  cases i using Fin.lastCases <;> simp only [assemble,Fin.lastCases_last,
    Fin.lastCases_castSucc] <;> fun_prop

abbrev law (N : Shape) (n : ℕ) :=
  (Measure.pi (fun _ : Fin (n+1) => sides N)).prod
    (Measure.pi (fun _ : Fin (n+1) => upright N))

theorem split_law : MeasurePreserving (slices e) (prior N) (law N n) := by
  unfold prior
  haveI : (sides N).IsHaarMeasure := Measure.pi.isHaarMeasure _
  haveI : (upright N).IsHaarMeasure := Measure.pi.isHaarMeasure _
  haveI : (Measure.pi (fun _ : Fin (n+1) => sides N)).IsHaarMeasure := Measure.pi.isHaarMeasure _
  haveI : (Measure.pi (fun _ : Fin (n+1) => upright N)).IsHaarMeasure := Measure.pi.isHaarMeasure _
  haveI : (law N n).IsHaarMeasure := Measure.prod.instIsHaarMeasure _ _
  exact preserve (slices_cont e) rfl (fun _ _ => rfl) (fun a => ⟨_,restore e a⟩)

end Plane

end Bridge

end
end YMCS.Torus
