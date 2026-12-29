import CellOrigin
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

open Vacuum.Forest.Coupling Vacuum.Comparison Bridge.Chart Vacuum.Forest
variable {N D : Shape} {β : ℝ} {K : ℤ} {m : ℕ} {f : Test N} {g : Test D}
    {x : Site N} {y : Site D}

def load (x : Site N) (m : ℕ) (U : Input) : Field N := fun a =>
  let b := Function.invFun (insertAt (n := m) x) a
  U ((fun i => (b.1 i).val),b.2)

def common (x : Site N) (m : ℕ) (f : Test N) : Probe :=
  ⟨fun U => f.w (load x m U), f.meas.comp (by unfold load; fun_prop),
    fun _ => f.lo _, fun _ => f.hi _⟩

lemma contained (x : Site N) (f : Test N) (h : 2*m < r) (d : Axis) :
    block r d (common x m f) := by
  intro U V a
  have e : load x m U = load x m V := by
    funext b
    let p := Function.invFun (insertAt (n := m) x) b
    have q := (p.1 d).isLt
    exact a (fun i => (p.1 i).val) p.2 (by omega) (fun _ => by omega)
  simp only [common,e]

def offset (x : Site N) (m : ℕ) : Site N := fun i => x i - m

lemma matched (p : Tall (2*m+1) N) (x : Site N) (y : Site D) (V : Field D) :
    Match x y m (load x m (input (Rigid.slide (offset y m) V))) V := by
  apply agree
  funext a
  simp only [Function.comp_apply,load,Function.leftInverse_invFun (embed x p) a,input,
    Rigid.slide]
  unfold insertAt
  congr 2
  funext i
  change ↑(a.1 i).val + (y i - m) = y i + ↑(a.1 i).val - m
  abel

end Chart

end Bridge

end
end YMCS.Torus
