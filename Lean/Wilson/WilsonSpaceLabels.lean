import WilsonEnergyWall
import LoopTimeMixedExtend
/-!
# A Hermitian kernel on the full family of tilted Wilson states
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked
variable {W : ℕ → ℕ → ℝ → ℂ}
  (g : JointPositive W) (c : ∀ i j, ContinuousOn (W i j) (Set.Ioo 0 1))


abbrev Point := ℕ × ↥zone

def pair (W : ℕ → ℕ → ℝ → ℂ) (g : JointPositive W)
    (c : ∀ i j, ContinuousOn (W i j) (Set.Ioo 0 1)) (x y : Point) :=
  kernel W g c y.1 x.1 (y.2.val+conj x.2.val)

include g c

theorem positive {I : Type} [Fintype I] (V : I → Point) :
    LinkRP.formPositive (fun i j => pair W g c (V j) (V i)) :=
  kernel_positive (fun i => (V i).1) g c (fun i => (V i).2.val)
    (fun i => (V i).2.2)

theorem hermitian (x y : Point) : pair W g c x y = conj (pair W g c y x) :=
  LinkRP.adjoint_entry (positive g c ![x,y]) 0 1

#print axioms pair
#print axioms positive
#print axioms hermitian
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
