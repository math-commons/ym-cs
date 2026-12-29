import RegularLayer
/-!
# Wilson covariance including zero eigenvalues
Add the same positive scalar in both frames. The original minors are
continuous at the unperturbed pivot. No inverse is used there.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace Transport
open Matrix Torus.Bridge WilsonSlice
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {I : Type} [Fintype I] [DecidableEq I] {R A B C D : Mat I}

theorem exact_layer (h : Carries R A B) (g : Carries R C D) (p : Special R)
    (a : A.PosSemidef) (b : B.PosSemidef) :
    layer B D * turn Rᴴ = turn Rᴴ * layer A C := by
  let Y (M : Mat I) (s : ℝ) := M + s • (1 : Mat I)
  have y (M : Mat I) : Continuous (Y M) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have e : ∀ s : ℝ, 0 < s →
      layer (Y B s) D * turn Rᴴ = turn Rᴴ * layer (Y A s) C := by
    intro s v
    refine regular ?_ g p (SliceWeight.loosen _ a v).isUnit (SliceWeight.loosen _ b v).isUnit
    apply h.sum
    simp [Carries]
  have z := isClosed_eq ((layer_continuous (y B) (continuous_const (y:=D))).matrix_mul
    (continuous_const (y:=turn Rᴴ))) ((continuous_const (y:=turn Rᴴ)).matrix_mul
      (layer_continuous (y A) (continuous_const (y:=C))))
  have v := z.mem_of_tendsto (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) from
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
    (eventually_mem_nhdsWithin.mono (fun s b => e s b))
  simpa [Y] using v

lemma center_transport (h : Carries R A B) (g : Carries R C D) (p : Special R) :
    Carries R (center A C) (center B D) := by
  have e := ((h.sum (h.star p)).sum g).sum (g.star p)
  unfold Carries at *
  simp only [Torus.Bridge.center,LatticeTrace.spatial,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.one_mul,e]

lemma corner_transport (h : Carries R A B) (g : Carries R C D) (p : Special R) :
    Carries R (corner A C) (corner B D) := by
  have e := h.star p
  have v := g.star p
  unfold Carries at *
  simp only [corner,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,h,e,g,v]

theorem two_hops (h : Carries R A B) (g : Carries R C D) (p : Special R)
    (a : Aᴴ * A = 1) (b : Bᴴ * B = 1) (c : Cᴴ * C = 1) (d : Dᴴ * D = 1) :
    layer (center B D) (corner B D) * turn Rᴴ =
    turn Rᴴ * layer (center A C) (corner A C) :=
  exact_layer (center_transport h g p) (corner_transport h g p) p
    (LatticeTrace.positive A C (-1) a c le_rfl) (LatticeTrace.positive B D (-1) b d le_rfl)

end Transport

#print axioms Transport.exact_layer
#print axioms Transport.center_transport
#print axioms Transport.corner_transport
#print axioms Transport.two_hops

end FiveBox
end YMCS.Marked.FiniteLevel
