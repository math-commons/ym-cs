import QuantizedMiddle

/-!
# The three-length realization of stationary products on the plane
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Quantized
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {sites : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open Space
open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {ι : Type} [Fintype ι] {x y : StateWord}

open CrossTrace (Grid Tests Probe Cross earlyPart latePart duo prob)
variable {u v w₀ : ℕ} {β : ℝ}
variable {W Z : Fin m → StateWord} {M : Grid m}

open FourStrip
open Quantize (Pairs Table)
variable {o : Fin m}

variable [CompleteSpace E]

theorem plane_data (f : Replicas.Profile l F₀) (a : Fast (Stress.rect F₀) z d (pref d) μ)
    (b : 0 < d) (v : 0 < μ) (p : Theory l A φ)
    (h : ∀ i, Short (third c) (W i)) (g : ∀ i, Short (third c) (Z i))
    (x : W o = empty) (y : Z o = empty) :
    Quantize.Fits o (Quantize.rate d (FourStrip.front l W)) (Quantize.rate d (back l (third c) Z))
      (Quantize.rate d (middle A φ g W)) := by
  have s : Scalar l d := ⟨_,_,_,_,f,b,le_rfl,v,a⟩
  have u := small_limit a b v
  have w := big_limit a b v
  have i : (d:ℝ) ≠ 0 := by positivity
  have k := (tendsto_const_nhds (x:=(d:ℝ)^2)).div u i
  have j := ((tendsto_const_nhds (x:=(d:ℝ)^3)).div u i).div w i
  rw [show (d:ℝ)^2/d = d by field_simp] at k
  rw [show (d:ℝ)^3/d/d = d by field_simp] at j
  refine Quantize.Fits.pass k tendsto_const_nhds j
    (D':=fun n => jointFixed l (large n) (slide c n) (third n) W Z)
    (near_limit s W) (far_limit s g) (middle_limit s p g W) ?_
  filter_upwards [parts c,safe h,safe g,ready g W] with n r u t e
  exact fixed f r rfl h g x y (Nat.cast_nonneg d) u t e

#print axioms plane_data

end YMCS.Marked.InfiniteBox.Quantized
