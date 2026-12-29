import QuantizedMesh

/-!
# Closed matrix realizability survives the fixed torus limit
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

theorem fixed (f : Replicas.Profile l F₀) (S : Sizes a c d t v) (e : v = t+t)
    (h : ∀ i, Short c (W i)) (g : ∀ i, Short c (Z i))
    (x : W o = empty) (y : Z o = empty) (j : 0 ≤ H)
    (w : FourStrip.Safe a v d t W) (z : FourStrip.Safe a v d t Z) (u : Ready a d t W Z) :
    Quantize.Fits o
      (Quantize.rate (H^2/bill F₀ a a t v) (family l W (periods a a v) 0 0))
      (Quantize.rate H (family l Z (periods a a t) ((d:ℝ)/3) ((d:ℝ)/3)))
      (Quantize.rate (H^3/bill F₀ a a t v/bill F₀ a a v a) (jointFixed l a d t W Z)) := by
  haveI := BoxControl.fine_live
  have k := common S e h g x y l j
  obtain ⟨p,b,c₁,r,q⟩ := S
  have v₁ : 0 < v := by omega
  have t₁ : 0 < t := by omega
  have a₁ : 0 < a := by omega
  have i := toll_limit f a₁ a₁ t₁ (show t < v by omega)
  have m := toll_limit f a₁ a₁ v₁ (show v < a by omega)
  have n : bill F₀ a a t v ≠ 0 := (Real.exp_pos _).ne'
  have s : bill F₀ a a v a ≠ 0 := (Real.exp_pos _).ne'
  exact Quantize.Fits.pass (tendsto_const_nhds.div i n) tendsto_const_nhds
    ((tendsto_const_nhds.div i n).div m s)
    (FourStrip.base_limit l a₁ v₁ w.1) (FourStrip.far_limit l a₁ t₁ b z.2)
    (joint_limit l a₁ b t₁ u) k

#print axioms fixed

end YMCS.Marked.InfiniteBox.Quantized
