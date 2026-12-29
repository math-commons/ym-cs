import QuantizedSeparate

/-!
# Common Gram realization of the stationary state, its product and unit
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

open Multiples (Packet Represents merge merge_rel reorder representation)
variable [CompleteSpace E]
variable {R₀ : E →L[ℂ] E →L[ℂ] E}

theorem full (f : Replicas.Profile l F₀) (a : Fast (Stress.rect F₀) z d (pref d) μ)
    (b : 0 < d) (v : 0 < μ) (p : Theory l A φ) (e : Represents A φ R₀)
    (x : W o = empty) :
    Quantize.Fits o (Quantize.rate d (projected A φ W)) (Quantize.rate d (projected A φ W))
      (Quantize.rate d (mulTable R₀ (rows A φ W) (rows A φ W))) := by
  have s : Scalar l d := ⟨_,_,_,_,f,b,le_rfl,v,a⟩
  refine Quantize.Fits.pass (L:=atTop (α:=ℕ))
    (D':=fun _ => mulTable R₀ (rows A φ W) (rows A φ W))
    tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
    (centered_front s p W) (centered_back s p W) (fun _ _ => tendsto_const_nhds) ?_
  filter_upwards [short_both W] with n i
  have t := separated f a b v p e i.1 i.2
    (o:=o) (no_points _ (by unfold FourStrip.centered;rw [x];rfl))
    (no_points _ (by unfold shiftedEnd;rw [x];rfl))
  have j : rows A φ (FourStrip.centered W n) = rows A φ W := by
    funext i
    simp only [rows,FourStrip.centered,← p.shifts.2,Inertia.proj_time]
  have k : rows A φ (shiftedEnd W n) = rows A φ W := by
    funext i
    simp only [rows,shiftedEnd,← p.shifts.2,Inertia.proj_time]
  rwa [shifted_back,j,k] at t

#print axioms full

end YMCS.Marked.InfiniteBox.Quantized
