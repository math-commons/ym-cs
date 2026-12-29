import AxisCut

/-!
# Identify both spatial limits with the original stationary product
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Multiples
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
open SpectralPair (Approx Essential)
variable {x' y' z' q : StateWord} {t₀ : ℝ≥0}
variable [CompleteSpace E]
variable {X₁ X₂ Y₁ Y₂ : Packet}
variable {R₀ : E →L[ℂ] E →L[ℂ] E} {b₀ a₀ v₀ : E}

variable {k : Axis} {T₀ : ℝ}

lemma share (s : Scalar l r) (g : Theory l A φ)
    (a : Function.Injective P.pos) (b : Function.Injective D.pos) :
    ∃ Z : ℂ, ∀ k : Axis, Tendsto (fun t => Space.corr l P D (axis k t)) atTop (𝓝 Z) := by
  obtain ⟨U,h⟩ := Space.action g.products
  obtain ⟨_,_,v,q⟩ := scalar_gap s
  obtain ⟨Z,e⟩ := common_tail s h g v (q g) a b
  exact ⟨Z,fun k => (e k).limit v (by simp only [axial]; exact tendsto_id)⟩

theorem along_limit (p : Scalar l r) (g : Theory l A φ) (v : k ≠ 2)
    (x y x' y' : StateWord) :
    Tendsto (fun L => ⟪φ (along k x' y' L),φ (along k x y L)⟫_ℂ) atTop
      (𝓝 ⟪profile A φ y' y,profile A φ x x'⟫_ℂ) := by
  obtain ⟨Z,e⟩ := share p g (pair_inj x.upper x'.upper) (pair_inj y.upper y'.upper)
  let c := InfiniteBox.sign x'.data * InfiniteBox.sign y'.data
  have a := (e 0).const_mul c
  have b : Tendsto (fun L => ⟪φ (merge x' y' L),φ (merge x y L)⟫_ℂ) atTop (𝓝 (c*Z)) := by
    refine a.congr' ?_
    filter_upwards [merge_rel x y,merge_rel x' y'] with L h i
    exact (compare_entry (by decide : (0:Axis) ≠ 2) g h i).symm
  rw [← tendsto_nhds_unique b (merge_limit p g x y x' y')]
  refine ((e k).const_mul c).congr' ?_
  filter_upwards [along_rel v x y,along_rel v x' y'] with L h i
  exact (compare_entry v g h i).symm

#print axioms share
#print axioms along_limit

end YMCS.Marked.InfiniteBox.Multiples
