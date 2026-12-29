import VolumeNeighborhood

/-!
# Uniform finite size error on compact separated sets
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox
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
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
open BoxControl (priceAt price_limit small cheap)
variable {Z₀ : Period → ℝ} {z : ℝ}
variable {A B D : Beam} {u v M : ℝ}
open Five.Exterior.LimitRank (pref Fast)


variable {E : ℝ} {α : Type} {φ : Filter α} {D₃ : α → Period}
open Variation (factor deviation)

open Corner.Clover (recordAt Growing Batch)
variable {G₁ : α → Mesh 1} {Z₁ : α → Fin m → Axis → ℤ}

open Torus.ObservationGrid (cell)
variable {V₁ W₁ : ℝ}

variable {X Y Z : ℝ}

variable {ξ : Locations m} {U : Set (Locations m)} {Y₀ : α → Locations m}

theorem volume_compact (f : Replicas.Profile l Z₀) (g : Fast (Stress.rect Z₀) z d (pref d) μ)
    (j : 0 < d) (v : 0 < μ) (p : Fin m → Label)
    (c : IsCompact U) (s : ∀ y ∈ U, Function.Injective y) :
    ∃ H : ℝ, 0 ≤ H ∧ VolumeViews l p U μ H := by
  choose V C b using fun y : U => volume_near f g j v p (s y y.property)
  obtain ⟨t,e⟩ := c.elim_finite_subcover V (fun y => (b y).1)
    (fun y a => Set.mem_iUnion.mpr ⟨⟨y,a⟩,(b ⟨y,a⟩).2.1⟩)
  refine ⟨∑ y ∈ t, C y,sum_nonneg fun i _ => (b i).2.2.1,?_⟩
  have a := eventually_all_finset t |>.mpr
    (fun i _ => (show VolumeViews l p (V i) μ (C i) from (b i).2.2.2))
  filter_upwards [a,eventually_gt_atTop 0] with M q r y hy L w
  obtain ⟨i,hi,u⟩ := Set.mem_iUnion₂.mp (e hy)
  obtain ⟨k,o⟩ := q i hi y u L w
  exact ⟨k,o.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (single_le_sum (f:=C) (fun i _ => (b i).2.2.1) hi)
    (zero_le_one.trans (relative_ge r w))) (by positivity))⟩

def VolumeSchedule (φ : Filter α) (D : α → Period) (μ : ℝ) :=
  ∃ M : α → ℝ, Tendsto M φ atTop ∧ (∀ᶠ i in φ, ∀ d, M i ≤ D i d) ∧
    Tendsto (fun i => relativeVolume (D i) (M i) * exp (-(μ/2)*M i)) φ (𝓝 0)

theorem VolumeViews.exhaust (a : VolumeViews l p U μ H) (c : VolumeSchedule φ D₃ μ) :
    ∀ ε > 0, ∀ᶠ i in φ, ∀ y ∈ U, Clear ⟨p,y⟩ (D₃ i) ∧
      dist (physical l ⟨p,y⟩ (D₃ i)) (plane l ⟨p,y⟩) < ε := by
  obtain ⟨M,t,q,h⟩ := c
  have g := h.const_mul H
  rw [mul_zero] at g
  intro ε v
  filter_upwards [t.eventually a,q,g.eventually (gt_mem_nhds v)] with i b u z y e
  obtain ⟨x,j⟩ := b y e _ u
  exact ⟨x,j.trans_lt (by rw [mul_assoc];exact z)⟩

#print axioms volume_compact
#print axioms VolumeViews.exhaust

end YMCS.Marked.InfiniteBox
