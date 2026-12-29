import RayCluster

/-!
# The two orders of large-box limits of each off-diagonal singleton at every rank
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Elementary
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
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {p₀ : Label} {u v b₀ d₀ : Period} {i j : Fin m}
variable {V W : Locations m} {z₁ z₂ : ℝ} {t₀ t₁ : ℝ≥0} {k : Axis}
variable {p₁ : Label} {X₀ Y₀ τ R₀ : ℝ} {α : ℝ≥0}
variable {b₁ b₂ : Bool} {x₁ x₂ t₂ t₃ t₄ : ℝ}

theorem off_away (s : Scalar l r) (h : Off p₀) (u : Period) :
    Cylinder.ReflectsAway l (atom p₀ u) := by
  obtain ⟨_,_,B,n,i,c,G,ψ,g⟩ := construct s
  intro δ b
  obtain ⟨t,x,y⟩ := (((off_tail s h).eventually (gt_mem_nhds b)).and (eventually_gt_atTop 0)).exists
  have e : shift (atom p₀ u) (clock t-u) = atom p₀ (clock t) := by
    refine congrArg (Plan.mk _) (funext fun j => ?_)
    change u+(clock t-u) = clock t
    abel
  have a : 0 < clock t 2 := by rwa [clock_two]
  refine ⟨clock t-u,?_⟩
  rw [e]
  refine ⟨atom_upper _ a,?_⟩
  let w := point p₀ (clock t) a
  change |Cylinder.fluctuation l w.data| < δ
  have o := off_excited s g h a (ψ empty) g.vacuum.2
  rw [Cylinder.fluctuation_eq,g.variance_eq,removeMean,show ⟪ψ empty,ψ w⟫_ℂ = 0 from o,
    zero_smul,sub_zero,abs_of_nonneg (sq_nonneg _)]
  unfold w
  rw [← vertical g,clock_two]
  exact x

open Cylinder (Base Grows anchorTime)
variable {ι : Type*} {J : Filter ι} {B₀ : ι → Base} {times : ι → ℝ} {N₀ : ι → ℕ}

theorem off_orders (g : Grows J B₀ N₀) (s : Scalar l r) (h : Off p₀) (u : Period)
    (a : ∀ᶠ i in J, anchorTime N₀ i ≤ times i) :
    (∀ᶠ i in J, Tendsto (Cylinder.torus l (B₀ i).x (B₀ i).y (atom p₀ u)) atTop
      (𝓝 (Cylinder.limit l (B₀ i).x (B₀ i).y (atom p₀ u)))) ∧
    Tendsto (fun i => Cylinder.limit l (B₀ i).x (B₀ i).y (atom p₀ u)) J (𝓝 0) ∧
    Tendsto (fun i => Cylinder.torus l (B₀ i).x (B₀ i).y (atom p₀ u) (times i)) J (𝓝 0) := by
  have e : Function.Injective (atom p₀ u).pos := fun _ _ _ => Subsingleton.elim _ _
  have y := g.time_first s e (off_away s h u)
  have v := g.together s e (off_away s h u) a
  rw [off_mean s h u] at y v
  exact ⟨y.1,y.2,v⟩

#print axioms off_away
#print axioms off_orders

end YMCS.Marked.InfiniteBox.Elementary
