import NinetySignal

/-!
# A joint signed criterion for an active plane with a quantitative gap
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Ninety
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

open Elementary
variable {f : ℕ → ℝ} {ν B : ℝ} {w₀ : StateWord} {j₀ : ℕ}

open Five.Exterior.Slab Five.Exterior.Slab.Reading
open FiniteRead (deficit deficit_limit threshold threshold_limit strict_small)
open Mass (TracksPlane)
variable {ι : Type} {J₀ : Filter ι} {B₀ : ι → Mesh 1}

def ActivePlane (l : ℕ) (R : ℝ) :=
  Scalar l 1 ∧ Constructed l ∧ Cylinder.Iterates l ∧
    (1/10)/R < Mass.gap l ∧ Space.ProductLaw l (Mass.gap l) ∧
      ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
        {A : CommonTime.Flow E} {φ : StateWord → E}, Theory l A φ →
          UniqueVacuum A φ ∧ Active A ∧ Gap A (Mass.gap l) ∧ ∀ μ, Gap A μ → μ ≤ Mass.gap l

theorem active_plane [J₀.NeBot] (v : Square l n) (w : Seen l J₀ B₀)
    (a : Tendsto (fun i => (B₀ i).a) J₀ (𝓝 0)) (b : Escape J₀ (fun i => lengths (B₀ i))) :
    ActivePlane l (unitSize n) := by
  have e := v.certified
  have s := e.2.1
  have h := (seen_iff s a b).mp w
  obtain ⟨_,_,B,i,j,c,G,ψ,g⟩ := construct s
  have m := Mass.exact_gap s h g
  have p : 0 < unitSize n := by have q := v.1;unfold unitSize;positivity
  have u := (Fourth.tenth p).trans_le (m.2.2 _ (e.2.2.2.2.1 g).1)
  refine ⟨s,construct s,(Cylinder.order_from_vacuum s g (g.unique s)).1,u,
    (Space.connected_sharp s h m.1).mpr le_rfl,?_⟩
  intro E _ _ _ T φ h₀
  exact ⟨h₀.unique s,h₀.active.mpr h,(Mass.exact_gap s h h₀).2⟩

theorem active_iff [J₀.NeBot] (l : ℕ)
    (a : Tendsto (fun i => (B₀ i).a) J₀ (𝓝 0)) (b : Escape J₀ (fun i => lengths (B₀ i))) :
    (∃ n, Square l n ∧ Seen l J₀ B₀) ↔ ∃ R : ℝ, 0 < R ∧ ActivePlane l R := by
  refine ⟨?_,fun ⟨_,_,u⟩ => ?_⟩
  · rintro ⟨n,v,w⟩
    exact ⟨_,by have q := v.1;unfold unitSize;positivity,active_plane v w a b⟩
  obtain ⟨_,_,B,i,j,c,G,ψ,g⟩ := u.2.1
  exact (joint_iff l a b).mpr ⟨u.1,g.active.mp (u.2.2.2.2.2 g).2.1⟩

#print axioms active_plane
#print axioms active_iff

end YMCS.Marked.InfiniteBox.Ninety
