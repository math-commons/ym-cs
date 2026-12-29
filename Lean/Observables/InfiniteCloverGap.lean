import SlabSwapDecay

/-!
# Infinite volume and a common gap from one scalar trace condition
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
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open scoped InnerProductSpace NNReal
open Five.Exterior.LimitRank (pref Fast)
variable {F₀ : Period → ℝ} {z : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : StateWord → E} {A : CommonTime.Flow E}
open CommonTime (Gap Active)
open Five.Exterior.Slab (TwoCubes GridFits GridPass)

theorem Theory.trace_gap (t : Theory l A φ) (f : Replicas.Profile l F₀)
    (a : Fast (Stress.rect F₀) z d (pref d) μ) (b : 0 < d) (v : 0 < μ) :
    Gap A μ :=
  (t.gap μ v).mpr (trace_decay f a b v)

def Separated (l : ℕ) :=
  Constructed l ∧ ∃ μ : ℝ, 0 < μ ∧ ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A : CommonTime.Flow E} {φ : StateWord → E}, Theory l A φ → Gap A μ

theorem scalar_gap (s : Scalar l r) : Separated l := by
  obtain ⟨μ,p,h⟩ := scalar_decay s
  exact ⟨construct s,μ,p,fun {_} _ _ {_} {_} t => (t.gap μ p).mpr h⟩

theorem grid_gap {S : ℝ} {J : ℕ+} (p : 0 < S) (v : 0 < r)
    (a : GridFits r J) (q : GridPass 1 l S r J) : Separated l :=
  scalar_gap (grid_scalar p v a q)

theorem two_cubes_gap {S R : ℝ} (p : 0 < S) (v : 0 < R) (q : TwoCubes 1 l S R) :
    Separated l :=
  scalar_gap (two_cubes_scalar p v q)

theorem active_gap (s : Scalar l r) (u : Survives l) :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V),
      CompleteSpace V ∧ ∃ (B : CommonTime.Flow V) (ψ : StateWord → V),
      Theory l B ψ ∧ Active B ∧ ∃ μ, 0 < μ ∧ Gap B μ := by
  obtain ⟨⟨_,_,V,n,i,c,B,ψ,t⟩,μ,p,h⟩ := scalar_gap s
  exact ⟨V,n,i,c,B,ψ,t,t.active.mpr u,μ,p,h t⟩

#print axioms Theory.trace_gap
#print axioms scalar_gap
#print axioms grid_gap
#print axioms two_cubes_gap
#print axioms active_gap

end YMCS.Marked.InfiniteBox
