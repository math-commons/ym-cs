import BoxVacuum

/-!
# Infinite-volume clover products and their common time evolution from one scalar hypothesis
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
variable {ι : Type} [Fintype ι] {s : ι → ℕ}
open scoped InnerProductSpace
open UniformSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
open scoped NNReal
variable {φ : StateWord → E}
variable {T : ℝ≥0 → E →L[ℂ] E}
open CommonTime (Gap Active delta sharp energy)

structure Theory (l : ℕ) (A : CommonTime.Flow E) (φ : StateWord → E) : Prop where
  products : Realizes l φ
  shifts : Acts φ A.T
  continuous : ∀ x, Continuous (fun t => A.T t x)
  vacuum : ‖φ empty‖ = 1 ∧ CommonTime.invariant A (φ empty)
  generates : CommonTime.generates A φ
  gap : ∀ μ : ℝ, 0 < μ → (Gap A μ ↔ Decay l μ)
  active : Active A ↔ Survives l

def Constructed (l : ℕ) :=
  (∃ μ : ℝ, 0 < μ ∧ AllBoxes l μ) ∧
  (∀ {ι : Type} {F : Filter ι} {B : ι → Period}, Comparable F B →
    ∀ {m : ℕ} (P : Plan m), Function.Injective P.pos →
      Tendsto (fun j => physical l P (B j)) F (𝓝 (plane l P))) ∧
  (∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V),
    CompleteSpace V ∧ ∃ (A : CommonTime.Flow V) (φ : StateWord → V), Theory l A φ)

theorem construct (s : Scalar l r) : Constructed l := by
  obtain ⟨V,n,i,c,f,h⟩ := hilbert s
  obtain ⟨T,t⟩ := maps h s
  let A := flow t h
  have y : Acts f A.T := t
  refine ⟨all_boxes s,?_,V,n,i,c,A,f,h,y,strong A h y,unit_vector A h y s,
    generates A h,fun μ p => gap_iff A h y p,excitation A h y⟩
  intro ι F B u m P b
  exact limit s b u

theorem from_grid {S : ℝ} {J : ℕ+} (p : 0 < S) (v : 0 < r)
    (a : Five.Exterior.Slab.GridFits r J) (q : Five.Exterior.Slab.GridPass 1 l S r J) : Constructed l :=
  construct (grid_scalar p v a q)

theorem from_two_cubes {S R : ℝ} (p : 0 < S) (v : 0 < R)
    (q : Five.Exterior.Slab.TwoCubes 1 l S R) : Constructed l ∧ Spectral l ∧ Clean l :=
  ⟨construct (two_cubes_scalar p v q),two_cubes p v q⟩

#print axioms construct
#print axioms from_grid
#print axioms from_two_cubes

end YMCS.Marked.InfiniteBox
