import TightJump

/-!
# Splitting any rooted subcube along any axis
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong
open MeasureTheory
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length priceAt)
open ThermalBound (Scalar)
open Five Five.Exterior
open scoped InnerProductSpace ComplexConjugate ComplexOrder
variable {N : Shape} {r s t l n m : ℕ} {H K J ε : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m} {Z₀ : Period → ℝ} {α C : ℝ}

variable {F G : Field N → ℂ} {β : ℝ} {k : ℤ}
variable {ι : Type} {U : Filter ι} {A : ι → Plan m} {D : ι → ℝ}

variable {u v : ℝ}

open Free
variable {a b c d : Span}

lemma commute_join (i : Axis) (T : Finset Vertex) :
    Board.join (T ∪ T.image (Board.flip i)) (T ∪ T.image (Board.flip i)) =
      Board.join T T ∪ (Board.join T T).image (Board.flip i) := by
  ext v
  simp only [Board.join,mem_union,flip_mem,flip_comm i 2]
  tauto

lemma split_corner (h : Corner T) (i : Axis) :
    ∃ S, Corner S ∧ (∀ v ∈ S, v i = false) ∧ (T = S ∨ T = S ∪ S.image (Board.flip i)) := by
  induction h generalizing i with
  | base => exact ⟨_,.base,by simp [base],Or.inl rfl⟩
  | @spin T a ih =>
    obtain ⟨S,p,b,w⟩ := ih (cyc i)
    refine ⟨_,p.spin,?_,?_⟩
    · intro v k
      obtain ⟨z,j,rfl⟩ := mem_image.mp k
      exact b z j
    rcases w with d|d
    · exact Or.inl (congrArg _ d)
    right
    rw [d,image_union,image_image,image_image,
      show Board.turn ∘ Board.flip (cyc i) = Board.flip i ∘ Board.turn from funext (turn_flip i)]
  | @pair T a b ih =>
    by_cases z : i = 2
    · subst i
      exact ⟨_,a,b,Or.inr rfl⟩
    obtain ⟨S,p,q,k⟩ := ih i
    have w : Front S := by
      intro v j
      apply b
      rcases k with d|d
      · rwa [d]
      rw [d]
      exact mem_union_left _ j
    refine ⟨_,p.pair w,?_,?_⟩
    · intro v g
      rcases mem_union.mp g with u|u
      · exact q v u
      obtain ⟨y,f,rfl⟩ := mem_image.mp u
      simp [Board.flip,z,q y f]
    rcases k with d|d
    · exact Or.inl (by rw [d])
    exact Or.inr (by rw [d,commute_join])

#print axioms commute_join
#print axioms split_corner

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong
