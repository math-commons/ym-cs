import PairFourth

/-!
# Matching the two spatial copies and the time reflection to the eight vertices
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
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
variable {a b c d : ℕ}
open BoxControl (small quoted)
open LimitRank (Fast pref)
variable {z μ : ℝ} {E : ℕ → ℝ}


variable {q o : ℕ}

open Elementary (atom upright mixed diagonal signal mixed_sign diagonal_sign)
variable {p₀ : Label} {τ : ℝ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {φ : StateWord → V} {L : CommonTime.Flow V}

variable {c₀ : Span}

open Space (axis)
open Multiples (profile merge)
open FourStrip (Rel)
open scoped NNReal
variable {e : Fin q ≃ T × Fin m}

variable [CompleteSpace V]
variable {B : ℕ → ℝ} {w₀ : ι → ℝ}

open FourStrip (stack)
variable {i₀ j₀ : Axis} {P₀ : Plan q}

variable {R₀ : V →L[ℂ] V →L[ℂ] V}

def corners : Fin 8 → Vertex :=
  ![![false,false,false],![false,false,true],![false,true,false],![false,true,true],
    ![true,false,false],![true,false,true],![true,true,false],![true,true,true]]

lemma corners_inj : Function.Injective corners := by
  intro i j e
  have x := congrFun e 0
  have y := congrFun e 1
  have t := congrFun e 2
  fin_cases i <;> fin_cases j <;> first | rfl | contradiction

def cubeIndex : Fin 8 ≃ ↥(univ : Finset Vertex) × Fin 1 := Equiv.ofBijective
  (fun j => (⟨corners j,mem_univ _⟩,0)) (by
    constructor
    · intro i j h
      exact corners_inj (congrArg (fun v => v.1.val) h)
    rintro ⟨⟨v,_⟩,i⟩
    have w : univ.image corners = univ := eq_of_subset_of_card_le (subset_univ _)
      (by rw [card_image_of_injective _ corners_inj,card_univ,vertex_count,card_univ,
        Fintype.card_fin])
    obtain ⟨j,_,rfl⟩ := mem_image.mp (w.symm ▸ mem_univ v : v ∈ univ.image corners)
    exact ⟨j,Prod.ext rfl (Subsingleton.elim _ _)⟩)

def layout (p : Label) (τ u v : ℝ) := atom p ![u,v,τ]

lemma cube_labels (p : Label) (τ u v : ℝ) :
    (signedCopies (layout p τ u v) (index cubeIndex)).labels =
      (duplicate (duplicate (Elementary.upright p τ) 1 (2*v)) 0 (2*u)).labels := by
  funext i
  fin_cases i <;> rfl

#print axioms corners_inj
#print axioms cube_labels

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
