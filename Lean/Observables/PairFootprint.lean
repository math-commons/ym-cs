import PairSquare

/-!
# The four reflected locations at unit transverse distance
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

open Space (joined axis)
open Multiples (profile merge)
open FourStrip (Rel)
open scoped NNReal
variable {e : Fin q ≃ T × Fin m}

def footprint : Fin 4 → Vertex :=
  ![![false,false,false],![true,false,false],![false,false,true],![true,false,true]]

lemma foot_inj : Function.Injective footprint := by
  intro i j e
  have x := congrFun e 0
  have y := congrFun e 2
  fin_cases i <;> fin_cases j <;> first | rfl | contradiction

def floorSet := univ.image footprint

lemma floor_size : floorSet.card = 4 := by
  rw [floorSet,card_image_of_injective _ foot_inj,card_univ,Fintype.card_fin]

def squareIndex : Fin 4 ≃ floorSet × Fin 1 := Equiv.ofBijective
  (fun i => (⟨footprint i,mem_image_of_mem _ (mem_univ i)⟩,0)) (by
    constructor
    · intro i j h
      exact foot_inj (congrArg (fun v => v.1.val) h)
    rintro ⟨⟨v,h⟩,i⟩
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact ⟨j,Prod.ext rfl (Subsingleton.elim _ _)⟩)

lemma floor_eq (p : Label) (t : ℝ) :
    signedCopies (siteWord p t) (index squareIndex) = pair (strip p t 1) (strip p t 1) := by
  refine congrArg₂ Plan.mk ?_ ?_
  · funext i
    fin_cases i <;> rfl
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

#print axioms foot_inj
#print axioms floor_size
#print axioms floor_eq

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
