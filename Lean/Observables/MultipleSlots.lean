import MultiplePanels

/-!
# Distributing the pair form across the second factor of a spatial product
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

lemma congr_form (e : Represents A φ R₀)
    (a : run φ X₁ = run φ X₂) (b : run φ Y₁ = run φ Y₂) :
    form A φ X₁ Y₁ = form A φ X₂ Y₂ := by
  apply ext_inner_right ℂ
  intro x
  rw [← e,← e,a,b]

lemma slot_plus_left (e : Represents A φ R₀) (L : ℝ) (u v z w : Packet) :
    form A φ (far L u (.plus v z)) w =
      form A φ (far L u v) w + form A φ (far L u z) w := by
  rw [← add_left]
  exact congr_form e (by rw [far_plus_right,run]) rfl

lemma slot_scale_left (e : Represents A φ R₀) (L : ℝ) (u v w : Packet) (q : ℂ) :
    form A φ (far L u (.weight q v)) w =
      q • form A φ (far L u v) w := by
  rw [← scale_left]
  exact congr_form e (by rw [far_scale_right,run]) rfl

lemma slot_plus_right (e : Represents A φ R₀) (L : ℝ) (u v z w : Packet) :
    form A φ w (far L u (.plus v z)) =
      form A φ w (far L u v) + form A φ w (far L u z) := by
  rw [← add_right]
  exact congr_form e rfl (by rw [far_plus_right,run])

lemma slot_scale_right (e : Represents A φ R₀) (L : ℝ) (u v w : Packet) (q : ℂ) :
    form A φ w (far L u (.weight q v)) =
      conj q • form A φ w (far L u v) := by
  rw [← scale_right]
  exact congr_form e rfl (by rw [far_scale_right,run])

#print axioms congr_form
#print axioms slot_plus_left
#print axioms slot_scale_left
#print axioms slot_plus_right
#print axioms slot_scale_right

end YMCS.Marked.InfiniteBox.Multiples
