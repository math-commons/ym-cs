import MultipleSlots

/-!
# The stationary vector of a product converges to a product of stationary vectors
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

theorem pairs (p : Scalar l r) (g : Theory l A φ) (e : Represents A φ R₀) (u v a b : Packet) :
    Tendsto (fun L => form A φ (far L u v) (far L a b)) atTop
      (𝓝 (R₀ (form A φ u a) (form A φ v b))) := by
  induction u with
  | plus _ _ i j =>
    simp only [far,combine,flatMap,add_left,op_plus]
    exact i.add j
  | weight q _ i =>
    simp only [far,combine,flatMap,scale_left,op_scale]
    exact i.const_smul _
  | atom x =>
    induction v with
    | plus _ _ i j =>
      simp only [slot_plus_left e,add_left,map_add]
      exact i.add j
    | weight q _ i =>
      simp only [slot_scale_left e,scale_left,map_smul]
      exact i.const_smul _
    | atom y =>
      induction a with
      | plus _ _ i j =>
        simp only [far,combine,flatMap,add_right,op_plus]
        exact i.add j
      | weight q _ i =>
        simp only [far,combine,flatMap,scale_right,op_scale]
        exact i.const_smul _
      | atom x₀ =>
        induction b with
        | plus _ _ i j =>
          simp only [slot_plus_right e,add_right,map_add]
          exact i.add j
        | weight q _ i =>
          simp only [slot_scale_right e,scale_right,map_smul]
          exact i.const_smul _
        | atom y₀ =>
          rw [atom,atom]
          have h := profile_limit p g e x y x₀ y₀
          exact h.congr fun _ => (atom _ _ _ _).symm

theorem states (p : Scalar l r) (g : Theory l A φ) (e : Represents A φ R₀) (u v : Packet) :
    Tendsto (fun L => state A φ (far L u v)) atTop
      (𝓝 (R₀ (state A φ u) (state A φ v))) :=
  pairs p g e u v u v

#print axioms pairs
#print axioms states

end YMCS.Marked.InfiniteBox.Multiples
