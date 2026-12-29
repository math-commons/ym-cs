import MultipleForms

/-!
# Bilinearity and time evolution of distant products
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

omit [CompleteSpace E] in
lemma far_plus_left (φ : StateWord → E) (L : ℝ) (u v w : Packet) :
    run φ (far L (.plus u v) w) = run φ (far L u w) + run φ (far L v w) := by
  simp only [far,run_comb,run]

omit [CompleteSpace E] in
lemma far_plus_right (φ : StateWord → E) (L : ℝ) (u v w : Packet) :
    run φ (far L u (.plus v w)) = run φ (far L u v) + run φ (far L u w) := by
  simp only [far,run_comb,run,run_add]

omit [CompleteSpace E] in
lemma far_scale_left (φ : StateWord → E) (L : ℝ) (u v : Packet) (a : ℂ) :
    run φ (far L (.weight a u) v) = a • run φ (far L u v) := by
  simp only [far,run_comb,run]

omit [CompleteSpace E] in
lemma far_scale_right (φ : StateWord → E) (L : ℝ) (u v : Packet) (a : ℂ) :
    run φ (far L u (.weight a v)) = a • run φ (far L u v) := by
  simp only [far,run_comb,run,run_smul]

omit [CompleteSpace E] in
lemma time_far (g : Theory l A φ) (t : ℝ≥0) (u v : Packet) :
    ∀ᶠ L in atTop, A.T t (run φ (far L u v)) = run φ (far L (wait t u) (wait t v)) := by
  induction u with
  | plus _ _ i j =>
    filter_upwards [i,j] with L p q
    rw [far_plus_left,map_add,p,q,wait,flatMap,far_plus_left]
  | weight _ _ i =>
    filter_upwards [i] with L p
    rw [far_scale_left,map_smul,p,wait,flatMap,far_scale_left]
  | atom x =>
    induction v with
    | plus _ _ i j =>
      filter_upwards [i,j] with L p q
      rw [far_plus_right,map_add,p,q,wait,flatMap,flatMap,far_plus_right]
    | weight _ _ i =>
      filter_upwards [i] with L p
      rw [far_scale_right,map_smul,p,wait,flatMap,flatMap,far_scale_right]
    | atom y =>
      filter_upwards [merge_rel x y,merge_rel (advance x t) (advance y t)] with L h e
      exact advance_join g h t e

#print axioms far_plus_left
#print axioms far_plus_right
#print axioms far_scale_left
#print axioms far_scale_right
#print axioms time_far

end YMCS.Marked.InfiniteBox.Multiples
