import MultiplePackets

/-!
# Stationary pair forms on the superpositions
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

def form (A : CommonTime.Flow E) (φ : StateWord → E) (u v : Packet) :=
  vacuumPart A (run φ (cell u v))

def state (A : CommonTime.Flow E) (φ : StateWord → E) (u : Packet) := form A φ u u

lemma form_eq (A : CommonTime.Flow E) (φ : StateWord → E) (u v : Packet) :
    form A φ u v = run (fun x => run (profile A φ x) (dual v)) u := by
  simp only [form,cell,run_comb,run,run_map,map_smul]
  rfl

lemma atom (A : CommonTime.Flow E) (φ : StateWord → E) (x y : StateWord) :
    form A φ (.atom x) (.atom y) = profile A φ x y := by
  rw [form_eq]; rfl

lemma at_unit (g : Theory l A φ) (u : Packet) :
    form A φ u rightUnit = vacuumPart A (run φ u) := by
  simp only [form_eq,rightUnit,dual,run,profile_empty g,run_map]

lemma form_fixed (A : CommonTime.Flow E) (φ : StateWord → E) (u v : Packet) :
    form A φ u v ∈ fixedSpace A := (fixed_iff _).mpr (vac_fixed _ _)

lemma add_left (A : CommonTime.Flow E) (φ : StateWord → E) (u v w : Packet) :
    form A φ (.plus u v) w = form A φ u w + form A φ v w := by
  simp only [form_eq,run]

lemma add_right (A : CommonTime.Flow E) (φ : StateWord → E) (u v w : Packet) :
    form A φ u (.plus v w) = form A φ u v + form A φ u w := by
  simp only [form_eq,dual,run,run_add]

lemma scale_left (A : CommonTime.Flow E) (φ : StateWord → E) (a : ℂ) (u v : Packet) :
    form A φ (.weight a u) v = a • form A φ u v := by
  simp only [form_eq,run]

lemma scale_right (A : CommonTime.Flow E) (φ : StateWord → E) (a : ℂ) (u v : Packet) :
    form A φ u (.weight a v) = conj a • form A φ u v := by
  simp only [form_eq,dual,run,run_smul]

lemma unit_coord (g : Theory l A φ) (u v : Packet) :
    ⟪φ empty,form A φ u v⟫_ℂ = ⟪run φ v,run φ u⟫_ℂ := by
  induction u with
  | plus _ _ i j => rw [add_left,run,_root_.inner_add_right,_root_.inner_add_right,i,j]
  | weight _ _ i => rw [scale_left,run,inner_smul_right,inner_smul_right,i]
  | atom x =>
    induction v with
    | atom y => exact (congrArg (fun z => ⟪φ empty,z⟫_ℂ) (atom A φ x y)).trans (coord g x y)
    | plus _ _ i j => rw [add_right,run.eq_2,_root_.inner_add_right,_root_.inner_add_left,i,j]
    | weight _ _ i => rw [scale_right,run.eq_3,inner_smul_right,inner_smul_left,i]

lemma state_coord (g : Theory l A φ) (u : Packet) :
    ⟪φ empty,state A φ u⟫_ℂ = (‖run φ u‖^2:ℝ) := by
  rw [state,unit_coord g,inner_self_eq_norm_sq_to_K]; simp

lemma nonzero_coord (g : Theory l A φ) (u : Packet) : ‖run φ u‖^2 ≤ ‖state A φ u‖ := by
  have i := norm_inner_le_norm (𝕜:=ℂ) (φ empty) (state A φ u)
  rw [g.vacuum.1,one_mul,state_coord g,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (sq_nonneg _)] at i
  exact i

#print axioms form_eq
#print axioms atom
#print axioms at_unit
#print axioms form_fixed
#print axioms add_left
#print axioms add_right
#print axioms scale_left
#print axioms scale_right
#print axioms unit_coord
#print axioms state_coord
#print axioms nonzero_coord

end YMCS.Marked.InfiniteBox.Multiples
