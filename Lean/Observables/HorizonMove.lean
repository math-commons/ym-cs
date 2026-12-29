import StairWeighted

/-!
# Spatial translations of all positive-time words
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Space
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

variable {X₁ X₂ : StateWord} {U : Period → E →L[ℂ] E} {w₁ w₂ : E}

def flat (u : Period) : Period := fun i => if i=2 then 0 else u i

def travel (x : StateWord) (u : Period) : StateWord :=
  ⟨x.count,shift x.data (flat u),
    fun _ _ e => x.upper.1 (funext fun i => add_right_cancel (congrFun e i)),
    fun i => by simpa [shift,flat] using x.upper.2 i⟩

lemma travel_zero (x : StateWord) : travel x 0 = x := by
  cases x
  simp [travel,shift,flat]

lemma travel_add (x : StateWord) (u v : Period) :
    travel (travel x u) v = travel x (u+v) := by
  simp only [travel,shift,StateWord.mk.injEq,heq_eq_eq,true_and]
  congr 1
  funext j i
  simp only [flat,Pi.add_apply]
  split <;> ring

lemma commute (x : StateWord) (u : Period) (t : ℝ≥0) :
    travel (advance x t) u = advance (travel x u) t := by
  simp only [travel,advance,move,shift,StateWord.mk.injEq,heq_eq_eq,true_and]
  congr 1
  funext j i
  ring

lemma match_pair (P : Plan m) (D : Plan n) (u : Period) :
    pair (shift P (flat u)) (shift D (flat u)) = shift (pair P D) (flat u) := by
  refine congrArg (Plan.mk _) (funext fun j => ?_)
  induction j using Fin.addCases
  · simp only [pair,shift,Fin.append_left]
  simp only [pair,shift,Fin.append_right]
  funext k
  simp only [Function.comp_apply,negateTime,flat]
  split <;> simp_all

lemma travel_kernel (l : ℕ) (x y : StateWord) (u : Period) :
    kernel l (travel x u) (travel y u) = kernel l x y := by
  simp only [kernel,gram,travel,match_pair]
  rw [← plane_translate _ (pair_inj x.upper y.upper)]
  rfl

#print axioms travel_zero
#print axioms travel_add
#print axioms commute
#print axioms match_pair
#print axioms travel_kernel

end YMCS.Marked.InfiniteBox.Space
