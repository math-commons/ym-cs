import ElementaryOneTest
import ElementarySplitIff

/-!
# An equivalent test with only two-point functions on growing cubes
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Elementary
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
variable {p₁ : Label} {X₀ Y₀ τ R₀ : ℝ} {α : ℝ}
open FiniteRead (placedPair validPair Sized threshold octet)
variable {H₀ K₀ σ ε ν : ℝ} {j₀ : Bool} {N₀ : Plan 2} {E₀ : Mesh 1 → ℝ}

lemma box_rate (u : AllBoxes l μ) (h : Valid P) :
    Approx μ (fun n => view l P (3*n) (3*n) (3*n)) (plane l P) := by
  obtain ⟨C,p,b⟩ := u P h.1
  refine ⟨C,p,?_⟩
  filter_upwards [b 2] with n e
  refine (e _ ?_).2
  intro i
  have d : periods (3*n) (3*n) (3*n) i = BoxControl.length (3*n) := by
    fin_cases i <;> rfl
  rw [d]
  unfold BoxControl.length
  push_cast
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) n]

lemma finite_rate (u : AllBoxes l μ) (j : Bool) :
    Approx μ (fun n => finiteSignal l (3*n) j) (signal l j) := by
  have a := (box_rate u (near_valid j)).re_part
  have b := (box_rate u (far_valid j)).re_part
  cases j
  · exact a.diff b
  exact a

def Repeated (l : ℕ) (j : Bool) :=
  ∀ ρ : ℝ, 0 < ρ → ∃ᶠ n in atTop, ∃ᶠ w in BoxControl.fine,
    exp (-ρ)^n < rawSignal l (3*n) j w

theorem repeat_iff (l : ℕ) (j : Bool) :
    Repeated l j ↔ Detected (fun n => finiteSignal l (3*n) j) := by
  haveI := BoxControl.fine_live
  have t : Tendsto (fun n : ℕ => 3*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 3*n by omega) tendsto_id
  have d : ∀ᶠ n in atTop, Tendsto (rawSignal l (3*n) j) BoxControl.fine
      (𝓝 (finiteSignal l (3*n) j)) :=
    ((t.eventually (near_valid j).rooms).and (t.eventually (far_valid j).rooms)).mono
      fun _ h => raw_limit l h.1 h.2
  constructor
  · intro b ρ p
    refine ((b _ (half_pos p)).and_eventually (d.and (eventually_gt_atTop 0))).mono ?_
    rintro n ⟨v,a,o⟩
    have y := ge_of_tendsto_of_frequently a (v.mono fun _ z => z.le)
    exact (pow_lt_pow_left₀ (exp_lt_exp.mpr (by linarith : -ρ < -(ρ/2)))
      (exp_pos _).le o.ne').trans_le y
  intro b ρ p
  exact ((b ρ p).and_eventually d).mono fun _ y => (y.2.eventually (lt_mem_nhds y.1)).frequently

theorem sequence_iff (s : Scalar l r) : Survives l ↔ ∃ j, Repeated l j := by
  obtain ⟨μ,p,h⟩ := all_boxes s
  rw [choice_iff s]
  exact exists_congr fun j => (((repeat_iff l j).trans ((finite_rate h j).detect p))).symm

#print axioms box_rate
#print axioms finite_rate
#print axioms repeat_iff
#print axioms sequence_iff

end YMCS.Marked.InfiniteBox.Elementary
