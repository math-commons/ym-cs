import MassRegularize

/-!
# Finite maxima of regularized word trials on a shared cube
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Mass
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

def highest (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | n+1 => max (highest f n) (f (n+1))

lemma le_highest (f : ℕ → ℝ) (a : j₀ ≤ n) : f j₀ ≤ highest f n := by
  induction n with
  | zero => obtain rfl : j₀ = 0 := by omega
            exact le_rfl
  | succ n ih =>
    rw [highest]
    rcases Nat.eq_or_lt_of_le a with e|e
    · rw [e];exact le_max_right _ _
    exact le_max_of_le_left (ih (by omega))

lemma highest_le (h : ∀ j, j ≤ n → f j ≤ B) : highest f n ≤ B := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    exact max_le (ih (fun j a => h _ (Nat.le_succ_of_le a))) (h _ le_rfl)

lemma highest_limit {ι : Type*} {J : Filter ι} {b : ι → ℕ → ℝ}
    (n : ℕ) (h : ∀ j, Tendsto (fun i => b i j) J (𝓝 (f j))) :
    Tendsto (fun i => highest (b i) n) J (𝓝 (highest f n)) := by
  induction n with
  | zero => exact h 0
  | succ n ih => exact ih.max (h _)

def model (l : ℕ) (u : ℕ → Trial) (n : ℕ) :=
  highest (fun j => measured n (response l (word (u j)))) n

def regulator (l : ℕ) (u : ℕ → Trial) (n : ℕ) (z : Cut) :=
  highest (fun j => measured n (sample l (word (u j)) z)) n

theorem regulator_limit (s : Scalar l r) (u : ℕ → Trial) (n : ℕ) :
    Tendsto (regulator l u n) refineBoxes (𝓝 (model l u n)) :=
  highest_limit (b:=fun z j => measured n (sample l (word (u j)) z))
    n (fun j => measured_limit (b:=sample l (word (u j))) n (sample_limit s (word (u j))))

#print axioms le_highest
#print axioms highest_le
#print axioms highest_limit
#print axioms regulator_limit

end YMCS.Marked.InfiniteBox.Mass
