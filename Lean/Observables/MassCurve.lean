import RayOrder

/-!
# Effective masses of positive sequences with a discrete midpoint bound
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

structure Curve (f : ℕ → ℝ) : Prop where
  pos : ∀ n, 0 < f n
  mid : ∀ n, f (n+1)^2 ≤ f n * f (n+2)

def effective (f : ℕ → ℝ) (n : ℕ) := (log (f n) - log (f (n+1))) / 2

def edge (f : ℕ → ℝ) := ⨅ n, effective f n

def BoundedAt (f : ℕ → ℝ) (μ : ℝ) :=
  ∃ C : ℝ, ∀ n : ℕ, f n ≤ exp (-(n:ℝ)*μ)^2 * C

lemma Curve.formula (q : Curve f) (n : ℕ) :
    effective f n = log (f n / f (n+1))/2 := by
  rw [effective,log_div (q.pos n).ne' (q.pos _).ne']

theorem Curve.decreases (q : Curve f) : Antitone (effective f) := by
  refine antitone_nat_of_succ_le fun n => ?_
  rw [q.formula,q.formula]
  have a := q.pos (n+1)
  have b := q.pos (n+2)
  refine div_le_div_of_nonneg_right (log_le_log (div_pos a b) ?_) (by norm_num)
  rw [div_le_div_iff₀ b a,← sq]
  exact q.mid n

lemma Curve.lower (q : Curve f) (n k : ℕ) :
    log (f n) - 2*k*effective f n ≤ log (f (n+k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := q.decreases (Nat.le_add_right n k)
    unfold effective at *
    rw [← Nat.add_assoc]
    push_cast
    linarith

lemma Curve.step (q : Curve f) (n : ℕ) :
    μ ≤ effective f n ↔ f (n+1) ≤ exp (-μ)^2 * f n := by
  rw [← log_le_log_iff (q.pos _) (mul_pos (by positivity) (q.pos n)),
    log_mul (by positivity) (q.pos n).ne',log_pow,log_exp,effective]
  push_cast
  constructor <;> intro h <;> linarith

#print axioms Curve.formula
#print axioms Curve.decreases
#print axioms Curve.lower
#print axioms Curve.step

end YMCS.Marked.InfiniteBox.Mass
