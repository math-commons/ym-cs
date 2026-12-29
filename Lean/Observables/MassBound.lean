import MassCurve

/-!
# A prefactor cannot hide a larger decay exponent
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

lemma Curve.all (q : Curve f) (v : BoundedAt f μ) (n : ℕ) : μ ≤ effective f n := by
  obtain ⟨C,h⟩ := v
  have c : 0 < C := by simpa using (q.pos 0).trans_le (h 0)
  by_contra! r
  have a : 0 < 2*(μ-effective f n) := by linarith
  obtain ⟨k,d⟩ := exists_nat_gt ((log C - log (f n) - 2*n*μ)/(2*(μ-effective f n)))
  rw [div_lt_iff₀ a] at d
  have e := log_le_log (q.pos _) (h (n+k))
  rw [log_mul (by positivity) c.ne',log_pow,log_exp] at e
  push_cast at e
  linarith only [q.lower n k,d,e]

lemma Curve.from_steps (q : Curve f) (h : ∀ n, μ ≤ effective f n) (n : ℕ) :
    f n ≤ exp (-(n:ℝ)*μ)^2 * f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have y := (q.step n).mp (h n)
    refine y.trans ((mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans_eq ?_)
    rw [← mul_assoc,← mul_pow,← exp_add,Nat.cast_succ]
    ring_nf

theorem Curve.bounded_iff (q : Curve f) :
    BoundedAt f μ ↔ ∀ n, μ ≤ effective f n :=
  ⟨q.all,fun h => ⟨f 0,q.from_steps h⟩⟩

lemma Curve.below (q : Curve f) (v : BoundedAt f μ) :
    BddBelow (Set.range (effective f)) := by
  refine ⟨μ,?_⟩
  rintro _ ⟨n,rfl⟩
  exact q.all v n

theorem Curve.converges (q : Curve f) (v : BoundedAt f μ) :
    Tendsto (effective f) atTop (𝓝 (edge f)) :=
  tendsto_atTop_ciInf q.decreases (q.below v)

theorem Curve.optimal (q : Curve f) (v : BoundedAt f μ) :
    BoundedAt f ν ↔ ν ≤ edge f := by
  rw [q.bounded_iff]
  exact ⟨fun h => le_ciInf h,fun h n => h.trans (ciInf_le (q.below v) n)⟩

#print axioms Curve.all
#print axioms Curve.from_steps
#print axioms Curve.bounded_iff
#print axioms Curve.below
#print axioms Curve.converges
#print axioms Curve.optimal

end YMCS.Marked.InfiniteBox.Mass
