import OffsetRead

/-!
# Integer times and multiples of one spatial displacement
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Inertia.Offset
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

open Space Mass
variable {L₀ L₁ : TableOf m} {δ : ℝ} {W : Fin m → StateWord}

variable {ι : Type} {J : Filter ι} {B₀ : ι → Mesh 1}

open Doubling (Controlled)

lemma integer_power (A : CommonTime.Flow E) (n : ℕ) (x : E) :
    ((A.T 1)^n) x = A.T n x := by
  induction n with
  | zero => rw [Nat.cast_zero,A.start,pow_zero];rfl
  | succ n ih =>
    rw [pow_succ',Nat.cast_succ,add_comm (n:ℝ≥0),A.law]
    exact congrArg (A.T 1) ih

lemma translate_power (h : Action φ U) (g : Theory l A φ) (p : Pass l u μ) (w : Trial) :
    Controlled (A.T 1) (exp (-μ)) (U u (φ (word w)) - φ (word w)) := by
  let x := φ (word w)
  let y := U u x - x
  refine ⟨‖y‖,norm_nonneg _,fun n => ?_⟩
  change ‖((A.T 1)^n) y‖ ≤ _
  rw [integer_power]
  induction n with
  | zero => rw [Nat.cast_zero,A.start,pow_zero,one_mul]
  | succ n ih =>
    obtain ⟨q,e⟩ := rational_shift w n
    have t := (read_iff h g u _).mp (p q)
    rw [e,← g.shifts.2,h.time g,← map_sub] at t
    rw [Nat.cast_succ,add_comm (n:ℝ≥0),A.law,pow_succ',mul_assoc]
    exact t.trans (mul_le_mul_of_nonneg_left ih (exp_pos _).le)

lemma telescope (h : Action φ U) (g : Theory l A φ) (x : E)
    (b : Controlled (A.T 1) C (U u x - x)) (k : ℕ) :
    Controlled (A.T 1) C (U (k • u) x - x) := by
  obtain ⟨D,p,e⟩ := b
  induction k with
  | zero =>
    rw [zero_smul,h.zero g.products,sub_self]
    exact ⟨0,le_rfl,by simp⟩
  | succ k ih =>
    obtain ⟨B,q,t⟩ := ih
    refine ⟨D+B,add_nonneg p q,fun n => ?_⟩
    rw [succ_nsmul,h.add g.products,← sub_add_sub_cancel _ (U (k • u) x),
      ← map_sub,map_add,mul_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ (t n))
    rw [integer_power,← h.time g,h.norm g.products,← integer_power]
    exact e n

theorem multiples (h : Action φ U) (g : Theory l A φ) (p : Pass l u μ) (w : Trial)
    (k : ℕ) : read l (k • u) (word w) 1 ≤ exp (-μ)^2 * read l (k • u) (word w) 0 :=
  (read_iff h g _ _).mpr ((telescope h g _ (translate_power h g p w) k).bound
    (A.symm 1) (exp_pos _).le)

#print axioms integer_power
#print axioms translate_power
#print axioms telescope
#print axioms multiples

end YMCS.Marked.InfiniteBox.Inertia.Offset
