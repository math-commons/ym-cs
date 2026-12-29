import OffsetTwo

/-!
# A spatial subtraction at one prescribed displacement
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

def read (l : ℕ) (u : Period) (x : StateWord) (n : ℕ) :=
  (kernel l (advance x n) (advance x n) -
    kernel l (advance (travel x u) n) (advance x n)).re

def Pass (l : ℕ) (u : Period) (μ : ℝ) :=
  ∀ w : Trial, read l u (word w) 1 ≤ exp (-μ)^2 * read l u (word w) 0

lemma read_norm (h : Action φ U) (g : Theory l A φ) (u : Period) (x : StateWord) (n : ℕ) :
    2 * read l u x n = ‖A.T n (U u (φ x) - φ x)‖^2 := by
  rw [read,← g.products.inner,← g.products.inner,← g.shifts.2,← g.shifts.2,
    ← h.2,map_sub,← h.time g,norm_sub_rev,norm_sub_sq (𝕜:=ℂ),h.norm g.products,
    RCLike.re_to_complex,Complex.sub_re,← RCLike.re_to_complex,inner_self_eq_norm_sq]
  ring

lemma read_nonneg (h : Action φ U) (g : Theory l A φ) (u : Period) (x : StateWord) (n : ℕ) :
    0 ≤ read l u x n := by
  linarith [read_norm h g u x n,sq_nonneg (‖A.T n (U u (φ x) - φ x)‖)]

lemma read_iff (h : Action φ U) (g : Theory l A φ) (u : Period) (x : StateWord) :
    read l u x 1 ≤ exp (-μ)^2 * read l u x 0 ↔
      ‖A.T 1 (U u (φ x) - φ x)‖ ≤ exp (-μ) * ‖U u (φ x) - φ x‖ := by
  rw [← mul_le_mul_iff_right₀ (show (0:ℝ) < 2 by norm_num),mul_left_comm 2,
    read_norm h g,read_norm h g,Nat.cast_one,Nat.cast_zero,A.start,← mul_pow]
  exact ⟨fun e => le_of_sq_le_sq e (by positivity),
    fun e => pow_le_pow_left₀ (norm_nonneg _) e 2⟩

theorem pass_of_gap [CompleteSpace E] (s : Scalar l r) (h : Action φ U)
    (g : Theory l A φ) (q : Gap A μ) (u : Period) : Pass l u μ := by
  intro w
  apply (read_iff h g u _).mpr
  simpa using q _ (difference s h g u (φ (word w))) 1

#print axioms read_norm
#print axioms read_nonneg
#print axioms read_iff
#print axioms pass_of_gap

end YMCS.Marked.InfiniteBox.Inertia.Offset
