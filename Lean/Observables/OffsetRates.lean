import OffsetSupport

/-!
# Decay of an individual word under a spatial subtraction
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

open Doubling (Controlled Symmetric)
variable {R : E →L[ℂ] E}

lemma double_exp (μ : ℝ) (n : ℕ) : exp (-(n:ℝ)*μ) = exp (-μ)^n := by
  rw [← exp_nat_mul,neg_mul,mul_neg]

lemma rate_iff (A : CommonTime.Flow E) (x : E) (a : 0 < B)
    (e : ∀ n : ℕ, B * f n = ‖A.T n x‖^2) :
    BoundedAt f μ ↔ Controlled (A.T 1) (exp (-μ)) x := by
  constructor
  · rintro ⟨D,p⟩
    refine ⟨√(B*D),sqrt_nonneg _,fun n => ?_⟩
    rw [integer_power]
    apply le_of_sq_le_sq _ (by positivity)
    rw [← e,mul_pow,← double_exp]
    calc
      B * f n ≤ B * (exp (-(n:ℝ)*μ)^2 * D) := mul_le_mul_of_nonneg_left (p n) a.le
      _ = exp (-(n:ℝ)*μ)^2 * (B*D) := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        rcases le_total (B*D) 0 with h|h
        · exact h.trans (sq_nonneg _)
        · exact (sq_sqrt h).ge
  intro p
  refine ⟨‖x‖^2 / B,fun n => ?_⟩
  rw [double_exp,← mul_div_assoc,le_div_iff₀ a,mul_comm (f n),e,← integer_power,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((power_bound (A.symm 1) (exp_pos _).le x).mp p n) 2

lemma curve_norm (g : Theory l A φ) (x : E) (a : 0 < B)
    (e : ∀ n : ℕ, B * f n = ‖A.T n x‖^2) (p : 0 < f 0) : Curve f := by
  have y (n : ℕ) : orbit A 0 x n = B * f n := by simp [Mass.orbit,Mass.form,e]
  have w : 0 < form A 0 x := by
    have t := (y 0).trans_gt (mul_pos a p)
    simpa only [Mass.orbit,Nat.cast_zero,A.start] using t
  have t := orbit_curve g _ _ w
  constructor
  · intro n
    have b := t.pos n
    rw [y] at b
    exact pos_of_mul_pos_right b a.le
  intro n
  have b := t.mid n
  rw [y,y,y,mul_pow,mul_mul_mul_comm B (f n),← sq] at b
  exact (mul_le_mul_iff_right₀ (show 0 < B^2 by positivity)).mp b

lemma read_curve (h : Action φ U) (g : Theory l A φ) (p : 0 < read l u w₀ 0) :
    Curve (read l u w₀) :=
  curve_norm g _ (by norm_num : (0:ℝ) < 2) (read_norm h g u w₀) p

#print axioms double_exp
#print axioms rate_iff
#print axioms curve_norm
#print axioms read_curve

end YMCS.Marked.InfiniteBox.Inertia.Offset
