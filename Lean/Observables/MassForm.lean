import MassBound

/-!
# A positive quadratic form detecting the two singleton channels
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

def form (A : CommonTime.Flow E) (x y : E) := ‖x‖^2 - ‖A.T 1 x‖^2 + ‖y‖^2

def orbit (A : CommonTime.Flow E) (x y : E) (n : ℕ) :=
  form A (A.T n x) (A.T n y)

lemma form_nn (A : CommonTime.Flow E) (x y : E) : 0 ≤ form A x y :=
  add_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (A.contract 1 x) 2)) (sq_nonneg _)

lemma form_zero (A : CommonTime.Flow E) (x y : E) :
    form A x y = 0 ↔ invariant A x ∧ y = 0 := by
  unfold form
  constructor
  · intro a
    have b := pow_le_pow_left₀ (norm_nonneg _) (A.contract 1 x) 2
    exact ⟨fixed_norm A _ (by linarith [sq_nonneg ‖y‖]),
      norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖y‖]))⟩
  rintro ⟨h,rfl⟩
  rw [h,norm_zero]
  ring

lemma orbit_pos (g : Theory l A φ) (x y : E) (h : 0 < form A x y) (n : ℕ) :
    0 < orbit A x y n := by
  refine lt_of_le_of_ne (form_nn A _ _) fun e => h.ne ?_
  obtain ⟨a,b⟩ := (form_zero A _ _).mp e.symm
  exact ((form_zero A x y).mpr ⟨invariant_earlier g _ n a,
    flow_faithful g n (b.trans (map_zero _).symm)⟩).symm

lemma stretch (A : CommonTime.Flow E) (x : E) (t : ℝ) :
    ‖x + (t:ℂ) • (A.T (1+1) x)‖^2 =
      ‖x‖^2 + 2*‖A.T 1 x‖^2*t + ‖A.T (1+1) x‖^2*(t*t) := by
  have y : (⟪x,A.T (1+1) x⟫_ℂ).re = ‖A.T 1 x‖^2 := by
    rw [A.law,← A.symm]
    exact inner_self_eq_norm_sq (𝕜:=ℂ) _
  rw [norm_add_sq (𝕜:=ℂ),RCLike.re_to_complex,inner_smul_right,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,y,norm_smul,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]
  ring

#print axioms form_nn
#print axioms form_zero
#print axioms orbit_pos
#print axioms stretch

end YMCS.Marked.InfiniteBox.Mass
