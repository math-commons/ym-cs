import SignedFiveNetWidth
/-! A finite inverse-coupling grid of midpoints. Its spacings stay strictly away from rounding ties. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

variable {ε w : ℝ} {X : Samples n}

variable {ι : Type} {G₁ : Filter ι} {Q : ι → Mesh 1} {u₁ : ι → ℝ}

open MarkFlow
variable {o : ℕ+} {θ φ τ : ℝ} {z : ℂ}

variable {δ : ℝ} {P : Mesh 1 → Prop} {Y₁ : ι → ℝ → ℂ}

def samplesPerUnit (δ : ℝ) (q : Mesh 1) := ⌈scaleCount q ^ 2 * scaleCount q ^ δ⌉₊

def midBeta (δ : ℝ) (q : Mesh 1) (j : ℕ) :=
  leftEnd q + ((j:ℝ)+1/2) / samplesPerUnit δ q

def IsMidpoint (δ : ℝ) (q : Mesh 1) :=
  ∃ j : ℕ, j < 4 * samplesPerUnit δ q ∧ beta 1 q.a = midBeta δ q j

lemma samples_pos (δ : ℝ) (q : Mesh 1) : 0 < (samplesPerUnit δ q : ℝ) := by
  have t₀ := count_positive q
  exact lt_of_lt_of_le (by positivity : 0 < scaleCount q ^ 2 * scaleCount q ^ δ) (Nat.le_ceil _)

lemma sample_fits (δ : ℝ) (q : Mesh 1) :
    1 / (samplesPerUnit δ q : ℝ) ≤ meshWidth δ q := by
  have t₀ := count_positive q
  unfold meshWidth
  exact one_div_le_one_div_of_le (by positivity) (Nat.le_ceil _)

lemma mid_inside (a : j < 4 * samplesPerUnit δ q) :
    leftEnd q < midBeta δ q j ∧ midBeta δ q j < rightEnd q := by
  have h₀ : (j:ℝ)+1 ≤ 4*(samplesPerUnit δ q:ℝ) := by exact_mod_cast (show j+1 ≤ 4 * samplesPerUnit δ q from a)
  have y := samples_pos δ q
  constructor
  · rw [midBeta]
    exact lt_add_of_pos_right _ (by positivity)
  have g₀ : ((j:ℝ)+1/2) / samplesPerUnit δ q < 4 := by
    rw [div_lt_iff₀ y]
    linarith
  unfold midBeta leftEnd rightEnd
  linarith

theorem no_tie (a : IsMidpoint δ q) :
    |q.a * (q.ref.val:ℝ) - 1| < q.a/2 := by
  obtain ⟨j,g₀,e⟩ := a
  obtain ⟨y,v⟩ := mid_inside g₀
  rw [← e,beta,mul_one,lt_div_iff₀ q.pos] at y
  rw [← e,beta,mul_one,div_lt_iff₀ q.pos] at v
  rw [abs_lt]
  unfold leftEnd scaleCount at y
  unfold rightEnd scaleCount at v
  constructor <;> linarith

end YMCS.Marked.Shell.LocalPhase
end
