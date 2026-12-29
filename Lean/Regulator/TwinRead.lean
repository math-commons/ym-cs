import TwinLog
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart ShortTrace
variable {a : ℕ → ℝ} {w : ℕ → ℝ} {f h : Period → ℝ} {x y t : ℝ} {m : ℕ}
variable {U V W : Set ℝ}

open Vacuum.Slice.Continuation.Combined.Axial RegularCover
open Vacuum.Slice.Continuation (inputGrid)
open Vacuum.Forest (count)
variable {τ F d γ σ D B V A : ℝ} {n : ℕ} {M : Shape} {r : Recipe l τ k}

open Vacuum.Forest.Repeated

theorem twoFold (M : Shape) : Rect M (twiceTime M) := by
  intro i
  fin_cases i <;> simp [twiceTime]

def Recipe.upper (r : Recipe l τ k) (R F : ℝ) (M : Shape) (n : ℕ) :=
  selected r.setup r.γ r.D r.D' (r.prices R) r.d F (twiceTime M) n

def Recipe.restricted (r : Recipe l τ k) (R F : ℝ) (M : Shape) (n : ℕ) :=
  singleLog r.setup (twoFold M) (r.upper R F M n)

def Recipe.one (r : Recipe l τ k) (R t x y F : ℝ) (n : ℕ) :=
  r.restricted R F (atStop t x y F) n

def Recipe.oneTest (r : Recipe l τ k) (R : ℝ) :=
  ∀ t x y : ℝ, ShortTriple R t x y → Quiets l (r.one R t x y)

def Recipe.sound (r : Recipe l τ k) (R F : ℝ) (M : Shape) (n : ℕ) :=
  let J := r.upper R F M n
  Agrees r.setup (halfValue r.setup (twoFold M) J) ∧
  MeasureTheory.Integrable (glue r.setup (halfValue r.setup (twoFold M) J)) (prior M) ∧
  rootZ r.setup (twoFold M) J ≠ 0 ∧ reducedZ r.setup J ≠ 0

def Recipe.validCover (r : Recipe l τ k) (R : ℝ) :=
  ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ F in atTop, ∀ t x y : ℝ, ShortTriple R t x y → ∀ n,
      r.sound R F (atStop t x y F) n ∧
      |r.one R t x y F n - actualBill l k F (atStop t x y F) n| ≤ e F

end
end YMCS.Torus.ObservationGrid
