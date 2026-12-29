import CrossoverMarked

/-!
# A common short physical length for all bounded-aspect targets
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical NNReal
namespace YMCS.Five.Exterior.Counts.Crossover
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked
open Slab.AlongTime
open Stress (bareList bare_valid)
open Corner.Clover (Window Domain aspect bulkWeight)
open Corner.Dominance (Frame)
open PrimeTrace (heat)
variable {β M σ : ℝ} {k : ℤ} {l d : ℕ}
variable {n m j i a b c s t x y u v J K : ℕ}
variable {α : Type} {φ : Filter α} {V : Ultrafilter α} {G : α → Mesh 1}
variable {L U T X Y : α → ℕ} {A B : Fin d → ℝ≥0}

open InfiniteBox.Discrete (number)
open Corner.Dominance (stretch_eq)

open Corner

variable {ρ : ℝ}

variable {T' X' Y' : α → ℕ} {f g h z : ℝ}
open PrimeTrace (elements detect read_elements heat_zero)

variable {H : α → Mesh 1} {j₀ : Axis}

variable {D : α → Mesh 1}


open Dominance (Approximates reads paid sampleSum Squared)
open Torus.Bridge Torus.Rigid
open Stress (unitWeight)
variable {r : α → ℕ} {W : α → Torus.Bridge.Chart.Input → ℂ} {C : ℝ}
variable {b₀ : Fin d → ℝ} {c₀ : α → Fin d → ℝ}

variable {S : Finset ℝ} {c b : ℝ → ℝ}

variable {I J : Type} {P : ℕ → ℝ} {D₀ : ℕ → ℝ → ℝ}
variable {κ : I → ℝ} {τ : J → ℝ} {Λ : I → ℝ → ℝ} {Γ : J → ℝ → ℝ}

variable {K₁ : Type} {υ : K₁ → ℝ}
variable {P₁ : J → K₁ → ℝ → ℝ} {P₂ : K₁ → I → ℝ → ℝ} {P₃ : I → J → ℝ → ℝ}
variable {R : I → J → K₁ → α → ℝ}

def rootLength (w : Mesh 1) (t : ℕ) := √(w.a * t)
def short (w : Mesh 1) (t : ℕ) := ⌈rootLength w t / w.a⌉₊
def innerLength (G : α → Mesh 1) (T : α → ℕ) (i : α) := short (G i) (T i)

lemma root_sq (w : Mesh 1) (t : ℕ) : rootLength w t ^ 2 = w.a*t :=
  Real.sq_sqrt (mul_nonneg w.pos.le (Nat.cast_nonneg _))

lemma short_size (w : Mesh 1) (t : ℕ) :
    w.a * short w t ∈ Set.Icc (rootLength w t) (rootLength w t + w.a) := by
  have y := w.pos
  have h : 0 ≤ rootLength w t := sqrt_nonneg _
  constructor
  · rw [mul_comm,← div_le_iff₀ y]
    exact Nat.le_ceil _
  have u := (Nat.ceil_lt_add_one (div_nonneg h y.le)).le
  have r := mul_le_mul_of_nonneg_left u y.le
  rwa [mul_add,mul_div_cancel₀ _ y.ne',mul_one] at r

lemma short_ratio (w : Mesh 1) (a : 0 < t) (e : w.a ≤ rootLength w t) :
    (short w t:ℝ) / t ≤ 2 / rootLength w t ∧ (t:ℝ) / short w t ≤ rootLength w t := by
  have m := w.pos
  have n : 0 < (t:ℝ) := by exact_mod_cast a
  have u : 0 < rootLength w t := Real.sqrt_pos.mpr (mul_pos m n)
  have b := short_size w t
  have p : 0 < (short w t:ℝ) := pos_of_mul_pos_right (u.trans_le b.1) m.le
  constructor
  · rw [div_le_div_iff₀ n u]
    apply le_of_mul_le_mul_left _ m
    have z := mul_le_mul_of_nonneg_right (b.2.trans (show rootLength w t+w.a ≤
      2*rootLength w t by linarith)) u.le
    linarith only [z,root_sq w t]
  rw [div_le_iff₀ p]
  apply le_of_mul_le_mul_left _ m
  linarith only [root_sq w t,mul_le_mul_of_nonneg_left b.1 u.le]

lemma Scale.root (a : Scale φ G T) :
    Tendsto (fun i => rootLength (G i) (T i)) φ atTop :=
  Real.tendsto_sqrt_atTop.comp a.diverge

lemma Scale.short_top (a : Scale φ G T) :
    Tendsto (fun i => (G i).a * innerLength G T i) φ atTop :=
  tendsto_atTop_mono (fun _ => (short_size ..).1) a.root

#print axioms root_sq
#print axioms short_size
#print axioms short_ratio
#print axioms Scale.root
#print axioms Scale.short_top

end YMCS.Five.Exterior.Counts.Crossover
