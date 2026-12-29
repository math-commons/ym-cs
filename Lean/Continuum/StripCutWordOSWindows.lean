import StripCutWordOSSelected
/-! Accumulate finite windows of an arbitrary list of probe words. Each new window adds one probe and pads the older ones only at the far end. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
namespace Reconstruct
open MeasureTheory
open scoped ComplexOrder ComplexConjugate Classical InnerProductSpace NNReal
open MeasureTheory
open scoped ComplexOrder ComplexConjugate MatrixOrder Classical
open ObservationGrid (Candidate TrueLimit)
variable {g : ℝ} {k : ℤ} {G : Period → ℝ} {α L : ℕ → ℝ}
    {d : ℕ → ℕ} {σ : ℕ → ℕ → ℕ}
    {P : ℕ → ℕ → MatrixEntries} {Z : ℕ → ℝ → Mixed.Table} {E : ℝ → Mixed.Table}
variable {S : Spectrum F} {ρ : FiniteMeasure ℝ}
variable {Q : ℕ → MatrixEntries} {V : Mixed.Table} {τ : ℕ → ℝ} {ι : ℕ → ℕ}
variable {U : Families α R L d}

variable {D : ℕ → ℕ → ℕ} {H : ℕ → ℝ} {W₁ : ∀ j, Families α R L (D j)}


variable {A : Law} {m : ℝ}

abbrev ListWords (α : ℕ → ℝ) (R : ℝ) (L : ℕ → ℝ) (D : ℕ → ℕ → ℕ) :=
  ∀ n i, Probes α R (L i) (L i) (D n)

def depth (D : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => D 0
  | n+1 => fun i => depth D n i + D (n+1) i

def height (H : ℕ → ℝ) : ℕ → ℝ
  | 0 => H 0
  | n+1 => height H n + H (n+1)

lemma window_width (z : Tendsto α atTop (𝓝[>] 0)) (w : ∀ n, Width α R (D n) (H n))
    (n : ℕ) : Width α R (depth D n) (height H n) := by
  induction n with
  | zero => exact w 0
  | succ n ih =>
    have u : Tendsto (fun i => α i/R) atTop (𝓝 0) := by
      simpa using (tendsto_nhds_of_tendsto_nhdsWithin z).div_const R
    have v := ((show Tendsto _ _ _ from ih).add (w (n+1))).sub u
    rw [sub_zero] at v
    refine v.congr' (.of_forall fun i => ?_)
    simp only [depth,duration,Nat.cast_add,Nat.cast_one]
    ring

def addLast {e : ℕ → ℕ} (U : Families α R L d)
    (v : ∀ i, Probes α R (L i) (L i) e) (n : ℕ) :
    Families α R L (fun i => d i + e i) := fun j =>
  if j ≤ n then padded U e j else by
    rw [show (fun i => d i+e i) = (fun i => e i+d i) by funext i; exact add_comm _ _]
    exact padded (fun _ => v) d 0

def window (U : ListWords α R L D) : ∀ n, Families α R L (depth D n)
  | 0 => fun _ => U 0
  | n+1 => addLast (window U n) (U (n+1)) n

lemma window_clamp (U : ListWords α R L D) (n i : ℕ) :
    window U n (min i n) = window U n i := by
  cases n with
  | zero => rfl
  | succ n =>
    by_cases h : i ≤ n+1
    · rw [min_eq_left h]
    rw [min_eq_right (le_of_not_ge h),window,addLast,addLast,if_neg (by omega),if_neg (by omega)]

lemma window_prefix (U : ListWords α R L D) (n : ℕ) :
    (fun i => window U (n+1) (min i n)) = padded (window U n) (D (n+1)) := by
  funext i
  rw [window,addLast,if_pos (min_le_right _ _)]
  exact congrArg (fun u => fun j t => prependEmpty (u j t) (D (n+1) t))
    (window_clamp U n i)

end Reconstruct

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
