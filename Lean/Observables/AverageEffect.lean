import AverageIterate

/-!
# One averaged comparison on a trace-budgeted effect
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare.Gibbs.Average
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}


open Slab LimitRank Torus.ObservationGrid
open YMCS.Marked
variable {P : Period → ℝ} {k : ℤ} {g₂ S z M : ℝ} {l d : ℕ}

variable {N u B : ℝ} {w : ℕ → ℝ}
variable {m : ℕ}

open Slab.AlongTime.Pressure
open LimitRank (dens)
variable {A D K a c : ℝ} {G : ι → Box} {v v' : ι → ℝ}

variable {w₀ : ι → ℝ}

variable {μ : ℝ} {V₀ : Spectrum (Stress.rect P)}

open Strip.Cutoff Slab.Integrated
open scoped InnerProductSpace ComplexConjugate
variable {α prices : ℕ → ℝ} {H : Strip.Cutoff.Panel}
  {T₀ : Tower α prices g₂ k R x y} {q : ℝ}
  {E : Type} [AddCommGroup E] [Module ℂ E] {π₀ : Slab.V H →ₗ[ℂ] E}


open Matrix
open scoped ComplexOrder MatrixOrder
variable {P₀ Q₁ W₁ : Matrix H.J H.J ℂ}
  {τ : ℕ → ℝ}

structure Effect (H : Strip.Cutoff.Panel) (P : Matrix H.J H.J ℂ) (r : ℕ) : Prop where
  pos : P.PosSemidef
  other : (1-P).PosSemidef
  budget : P.trace.re ≤ r

def Test (H : Strip.Cutoff.Panel) (r m : ℕ) (ε : ℝ) :=
  warm H ∧ ∃ P : Matrix H.J H.J ℂ, Effect H P r ∧
    ∃ q : ℝ, 0 ≤ q ∧ q^m ≤ ε ∧
      moment H (1-P) (m+m+1) ≤ q * mean H m * moment H (1-P) (m+m)

theorem capture (a : Effect H P₀ r) (p : warm H) (i : 0 < m) (o : 0 ≤ q) (k : q^m ≤ ε)
    (g : moment H (1-P₀) (m+m+1) ≤ q * mean H m * moment H (1-P₀) (m+m)) :
    (1-ε) * total H (m+m) ≤ moment H P₀ (m+m) := by
  have d := (mean_pos p i).le
  have b := advance a.other (mul_nonneg o d) g
  rw [mul_pow,complement,complement] at b
  have u := mul_le_mul_of_nonneg_left (sub_le_self (total H m) (nn a.pos m))
    (mul_nonneg (pow_nonneg o m) (pow_nonneg d m))
  rw [mul_assoc (q^m)] at u
  have v := mul_le_mul k (future p i m)
    (mul_nonneg (pow_nonneg d m) (total_pos p i).le) ((pow_nonneg o m).trans k)
  linarith only [b,u,v]

theorem Test.trial (a : Test H r m ε) (i : 0 < m) (u : 0 < δ) (c : ℝ) :
    TrialLoss (Strip.Cutoff.power (Strip.Cutoff.weights H c δ) (δ*((m+m:ℕ):ℝ))) r ε := by
  obtain ⟨p,P,e,q,o,k,g⟩ := a
  exact unpriced_trial e.pos e.other e.budget u c (add_pos i i) (capture e p i o k g)

#print axioms capture
#print axioms Test.trial

end YMCS.Five.Exterior.OneSquare.Gibbs.Average
