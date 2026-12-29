import NoDrift
/-!
# Initial odd-mode control from one long side per spectator
The geometric half-cut law and a long-side exclusion are explicit inputs.
The law below only uses time one on the first cut and width two on the second.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox

namespace Schedule
variable {B : Schedule} {l j r x y q : ℕ} {U : Modes}

def oddSum (B : Schedule) (l j : ℕ) (U : Modes) (t x y : ℕ) : ℝ :=
  portion (U x y) (B.scaledWeights l j x y) t

def shift (B : Schedule) (l j : ℕ) (U : Modes) (t x y : ℕ) : ℝ :=
  primed (B.logs l j) (t,x,y) - 2*B.oddSum l j U t x y

def Exchange (B : Schedule) (l j : ℕ) (U : Modes) :=
  ∀ q y : ℕ, 0 < q → 0 < y → B.shift l j U 1 (2*q) y = B.shift l j U q 2 y

def LongSide (B : Schedule) (l j r : ℕ) (U : Modes) : Prop :=
  ∀ y : ℕ, 2 ≤ y → y ≤ spanAt r →
    ∃ q : ℕ, 0 < q ∧ 2*q ≤ spanAt r ∧ B.OnlyLight l j U (2*q) y

lemma small_portion (a : Fit (B.logs l j) r) (h : Inside r x y)
    (v : B.OnlyLight l j U x y) {n : ℕ} (p : 0 < n) :
    B.oddSum l j U n x y ≤ 16*tiny := by
  have g := subset_small (B.line l j x y) (original_three a h) v
  exact (portion_power (B.line l j x y) (U x y) p).trans
    ((pow_le_pow_left₀ (tsum_nonneg (Set.indicator_nonneg
      (fun i _ => (B.line l j x y).1 i))) g n).trans
      (pow_le_of_le_one (by unfold tiny; norm_num) (by unfold tiny; norm_num) p.ne'))

lemma double_width (a : Fit (B.logs l j) r) (d : B.Exchange l j U)
    (p : 0 < q) (m : 2*q ≤ spanAt r) (i : 2 ≤ y) (b : y ≤ spanAt r) :
    B.OnlyLight l j U (2*q) y ↔ B.OnlyLight l j U 2 y := by
  have v := (fit_grid a).2
  have z : 0 < y := two_pos.trans_le i
  have h : (2*q)*y ≤ spanAt r^2 := by rw [sq]; exact Nat.mul_le_mul m b
  have h' : q*2*y ≤ spanAt r^2 := by rwa [Nat.mul_comm q 2]
  have h₁ : Inside r (2*q) y := ⟨by omega,z,h⟩
  have h₂ : Inside r 2 y := ⟨two_pos,z,by rw [sq]; exact Nat.mul_le_mul (by omega) b⟩
  have t : 1*(2*q)*y ≤ spanAt r^2 := by simpa using h
  have A := (thrice v h₁.1 z one_pos t).1
  have T := (thrice v two_pos z p h').1
  simp only [one_mul] at A T
  have k := d q y p z
  unfold shift at k
  constructor
  · intro w
    have s := small_portion a h₁ w one_pos
    apply heavy_excluded (B.line l j 2 y) v two_pos z p h'
    change B.oddSum l j U q 2 y ≤ _
    have r₁ := (abs_le.mp A).1
    have r₂ := (abs_le.mp T).2
    unfold tiny at r₁ r₂ s
    linarith only [r₁,r₂,k,s]
  · intro w
    have s := small_portion a h₂ w p
    apply heavy_excluded (B.line l j (2*q) y) v h₁.1 z one_pos t
    change B.oddSum l j U 1 (2*q) y ≤ _
    have r₁ := (abs_le.mp A).2
    have r₂ := (abs_le.mp T).1
    unfold tiny at r₁ r₂ s
    linarith only [r₁,r₂,k,s]

theorem seed (a : Fit (B.logs l j) r) (d : B.Exchange l j U) (v : B.LongSide l j r U) :
    Initial r (B.rate l j r U) := by
  apply initial_rate a
  rintro x y ip iq ⟨m,rfl⟩ jp jq
  obtain ⟨n,p,q,h⟩ := v y jp jq
  rw [← two_mul] at ip iq ⊢
  exact (double_width a d (by omega : 0 < m) iq jp jq).mpr
    ((double_width a d p q jp jq).mp h)

end Schedule

#print axioms Schedule.small_portion
#print axioms Schedule.double_width
#print axioms Schedule.seed

end FiveBox
end YMCS.Marked.FiniteLevel
