import WilsonCuts
/-!
# Ordinary Wilson exchange on the fixed-level schedules
The signed polynomial approximation has a common normalization on every
axis ordering. Take its limit first and then take the logarithm.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

open Torus.Bridge.Chart

lemma real_exchange {β : ℝ} (p : 0 ≤ β) (k : ℤ) (s a b : ℕ) :
    (Z (dim s a b) β k).re = (Z (dim s b a) β k).re := by
  have flip : dim s a b = dim s b a ∘ (Equiv.swap (0 : Axis) 1) := by
    funext i
    fin_cases i <;> rfl
  exact tendsto_nhds_unique
    ((signed_limit p k (dim s a b)).congr fun j => by rw [flip,signed_order])
    (signed_limit p k (dim s b a))

namespace Schedule

variable (B : Schedule) (l j : ℕ) {t x y : ℕ}

theorem exchange_logs (p : 0 < t) (q : 0 < x) (r : 0 < y) :
    B.logs l j (t,x,y) = B.logs l j (t,y,x) := by
  have h : 0 ≤ beta 1 (B.spacing j) := by
    have z := B.spacing_pos j
    unfold beta
    positivity
  rw [B.log_eq l j p,B.log_eq l j p,panelLog,panelLog,B.side_exact _ q,B.side_exact _ r,
    Stress.leafLog,Stress.leafLog,real_exchange h]

theorem exchange_primed (p : 0 < t) (q : 0 < x) (r : 0 < y) :
    primed (B.logs l j) (t,x,y) = primed (B.logs l j) (t,y,x) := by
  rw [primed,primed,B.exchange_logs l j p q r]
  congr 2
  simp only [vol]
  ring

/-- The two tilted statements are the only geometric inputs required
for propagation, apart from the rational seed. -/
structure Tilted (B : Schedule) (l j : ℕ) (U : Modes) : Prop where
  half : ∀ t x y, 0 < t → 0 < x → 0 < y →
    B.shift l j U t (2*x) y = B.shift l j U x (2*t) y
  spectator : ∀ t y, 0 < t → 0 < y → Even y →
    Torus.ShortTrace.Moments (fun x => B.shift l j U t y x)

theorem Tilted.cuts {B : Schedule} {l j : ℕ} {U : Modes} (h : B.Tilted l j U) :
    B.Cuts l j U :=
  ⟨fun _ _ _ p q r => B.exchange_primed l j p q r,h.half,h.spectator⟩

end Schedule

#print axioms real_exchange
#print axioms Schedule.exchange_logs
#print axioms Schedule.exchange_primed
#print axioms Schedule.Tilted.cuts

end FiveBox
end YMCS.Marked.FiniteLevel
