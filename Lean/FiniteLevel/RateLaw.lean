import RateOdds
/-!
# The gap on one rectangle as a function of its odds
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Rectangle.Quant
open Torus Torus.ShortTrace Torus.ObservationGrid
open Five Five.Exterior Five.Exterior.LimitRank Five.Exterior.Slab InfiniteBox
open Stress.Time (share scale_list tail_power)
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
variable {l d : ℕ} {S : ℝ}
variable {a b c h p q r u v w : ℝ}

variable {m d₀ A B C H D E G U : ℝ}
def Gives (x A : ℝ) :=
  ∀ {F : Box} {R : ℝ}, Trace F → 0 < R →
    Slab.defect F R ≤ 1-1/(1+x) → ∃ T, SquareAt F T (A/R)

structure SmallOdds (δ x : ℝ) : Prop where
  pos : 0 < x
  first : x ≤ δ
  size : 9*x ≤ 1
  power : (9*x)^δ ≤ δ^2/8
  rate : 0 < margin δ x

theorem law (p : 0 < δ) (u : δ < 1) (a : SmallOdds δ x) (b : 0 < A)
    (e : A ≤ margin δ x) : Gives x A := by
  intro F R h c g
  have z := trial_pos p a.pos
  have t := mul_le_mul_of_nonneg_left (trial_le u a.pos) (by norm_num : (0:ℝ) ≤ 9)
  have w := room p u z ((rpow_le_rpow (by positivity) t p.le).trans a.power) (t.trans a.size)
  have d : Wins F R 2 (trial δ x) := by
    rw [defect_eq] at g
    exact (trial_power p u a.pos a.first).trans (by linarith only [g])
  refine (pace p u).start (by linarith) h c (div_pos b c) z ?_ w d
  rw [div_mul_cancel₀ _ c.ne']
  linarith only [e,fee_bound p u,margin_le p u a.pos]

theorem SmallOdds.bound (p : 0 < δ) (u : δ < 1) (a : SmallOdds δ x) :
    Gives x (log (2/x)-1-8*δ) :=
  law p u a a.rate le_rfl

#print axioms law
#print axioms SmallOdds.bound
end YMCS.Marked.FiniteLevel.Rectangle.Quant
