import CornerStable

/-!
# From finitely many calibrated replica readings to a lattice exterior bound
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Counts
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked
open Slab.AlongTime
open Slab.AlongTime.Lattice (density_bounds)
open Stress (TwoStep leafLog bareList bare_valid unitWeight normalize_sum)
variable {β ε α B C L R η μ z M : ℝ} {k : ℤ} {l d : ℕ}
variable {n j m t s x y a b c i r h K : ℕ}
variable {X D Y : ℕ → ℝ} {P : Period → ℝ} {q : Mesh 1}
variable {ι : Type*} {φ : Filter ι} {G : ι → Mesh 1}
variable {N H J : ι → ℕ} {U : Ultrafilter ι} {σ V W : ℝ}
open Torus.Bridge.Chart (dim)
open Torus.Vacuum.Forest (count)

def billAt (q : Mesh 1) (z : ℝ) (t x y : ℕ) :=
  z*(q.a*t*(q.a*x)*(q.a*y))

def reading (q : Mesh 1) (k : ℤ) (z : ℝ) (t x y m : ℕ) :=
  exp (Stress.panel q k (m*t) x y - m*billAt q z t x y)

theorem from_readings (q : Mesh 1) (v : 0 < d) (p : 2 ≤ t)
    (e : 0 ≤ ε) (c : ε ≤ 1/2) (u : factor d*ε < 1)
    (h : ∀ m, 0 < m → m ≤ d+1 → |reading q k z t x y m - (d:ℝ)| ≤ ε) :
    score (beta 1 q.a) k d t x y ≤ factor d*ε := by
  let b := count (dim t x y)*Stress.offset q k + billAt q z t x y
  have w := bare_valid k x y (Stencil.beta_pos q).le
  refine close_integer v le_rfl e c u _ h (valid w p)
    (div_pos (pow_pos w.top t) (exp_pos b)) ?_
  intro m hm
  have a : reading q k z t x y m =
      exp (leafLog (beta 1 q.a) k (m*t) x y - m*b) := by
    rw [reading,Stress.panel,ShortTrace.normalized,dim_size x y (by omega : 0 < t) hm,
      leafLog]
    congr 1
    unfold b
    ring
  rw [a,moment w p hm,exp_sub,exp_nat_mul,div_pow]
  have g := w.top
  field_simp

#print axioms from_readings

end YMCS.Five.Exterior.Counts
