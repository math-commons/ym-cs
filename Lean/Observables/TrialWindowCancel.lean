import TrialWindowTest

/-!
# Exact removal of the shared extensive price on the two squares
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime.Window
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}
variable {Q : Period → ℝ} {r m j N : ℕ} {τ : ℝ}
variable {W : Spectrum (Stress.rect Q)} {o : Mesh S}

open scoped InnerProductSpace ComplexConjugate
open Strip.Cutoff
variable {α₀ w₀ : ℕ → ℝ} {H H' : Strip.Cutoff.Panel} {c δ : ℝ}
variable {T : Tower (spacing L) w₀ g k L 1 1} {U : Tower (spacing L) w₀ g k L 3 3}

lemma rating_cancel (K c : ℝ) (p : 0 < x) (q : 0 < y) (u : 0 < z) :
    rating K (exp c*x) (exp c*y) (exp (9*c)*z) = rating K x y z := by
  rw [rating,rating,log_mul (exp_pos _).ne' p.ne',log_mul (exp_pos _).ne' q.ne',
    log_mul (exp_pos _).ne' u.ne',log_exp,log_exp]
  ring

def phase (L : ℝ) (i : ℕ) := Strip.Cutoff.reading (spacing L) L 1 i

def batch (T : Tower (spacing L) w₀ g k L 1 1) (i : ℕ) :=
  traceAt (T.list i) (phase L i)

def principal {x : ℝ} (T : Tower (spacing L) w₀ g k L x x) (i : ℕ) :=
  Strip.Cutoff.power (T.list i) (phase L i) 0

def rebate (w₀ : ℕ → ℝ) (L : ℝ) (i : ℕ) :=
  -((i+1:ℕ):ℝ)*charge (spacing L) w₀ L i

lemma batch_eq (u : 0 < L) (i : ℕ) :
    batch T i = exp (rebate w₀ L i) * ((T.panel i).T^(i+1)).trace.re := by
  rw [batch,phase,Strip.Cutoff.reading,single_ticks u]
  exact (power_sum (div_pos (spacing_pos u i) u) (T.panel i)
    (charge (spacing L) w₀ L i) (Nat.succ_pos i)).tsum_eq

lemma small_eq (u : 0 < L) (i : ℕ) :
    principal T i = exp (rebate w₀ L i) * maximum (T.panel i) (i+1) := by
  rw [principal,phase,Strip.Cutoff.reading,single_ticks u]
  exact power_tick (div_pos (spacing_pos u i) u) (T.panel i)
    (charge (spacing L) w₀ L i) (i+1) 0

lemma large_eq (u : 0 < L) (i : ℕ) :
    principal U i = exp (9*rebate w₀ L i) * maximum (U.panel i) (i+1) := by
  simp only [principal,phase,Strip.Cutoff.reading,single_ticks u,Strip.Cutoff.power,
    matched_charge (T':=U) u]
  have h := power_tick (div_pos (spacing_pos u i) u) (U.panel i)
    (9*charge (spacing L) w₀ L i) (i+1) 0
  unfold Strip.Cutoff.power at h
  rw [h]
  unfold maximum rebate
  ring

#print axioms rating_cancel
#print axioms batch_eq
#print axioms small_eq
#print axioms large_eq

end YMCS.Five.Exterior.Slab.AlongTime.Window
