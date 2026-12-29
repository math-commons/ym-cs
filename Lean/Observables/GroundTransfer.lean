import GroundCost

/-!
# Convergence of the bare cost and the required one-sided replication estimate
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}

variable {Q : Period → ℝ} {r m j : ℕ} {q : Mesh 1}
variable {U : Spectrum (Stress.rect (relative P 1))} {W : Spectrum (Stress.rect Q)}
open Stencil

def replicateBound (k : ℤ) (ε : ℝ) (q : Mesh 1) :=
  (Stress.direct k q 0)^9 * exp (-(9*ε)/((q.sides 0).val:ℝ)) ≤
    Stress.direct k (enlarged q) 0

lemma replicate_iff (k : ℤ) (ε : ℝ) (q : Mesh 1) :
    replicateBound k ε q ↔ groundCost k q ≤ ε := by
  have b := (Stress.direct_list k q).top
  have c := (Stress.direct_list k (enlarged q)).top
  have a : 0 < ((q.sides 0).val:ℝ) := by exact_mod_cast (q.sides 0).pos
  rw [replicateBound,← log_le_log_iff (mul_pos (pow_pos b _) (exp_pos _)) c,
    log_mul (pow_pos b _).ne' (exp_pos _).ne',log_pow,log_exp,groundCost]
  push_cast
  field_simp
  constructor <;> intro h <;> linarith only [h]

lemma ground_limit (f : Replicas.Profile k Q) (W : Spectrum (Stress.rect Q)) (i : 0 < L) :
    Tendsto (Stress.levelAt k 0) (base 1 L) (𝓝 (-log (W.L L L 0))) :=
  (Stress.supported_level f W i i i 0 (W.heat L L i i).top).2

theorem ground_cost_limit (f : Replicas.Profile k Q) (W : Spectrum (Stress.rect Q)) (u : 0 < R)
    (n : ℕ) : Tendsto (groundCost k) (base 1 (length R n)) (𝓝 (variation W R n)) := by
  have i := long u n
  have v := ground_limit f W i
  have t := (ground_limit f W (by positivity : 0 < 3*length R n)).comp (enlarged_limit _)
  have y : Tendsto (fun q : Mesh 1 => lengths q 0) (base 1 (length R n)) (𝓝 (length R n)) :=
    tendsto_pi_nhds.mp (Stress.mesh_axes
      (ObservationGrid.cell (length R n) (length R n) (length R n))).2 0
  have h := y.mul ((t.div_const 9).sub v)
  rw [show -log (W.L (3*length R n) (3*length R n) 0) / 9 - -log (W.L (length R n)
      (length R n) 0) = log (W.L (length R n) (length R n) 0) -
        log (W.L (3*length R n) (3*length R n) 0) / 9 by ring] at h
  exact h.congr fun q => (cost_cancel k q).symm

#print axioms replicate_iff
#print axioms ground_limit
#print axioms ground_cost_limit

end YMCS.Five.Exterior.Slab.AlongTime
