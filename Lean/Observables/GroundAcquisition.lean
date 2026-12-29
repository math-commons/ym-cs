import GroundReading

/-!
# Initial entropy has a finite continuum limit at each fixed spatial square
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
open MeasureTheory Torus.Rigid Cyclic
open Stress (leafLog bareList bare_valid)
variable {β : ℝ} {D : ℕ → ℝ} {N : Shape}

def entropy (Q : Period → ℝ) (W : Spectrum (Stress.rect Q)) (L : ℝ) :=
  log (Stress.heatMass (Stress.slice Q L L) (W.L L L) L)

lemma initial_identity (k : ℤ) (q : Mesh 1) : log (Stress.initialMass k q) = initial k q := by
  rw [Stress.initialMass,Stress.raw_identity k q (q.counts 2),
    log_div (exp_pos _).ne' (pow_pos (Stress.direct_list k q).top _).ne',log_exp,log_pow]
  rfl

lemma initial_converges (f : Replicas.Profile k Q) (W : Spectrum (Stress.rect Q)) (i : 0 < L) :
    Tendsto (initial k) (base 1 L) (𝓝 (entropy Q W L)) := by
  have b := Stress.initial_limit f W i i i
  have t : 0 < Stress.heatMass (Stress.slice Q L L) (W.L L L) L :=
    div_pos (exp_pos _) (rpow_pos_of_pos (W.heat L L i i).top _)
  exact (b.log t.ne').congr (initial_identity k)

lemma factor_identity (q : Mesh 1) (n : ℕ) :
    factorAt q n = lengths q 0 / (q.a*n) :=
  (mul_div_mul_left _ _ q.pos.ne').symm

lemma long_initial (q : Mesh 1) (n : ℕ) :
    ((enlarged q).sides 2).val ≤ n ↔ 3*lengths q 2 ≤ q.a*n := by
  change 3*(q.sides 2).val ≤ n ↔ 3*(q.a*(q.sides 2).val) ≤ _
  rw [mul_left_comm,mul_le_mul_iff_right₀ q.pos]
  exact_mod_cast Iff.rfl

lemma length_at (L : ℝ) (i : Axis) :
    Tendsto (fun q : Mesh 1 => lengths q i) (base 1 L) (𝓝 L) := by
  have t := tendsto_pi_nhds.mp (Stress.mesh_axes (ObservationGrid.cell L L L)).2 i
  fin_cases i <;> exact t

#print axioms initial_identity
#print axioms initial_converges
#print axioms factor_identity
#print axioms long_initial
#print axioms length_at

end YMCS.Five.Exterior.Slab.AlongTime
