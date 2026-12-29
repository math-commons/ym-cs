import GroundShift

/-!
# Exact cancellation in the bare one-step comparison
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

def enlarged (q : Mesh 1) := replicateSides (fun _ => 3) q

lemma enlarged_limit (L : ℝ) :
    Tendsto enlarged (base 1 L) (base 1 (3*L)) := by
  apply replicate_limit
  intro i
  fin_cases i <;> change 3 * L = ((3:ℕ):ℝ) * L <;> norm_num

lemma enlarged_price (q : Mesh 1) (k : ℤ) :
    Stress.price (enlarged q) k ((enlarged q).sides 0).val ((enlarged q).sides 1).val =
      9 * Stress.price q k (q.sides 0).val (q.sides 1).val := by
  change (↑(3*(q.sides 0).val):ℝ)*(↑(3*(q.sides 1).val):ℝ)*Stress.offset q k =
    9 * ((↑(q.sides 0).val:ℝ)*(↑(q.sides 1).val:ℝ)*Stress.offset q k)
  push_cast
  ring

lemma priced_top (k : ℤ) (q : Mesh 1) :
    Stress.levelAt k 0 q =
      (Stress.price q k (q.sides 0).val (q.sides 1).val - log (Stress.direct k q 0)) / q.a := by
  rw [Stress.levelAt,ShortTrace.energy,Stress.list_identity,
    log_mul (exp_pos _).ne' (Stress.direct_list k q).top.ne',log_exp]
  ring

def groundCost (k : ℤ) (q : Mesh 1) :=
  ((q.sides 0).val:ℝ) * (log (Stress.direct k q 0) - log (Stress.direct k (enlarged q) 0) / 9)

theorem cost_cancel (k : ℤ) (q : Mesh 1) :
    groundCost k q =
      lengths q 0 * (Stress.levelAt k 0 (enlarged q) / 9 - Stress.levelAt k 0 q) := by
  rw [groundCost,priced_top,priced_top,enlarged_price,show (enlarged q).a = q.a from rfl]
  change _ = (q.a*((q.sides 0).val:ℝ))*_
  have t := q.pos
  field_simp
  ring

#print axioms enlarged_limit
#print axioms enlarged_price
#print axioms priced_top
#print axioms cost_cancel

end YMCS.Five.Exterior.Slab.AlongTime
