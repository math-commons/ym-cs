import CloverShellLayoutArms
/-! Convert transfer counts into the physical length increment, with no lost additive lattice constant. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}
variable (S T A E : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L))

lemma slope_cost (q : Mesh 1) (p : 0 < δ) (h : 0 ≤ t)
    (v : ((2*blocks δ q:ℕ):ℝ) * t ≤ B*d) :
    t ≤ (B/δ) * (q.a*d) := by
  have b : δ ≤ q.a * (blocks δ q:ℝ) := by
    rw [mul_comm,← div_le_iff₀ q.pos,blocks,Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have c : δ ≤ q.a * ((2*blocks δ q:ℕ):ℝ) := b.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : blocks δ q ≤ 2*blocks δ q)) q.pos.le)
  rw [div_mul_eq_mul_div,le_div_iff₀ p,mul_comm t]
  refine (mul_le_mul_of_nonneg_right c h).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left v q.pos.le).trans_eq (by ring)

def armMean (k : ℤ) (p : Label) (q : Mesh 1) :=
  target (beta 1 q.a) k p (0 : Site (dim (S.len q) (A.len q) (E.len q)))

def armDistance (q : Mesh 1) := |q.a * (S.len q:ℝ) - q.a * (T.len q:ℝ)|

lemma armDist_pos (q : Mesh 1) : 0 ≤ armDistance S T q := abs_nonneg _

lemma armDist_eq {q : Mesh 1} (e : T.len q = S.len q+d) :
    armDistance S T q = q.a * d := by
  have := q.pos
  rw [armDistance,e,Nat.cast_add,mul_add,show q.a * (S.len q:ℝ) - (q.a * S.len q + q.a * d) = -(q.a * d) by ring,abs_neg,abs_of_nonneg (by positivity)]

end Unpaired

end YMCS.Marked.Shell
end
