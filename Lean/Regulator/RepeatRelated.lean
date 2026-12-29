import RepeatLift
import RepeatHop
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open WilsonFree
namespace Repeated
variable {ε : ℝ} {U : Field M} {V : Field N} {x : Site M} {y : Site N} {m : ℕ}

variable {v v' : State M → ℂ} {w w' : State N → ℂ}


lemma Related.mono (h : Related x y n v w) (p : m ≤ n) : Related x y m v w :=
  fun z a => h z (fun i => (a i).trans (by exact_mod_cast p))

lemma Related.add (h : Related x y n v w) (j : Related x y n v' w') :
    Related x y n (v+v') (w+w') := by
  intro z a c
  simp only [Pi.add_apply,mul_add,h z a,j z a]

lemma Related.sub (h : Related x y n v w) (j : Related x y n v' w') :
    Related x y n (v-v') (w-w') := by
  intro z a c
  simp only [Pi.sub_apply,mul_sub,h z a,j z a]

lemma Related.smul (h : Related x y n v w) (t : ℝ) :
    Related x y n (t • v) (t • w) := by
  intro z a c
  simp only [Pi.smul_apply,mul_smul_comm,h z a]

lemma relate_sum {f : Axis → State M → ℂ} {g : Axis → State N → ℂ}
    (h : ∀ i, Related x y n (f i) (g i)) :
    Related x y n (∑ i, f i) (∑ i, g i) := by
  intro z a c
  simp only [Finset.sum_apply,mul_sum]
  exact sum_congr rfl fun i _ => h i z a c

lemma turn_prev (x : Site M) (z : Offset) (i : Axis) :
    turn x (z-e i) = turn x z * seam (atOffset x (z-e i)) i := by
  have u := turn_next x (z-e i) i
  rw [sub_add_cancel] at u
  rw [u,mul_assoc,sign_sq,mul_one]

lemma Related.along (d : Same x y U V) (h : Related x y (n+1) v w)
    (i : Axis) (a : SpinBlock) :
    Related x y n (advance U i a *ᵥ v) (advance V i a *ᵥ w) := by
  intro z j c
  rw [forwards,forwards,← at_next,← at_next,mul_sum,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  have q := h _ (j.inc i) b
  rw [turn_next,turn_next] at q
  rw [d z i]
  convert congrArg (fun t => a c.2 b.2 * (V (atOffset y z,i)).val c.1 b.1 * t) q using 1 <;>
    ring

lemma Related.against (d : Same x y U V) (h : Related x y (n+1) v w)
    (i : Axis) (a : SpinBlock) :
    Related x y n ((advance U i a)ᴴ *ᵥ v) ((advance V i a)ᴴ *ᵥ w) := by
  intro z j c
  rw [backwards,backwards,← at_prev,← at_prev,mul_sum,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  have q := h _ (j.dec i) b
  rw [turn_prev,turn_prev] at q
  simp only [d (z-e i) i,star_mul,sign_star]
  convert congrArg (fun t => star (a b.2 c.2) *
    star ((V (atOffset y (z-e i),i)).val b.1 c.1) * t) q using 1 <;> ring

end Repeated

end
end YMCS.Torus.Vacuum.Forest
