import SinglePenaltyLimit

/-!
# A strict integer cutoff with no margin in the effective count
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}

open Slab LimitRank Torus.ObservationGrid
open YMCS.Marked
variable {P : Period → ℝ} {k : ℤ} {g₂ S z M : ℝ} {l d : ℕ}

variable {N V u : ℝ} {w : ℕ → ℝ}

def score3 (F : Box) (B : ℝ) := purityInv F 2 2 + B*√(loss F)
def raw3 (g : ℝ) (k : ℤ) (B : ℝ) (o : Mesh S) :=
  (rawMoment g k o 2)⁻¹ + B * √(rawMoment g k o 3 / (rawMoment g k o 2)^2 - 1)

lemma score3_mono (F : Box) : Monotone (score3 F) :=
  fun _ _ i => add_le_add_right (mul_le_mul_of_nonneg_right i (sqrt_nonneg _)) _

lemma one_score3 (a : Trace F) (q : 0 ≤ C) : 1 ≤ score3 F C := by
  obtain ⟨w,h⟩ := a.moments two_pos two_pos
  exact h.one_le.trans (le_add_of_nonneg_right (mul_nonneg q (sqrt_nonneg _)))

theorem root_cover (a : Trace F) (e : 0 < ε)
    (b : score3 F (((r:ℝ)+1)/√ε) < (r:ℝ)+1)
    (l : HeatList (fun t => F t 2 2) X) : fraction X r 1 < ε := by
  let N := purityInv F 2 2
  let p := (r:ℝ)+1
  have j : 0 < p := by unfold p; positivity
  change N+p/√ε*√(loss F) < p at b
  have m : N < p := lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) b
  have q : 0 < 1-N/p := sub_pos.mpr ((div_lt_one j).mpr m)
  have h : N ≤ p*(1-(1-N/p)) := by rw [sub_sub_cancel,mul_div_cancel₀ _ j.ne']
  have d := defect_tail (F:=F) (x:=2) (y:=2) l q.le h
  have c : √(loss F) < √ε*(1-N/p) := by
    rw [div_mul_eq_mul_div,← lt_sub_iff_add_lt',div_lt_iff₀ (by positivity)] at b
    apply lt_of_mul_lt_mul_left _ j.le
    convert b using 1
    field_simp
  have z := pow_lt_pow_left₀ c (sqrt_nonneg _) (by decide : (2:ℕ) ≠ 0)
  rw [sq_sqrt (loss_nn a),mul_pow,sq_sqrt e.le] at z
  exact lt_of_mul_lt_mul_right (d.trans_lt z) (sq_nonneg _)

def Adequate (r : ℕ) (B : ℝ) :=
  ∀ {g : ℝ} {m : ℤ} {Q : Period → ℝ} {L : ℝ},
    Candidate g m Q → 0 < g → 0 < L → score3 (box Q L) B < r+1 → Stable (Stress.rect Q) r

theorem adequate (o : 0 < r) : ∀ᶠ B in atTop, Adequate r B := by
  obtain ⟨ε,e,h⟩ := positive o
  filter_upwards [eventually_ge_atTop (((r:ℝ)+1)/√(r.factorial*ε))] with B v
  intro g m Q L a q i b
  have t := unpriced q a i
  obtain ⟨X,l⟩ := t.lists two_pos two_pos
  exact h.population a q i ⟨X,l,(root_cover t (by positivity) ((score3_mono _ v).trans_lt b) l).le⟩

#print axioms score3_mono
#print axioms one_score3
#print axioms root_cover
#print axioms adequate

end YMCS.Five.Exterior.OneSquare
