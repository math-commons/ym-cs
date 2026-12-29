import SingleDefect

/-!
# One penalized three-trace score at any rank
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

def loss (F : Box) := exp (bend F 2 2) - 1

def penalty (F : Box) (B : ℝ) := purityInv F 2 2 + B * loss F

lemma loss_nn (a : Trace F) : 0 ≤ loss F := by
  obtain ⟨w,h⟩ := a.moments two_pos two_pos
  have d := h.defect
  have s : 0 ≤ purityInv F 2 2 * loss F := d.tsum_eq ▸
    tsum_nonneg fun j => mul_nonneg (h.nn j) (sq_nonneg _)
  exact nonneg_of_mul_nonneg_right s h.positive

lemma one_penalty (a : Trace F) (q : 0 ≤ C) : 1 ≤ penalty F C := by
  obtain ⟨w,h⟩ := a.moments two_pos two_pos
  exact h.one_le.trans (le_add_of_nonneg_right (mul_nonneg q (loss_nn a)))

lemma penalty_mono (a : Trace F) : Monotone (penalty F) :=
  fun _ _ q => add_le_add_right (mul_le_mul_of_nonneg_right q (loss_nn a)) _

lemma penalty_cover (q : 0 < u) (w : 0 < ε) (a : Trace F) (o : C ≤ (r+1:ℝ)*(1-u))
    (j : 0 < C) (b : penalty F (C/(ε*u^2)) ≤ C)
    (l : HeatList (fun t => F t 2 2) X) : fraction X r 1 ≤ ε := by
  unfold penalty at b
  have m := div_pos j (by positivity : 0 < ε*u^2)
  have v := (le_add_of_nonneg_right (mul_nonneg m.le (loss_nn a))).trans b
  have h : C/(ε*u^2)*loss F ≤ C :=
    (le_add_of_nonneg_left (exp_pos _).le).trans b
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at h
  have d := defect_tail (F:=F) (x:=2) (y:=2) l q.le (v.trans o)
  exact le_of_mul_le_mul_right (d.trans (le_of_mul_le_mul_left h j)) (by positivity)

theorem universal_penalty (o : 0 < r) (j : 0 < C) (w : C < r + 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ {g : ℝ} {m : ℤ} {Q : Period → ℝ} {L : ℝ},
      Candidate g m Q → 0 < g → 0 < L → penalty (box Q L) B ≤ C → Stable (Stress.rect Q) r := by
  obtain ⟨ε,e,h⟩ := positive o
  let u := 1-C/(r+1:ℝ)
  have q : 0 < u := sub_pos.mpr ((div_lt_one (by positivity)).mpr w)
  have v : C ≤ (r+1:ℝ)*(1-u) := by
    unfold u
    rw [sub_sub_cancel,mul_div_cancel₀ _ (by positivity)]
  refine ⟨C/(r.factorial*ε*u^2),by positivity,?_⟩
  intro g m Q L a i t b
  have p := unpriced i a t
  obtain ⟨X,l⟩ := p.lists two_pos two_pos
  exact h.population a i t ⟨X,l,penalty_cover q (by positivity) p v j b l⟩

#print axioms loss_nn
#print axioms one_penalty
#print axioms penalty_mono
#print axioms penalty_cover
#print axioms universal_penalty

end YMCS.Five.Exterior.OneSquare
