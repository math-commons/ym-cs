import GibbsBallShift
set_option autoImplicit false
open MeasureTheory Metric Real Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.Gibbs
open Function Conditioned
variable {I J : Type} [Fintype I] [DecidableEq I]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {R : ℝ}
    {P h : (I → E) → ℝ}
open Conditioning
variable {N b : ℝ} {A : Cover I J N} {a : I → ℝ} {H : I → I → ℝ}


def plain (I : Type) : Cover I I 0 :=
  ⟨fun _ _ => 0,id,fun _ _ => le_rfl,fun _ _ _ => by simp,fun _ _ => rfl,
    fun _ _ _ _ => le_rfl⟩

variable {s : ℝ}

def movement (μ : Measure E) (s R : ℝ) (P h : (I → E) → ℝ) :=
  |avg (product μ s) P h - avg (product μ R) P h|

lemma move_initial (μ : Measure E) [μ.IsAddHaarMeasure]
    (p : 0 < s) (u : s ≤ R) (c : Continuous P) {δ : ℝ} (W : Cell I J δ) :
    Admissible W R (movement μ s R P) (2*R) := by
  have r := p.trans_le u
  letI := prob_cube I μ r
  letI := prob_cube I μ p
  refine ⟨by positivity,?_⟩
  intro f d a y l
  have e := (cube (I := I) μ r).diff c d (continuous_const (y := f 0))
    (fun x hx => l.bound y r.le hx W)
  have w := (cube (I := I) μ p).diff c d (continuous_const (y := f 0))
    (fun x hx => l.bound y r.le (grow hx u) W)
  rw [(cube μ r).const c] at e
  rw [(cube μ p).const c] at w
  rw [abs_sub_comm] at e
  exact (abs_sub_le _ _ _).trans ((add_le_add w e).trans_eq (by ring))

lemma Tame.site_move (t : Tame A b R P H)
    (μ : Measure E) [μ.IsAddHaarMeasure] (dim : Module.finrank ℝ E = 3)
    (p : 0 < s) (q : R/2 ≤ s) (u : s ≤ R)
    (d : Continuous h) (y : ∀ i, 0 ≤ a i) (l : Lip R h a) (i : I) :
    |avg (product μ s) P h-avg (product μ s) P (K μ R P h i)| ≤ 512/R*a i := by
  have r := p.trans_le u
  letI := prob_cube I μ p
  rw [← stationary μ p t.cont d i]
  apply (cube μ p).diff t.cont (K_cont μ p t.cont d i) (K_cont μ r t.cont d i)
  intro x hx
  have e := grow hx u
  refine ball_shift μ dim (section_cont t.cont i x) ?_ r q u (section_cont d i x)
    (z := h x) ?_
  · exact fun _ f _ g => t.slope.two e i f g
  exact fun z hz => (l _ e i _ hz).trans (mul_le_mul_of_nonneg_left (diam hz (e i)) (y i))

end YMCS.Gibbs
end
