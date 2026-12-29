import CenterForm

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open HighForm

def Controls {f : Space2 l M → ℝ} (m K : ℝ) (W : Form f) :=
  ∀ v, m * ‖v‖^2 ≤ inner ℝ (W.op v) v ∧ inner ℝ (W.op v) v ≤ K * ‖v‖^2

variable {β τ : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ}
variable (B : Branch l M β τ A)

def Controlled (m K : ℝ) (V : Field M) :=
  ∃ W : Form (bare l M τ (normalizedAction β A) V (B.center V)), Controls m K W

lemma form_at {m K : ℝ} (hm : 0 < m) (a : Space M)
    (h : ContDiffAt ℝ ω (physical B) (a,0)) (z : score (physical B) (a,0) = 0)
    (p : ∀ x, m * ‖x‖^2 ≤ block (physical B) (a,0) x x ∧
      block (physical B) (a,0) x x ≤ K * ‖x‖^2) :
    Controlled B m K (lift a) := by
  have hp : Positive (hessian (physical B) (a,0)) := by
    intro v hv
    rw [Stationary.pairing]
    exact lt_of_lt_of_le (mul_pos hm (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv))) (p v).1
  refine ⟨⟨_,Stationary.symmetric h,hp,second h z⟩,?_⟩
  intro v
  change _ ≤ inner ℝ (hessian (physical B) (a,0) v) v ∧ inner ℝ (hessian (physical B) (a,0) v) v ≤ _
  rw [Stationary.pairing]
  exact p v

/-- Same constants on every history for a given step, with a
neighborhood that at present may shrink. The form is that of the
actual stationary cost evaluated on left exponentials. -/
theorem controlled_near (l : ℕ+) {τ : ℝ} (ht : 0 < τ) :
    ∃ m K : ℝ, 0 < m ∧ 0 < K ∧
    ∀ {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ},
      Solved τ (fine l M) β C A →
      ∀ B : Branch l M β τ A, ∀ᶠ V in 𝓝 1, Controlled B m K V := by
  obtain ⟨m,K,hm,hK,n⟩ := normal_bounds l ht
  refine ⟨m/2,K+m/2,half_pos hm,by positivity,?_⟩
  intro M β C A old B
  obtain ⟨o,r,ha,_⟩ := data old
  have u := stable hm (regular_physical B r o ht ha) (critical B r o ht ha) (n r o ha B)
  filter_upwards [cont_coord.eventually u,recover_near] with V h e
  obtain ⟨hs,p,d,b⟩ := h
  rw [← e]
  refine ⟨⟨_,hs,p,d⟩,?_⟩
  intro v
  change _ ≤ inner ℝ (hessian (physical B) (coord V,0) v) v ∧
    inner ℝ (hessian (physical B) (coord V,0) v) v ≤ _
  rw [Stationary.pairing]
  exact b v

open scoped Matrix.Norms.L2Operator in
lemma previous_near {s : ℝ} (hs : 0 < s) (u : Matches A s)
    {V : Field M} {g : Frames M}
    (h : Small s (B.center V)) (k : Small s (rotate (expand l M g) (B.center V))) :
    Previous (normalizedAction β A) (B.center V) g := by
  have a : ∀ᶠ U in 𝓝 (B.center V), Small s U := by
    simp only [small_iff hs] at h ⊢
    exact Metric.isOpen_ball.mem_nhds h
  have b : Continuous (rotate (expand l M g)) := by
    unfold rotate
    fun_prop
  have c : ∀ᶠ U in 𝓝 (B.center V), Small s (rotate (expand l M g) U) := by
    apply (b.tendsto _).eventually
    simp only [small_iff hs] at k ⊢
    exact Metric.isOpen_ball.mem_nhds k
  filter_upwards [(at_displaced (B.center V)).eventually (a.and c)] with X hX
  exact congrArg (· / β) (u _ _ hX.1 hX.2)

end
end YMCS.Torus.Vacuum.Slice
