import PairedCenters

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

/-- A record of the particular minimizing choices. Both the response
and the real comparison refer to exactly those choices. -/
inductive Solved (τ : ℝ) : (N : Shape) → ℝ → Schur.Cov N → (Field N → ℝ) → Prop where
  | start (N : Shape) {β : ℝ} (hb : 0 < β) :
      Solved τ N β (Schur.wilson N) (fun U => β * energy U)
  | step {l : ℕ+} {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)}
      {A : Field (fine l M) → ℝ}
      (old : Solved τ (fine l M) β C A) (ht : 0 < τ) (hl : 2 ≤ l.val)
      (B : Branch l M β τ A) (hc : Continuous B.output)
      (smooth : ContDiffAt ℝ ω (selected B) 0)
      (unique : ∀ᶠ p in 𝓝 (0:Space M × Space2 l M),
        score (testCost l M β τ A) p = 0 ↔ selected B p.1 = p.2)
      {q : ℝ} (h : 0 < q) (p : Paired B q) :
      Solved τ M (β/l.val) (Schur.step l M τ C) B.output

theorem data {β τ : ℝ} {D : Schur.Cov M} {F : Field M → ℝ} (s : Solved τ M β D F) :
    Schur.Orbit τ M β D ∧ Tower M β D F ∧ Regular F ∧ ∃ q, 0 < q ∧ Matches F q := by
  induction s with
  | start N hb =>
    exact ⟨.start N hb,.bare N hb,regular_wilson _,1,one_pos,
      fun V g _ _ => congrArg (_ * ·) (energy_rotated g V)⟩
  | step _ ht hl B hc _ _ _ _ ih =>
    obtain ⟨o,r,h,k⟩ := ih
    obtain ⟨q,hq,e,_⟩ := paired_near B k r o ht h
    exact ⟨.advance o hl,.step r ht B hc,regular_output B r o ht h,q,hq,e⟩

variable {β τ : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ}


theorem next_solution (s : Solved τ (fine l M) β C A) (ht : 0 < τ) (hl : 2 ≤ l.val) :
    ∃ B : Branch l M β τ A, Solved τ M (β/l.val) (Schur.step l M τ C) B.output ∧
      FieldAt (fun a : Space M => B.center (lift a)) 0 ∧
      ∃ q, 0 < q ∧ Paired B q ∧ Matches B.output q ∧ Basin B q := by
  obtain ⟨o,r,h,k⟩ := data s
  obtain ⟨base,c,z,a⟩ := tower_properties r
  obtain ⟨B,hc,_,_⟩ := block_exists base ht a z c
  obtain ⟨q,hq,e,p⟩ := paired_near B k r o ht h
  obtain ⟨u,hu,f⟩ := obtain_pair (strict_pair B r o ht h)
  obtain ⟨g,b⟩ := stationary_branch B r o ht h
  exact ⟨B,.step s ht hl B hc g b hq p,analytic_center B r o ht h,min q u,lt_min hq hu,
    fun V j i d => p V j (small_mono i (min_le_left _ _)) (small_mono d (min_le_left _ _)),
    fun V j i d => e V j (small_mono i (min_le_left _ _)) (small_mono d (min_le_left _ _)),
    fun V U i d => f V U (small_mono i (min_le_right _ _)) (small_mono d (min_le_right _ _))⟩

/-- Every finite Wilson orbit has a realization by unique analytic
minimizing germs on the tree, with covariance for all real pairs on
a ball. The radius at this point can depend on the history. -/
theorem analytic_history {D : Schur.Cov M} (ht : 0 < τ) (o : Schur.Orbit τ M β D) :
    ∃ F : Field M → ℝ, Solved τ M β D F := by
  induction o with
  | start N hb => exact ⟨_,.start N hb⟩
  | advance _ hl ih =>
    obtain ⟨_,s⟩ := ih
    obtain ⟨_,r,_⟩ := next_solution s ht hl
    exact ⟨_,r⟩

theorem pure {q : ℝ} (B : Branch l M β τ A) (p : Paired B q) (h : 0 < q)
    (g : Frames M) (hg : Small q (rotate g 1)) :
    B.center (rotate g 1) = rotate (expand l M g) 1 := by
  rw [p 1 g (small_one h) hg,center_one]

end
end YMCS.Torus.Vacuum.Slice
