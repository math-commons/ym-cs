import ActualForms
import PhysicalRotation

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

variable {β τ : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ}
variable (B : Branch l M β τ A)

def Matched (m K r : ℝ) : Prop :=
  Paired B r ∧ Matches B.output r ∧
  (∀ V, Small r V → OnTree l M (B.center V) ∧ Controlled B m K V) ∧
  ∀ V g, Small r V → Small r (rotate g V) →
    Previous (normalizedAction β A) (B.center V) g

/-- Use the incoming germ, including its real pair property, rather
than a new action picked by the second derivative alone. -/
theorem match_forms {m K : ℝ} (s : Solved τ (fine l M) β C A) (ht : 0 < τ)
    (c : ∀ᶠ V in 𝓝 1, Controlled B m K V) :
    ∃ r : ℝ, 0 < r ∧ Matched B m K r := by
  obtain ⟨o,h,a,k⟩ := data s
  obtain ⟨q,hq,e,p⟩ := paired_near B k h o ht a
  obtain ⟨z,hz,old⟩ := k
  obtain ⟨u,hu,v⟩ := obtain_ball (((center_tree B).and c).and
    ((center_tends B).eventually (near_small hz)))
  let r := min q u
  have w {V : Field M} (x : Small r V) := small_mono x (min_le_left q u)
  have j {V : Field M} (x : Small r V) := v V (small_mono x (min_le_right q u))
  refine ⟨r,lt_min hq hu,fun V g x y => p V g (w x) (w y),
    fun V g x y => e V g (w x) (w y),fun _ x => (j x).1,?_⟩
  intro V g x y
  apply previous_near B hz old (j x).2
  rw [← p V g (w x) (w y)]
  exact (j y).2

/-- Spectral constants are chosen before the Wilson history. The
comparison radius is chosen after the actual minimizing map. -/
theorem physical_step (l : ℕ+) (hl : 2 ≤ l.val) {τ : ℝ} (ht : 0 < τ) :
    ∃ m K : ℝ, 0 < m ∧ 0 < K ∧
    ∀ {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ},
      Solved τ (fine l M) β C A →
      ∃ B : Branch l M β τ A, Solved τ M (β/l.val) (Schur.step l M τ C) B.output ∧
        ContDiffAt ℝ ω (physical B) 0 ∧ ∃ r, 0 < r ∧ Matched B m K r := by
  obtain ⟨m,K,h,k,f⟩ := controlled_near l ht
  refine ⟨m,K,h,k,?_⟩
  intro M β C A s
  obtain ⟨B,u,_⟩ := next_solution s ht hl
  obtain ⟨o,r,a,_⟩ := data s
  exact ⟨B,u,regular_physical B r o ht a,match_forms B s ht (f s B)⟩

variable {m K r : ℝ} (d : Matched B m K r)
  {V : Field M} {g : Frames M} (a : Small r V) (b : Small r (rotate g V))

include d a b

/-- No assumptions on rotations or Hessians at the paired centers.
Both quadratic forms come from the actual selected compact centers. -/
theorem two_forms :
    ∃ (W : Form (bare l M τ (normalizedAction β A) V (B.center V)))
      (W' : Form (bare l M τ (normalizedAction β A) (rotate g V)
        (rotate (expand l M g) (B.center V)))),
      Controls m K W ∧ Controls m K W' ∧
      B.center (rotate g V) = rotate (expand l M g) (B.center V) ∧
      ∀ t X, displace l M (B.center (rotate g V))
          (offset W' t (fun i => high l M g i (X i))).ofLp =
        rotate (expand l M g) (displace l M (B.center V) (offset W t X).ofLp) := by
  have p := d.1 V g a b
  obtain ⟨W,u⟩ := (d.2.2.1 V a).2
  have z := (d.2.2.1 _ b).2
  unfold Controlled at z
  rw [p] at z
  obtain ⟨W',k⟩ := z
  refine ⟨W,W',u,k,p,?_⟩
  intro t X
  rw [p]
  exact displaced_pair W W' (d.2.2.2 V g a b) t X

end
end YMCS.Torus.Vacuum.Slice
