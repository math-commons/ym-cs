import HighDeterminant

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open WilsonFree
variable {r K ρ η d m H q : ℝ}

variable {β τ : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ}
variable (B : Branch l M β τ A)


def Inside (m H η q : ℝ) := Matched B m H q ∧ ∀ V, Small q V → Small (η/2) (B.center V)

lemma narrow (a : Matched B m H q) (h : 0 < q) (p : 0 < η) :
    ∃ u, 0 < u ∧ Inside B m H η u := by
  obtain ⟨z,t,f⟩ := obtain_ball ((center_tends B).eventually (near_small (half_pos p)))
  have w {V : Field M} (b : Small (min q z) V) := small_mono b (min_le_left _ _)
  exact ⟨min q z,lt_min h t,⟨fun _ _ b c => a.1 _ _ (w b) (w c),
    fun _ _ b c => a.2.1 _ _ (w b) (w c),fun _ b => a.2.2.1 _ (w b),
    fun _ _ b c => a.2.2.2 _ _ (w b) (w c)⟩,fun V b => f V (small_mono b (min_le_right _ _))⟩

/-- Uniform chart and determinant radius. The input neighborhood q
for the classical center is still local to each history. -/
theorem stationary_wilson (l : ℕ+) (hl : 2 ≤ l.val) {τ : ℝ} (ht : 0 < τ) :
    ∃ r K ρ η d m H : ℝ, WindowBox r K ρ η d ∧ 0 < m ∧ 0 < H ∧
    ∀ {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ},
      Solved τ (fine l M) β C A →
      ∃ B : Branch l M β τ A, Solved τ M (β/l.val) (Schur.step l M τ C) B.output ∧
        ContDiffAt ℝ ω (physical B) 0 ∧ (∃ q, 0 < q ∧ Inside B m H η q) ∧
        ∀ k : ℤ, ∃ F, RootLaw (fine l M) k r K ρ F := by
  obtain ⟨r,K,ρ,η,d,w⟩ := window_box
  obtain ⟨m,H,p,e,s⟩ := physical_step l hl ht
  refine ⟨r,K,ρ,η,d,m,H,w,p,e,?_⟩
  intro M β C A a
  obtain ⟨B,b,i,q,h,f⟩ := s a
  exact ⟨B,b,i,narrow B f h w.window.pos,rooted w.window.disk _⟩

variable (w : WindowBox r K ρ η d) {k : ℤ} {F : Site (fine l M) → Family (fine l M)}
  (f : RootLaw (fine l M) k r K ρ F) (a : Inside B m H η q)
  {V : Field M} (b : Small q V)

include w a b f

theorem center_ratio :
    ∃ W : Form (bare l M τ (normalizedAction β A) V (B.center V)),
      Controls m H W ∧ ∀ t X (u : Box d (offset W t X)),
        determinant k (B.center V) ≠ 0 ∧
        determinant k (displace l M (B.center V) (offset W t X).ofLp) ≠ 0 ∧
        Complex.exp (∑ x, localDelta w F (a.2 V b) u x) =
          determinant k (displace l M (B.center V) (offset W t X).ofLp) /
            determinant k (B.center V) := by
  obtain ⟨W,h⟩ := (a.1.2.2.1 V b).2
  exact ⟨W,h,fun _ _ u => actual_variation w f (a.2 V b) u⟩

theorem matched_high {g : Frames M} (h : Small q (rotate g V)) {Y : Space2 l M} (u : Box d Y)
    (x : Site (fine l M)) :
    localDelta w F (a.2 _ h) (box_change u g) x = localDelta w F (a.2 _ b) u x := by
  have e := a.1.1 V g b h
  have j := a.2 _ h
  rw [e] at j
  have t {U U' : Field (fine l M)} (p : Small (η/2) U) (p' : Small (η/2) U') (s : U = U') :
      localDelta w F p (box_change u g) x = localDelta w F p' (box_change u g) x := by
    subst U'
    rfl
  exact (t _ j e).trans (actual_frame w f g _ j u x)


end
end YMCS.Torus.Vacuum.Slice
