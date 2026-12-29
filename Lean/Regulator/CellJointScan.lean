import CellNoiseRisk
import CellExcursion
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {k : ℤ} {m : ℕ} {τ s r t α A D : ℝ}

/-- Read every face and each intermediate mismatch. At the last grid
there is no remaining transition. At a transition the noise test
depends on both fields and so stays inside the conditional integral. -/
def jointScan (l : ℕ+) (ht : 0 < τ) (k : ℤ) (A α D δ : ℝ) :
    (n : ℕ) → (M : Shape) → (B : ℝ) → 0 ≤ B → Test M → ℝ × ℝ
  | 0,M,B,_,f => chancesOf (Laws.start M B k) (alert (allowance A α δ B) f)
  | n+1,M,B,h,f =>
    jointScan l ht k A α D δ n (fine l M) (l.val*B) (by positivity)
      (rejectOr (guardNoise l M (noiseAllowance τ D δ B))
        (show 0 ≤ B/τ by positivity) (alert (allowance A α δ B) f))

lemma joint_carry {x y z : ℝ × ℝ} (a : 2*t ≤ s) (b : r ≤ s)
    (e : x ≤ both r + y) (f : y ≤ both s + z) :
    both (4*t) + x ≤ both (4*s) + z := by
  refine (add_le_add le_rfl (e.trans (add_le_add le_rfl f))).trans ?_
  constructor <;> simp only [both,Prod.fst_add,Prod.snd_add] <;> linarith only [a,b]

lemma joint_start (x : ℝ × ℝ) (a : 0 ≤ s) :
    both s + x ≤ both (4*s) + x := by
  constructor <;> simp only [both,Prod.fst_add,Prod.snd_add] <;> linarith only [a]

variable {ht : 0 < τ}

theorem FaceEstimate.joint (t : FaceEstimate l ht k m α A) (hl : 2 ≤ l.val)
    (u : 0 < α) (w : 0 ≤ A) (hd : 0 < D)
    (g : ∀ s : ℝ, 1 ≤ s → normal (s/2)/normal s ≤ D) :
    ∃ b : ℝ, 1 ≤ b ∧ ∀ B : ℝ, b ≤ B → ∀ p : 0 ≤ B, ∀ δ : ℝ, 0 ≤ δ →
      ∀ n : ℕ, ∀ M : Shape, Tall m M → ∀ f : Test M,
        jointScan l ht k A α D δ n M B p f ≤
          both (4*risk M δ B) + chancesOf (canonical l ht k n M B p) f := by
  obtain ⟨b,h,t⟩ := t
  refine ⟨max b τ,h.trans (le_max_left _ _),?_⟩
  intro B v p δ d n
  induction n generalizing B with
  | zero =>
    intro M a f
    obtain ⟨q,z,e⟩ := t B (max_le_iff.mp v).1 p 0 M a
    have r : 0 ≤ risk M δ B := by unfold risk; have := count_pos M; positivity
    rw [jointScan]
    exact (one_risk q z (h.trans (max_le_iff.mp v).1) u d w f e).trans (joint_start _ r)
  | succ n ih =>
    intro M a f
    have r : max b τ ≤ l.val*B :=
      v.trans (le_mul_of_one_le_left p (by exact_mod_cast l.pos))
    have j : Tall m (fine l M) := fun i => (a i).trans (Nat.le_mul_of_pos_left _ l.pos)
    obtain ⟨x,y⟩ := max_le_iff.mp v
    obtain ⟨q,z,e⟩ := t B x p (n+1) M a
    obtain ⟨q',z',_⟩ := t _ (max_le_iff.mp r).1 (by positivity) n _ j
    rw [jointScan]
    refine (ih _ r _ _ j _).trans ?_
    exact joint_carry (risk_step (ht.trans_le y) hl M δ) (noise_risk ht y hd g M δ)
      (noise_chances q' z' (show 0 ≤ B/τ by positivity) _ _)
      (one_risk q z (h.trans x) u d w f e)
end
end YMCS.Torus.Vacuum.Forest
