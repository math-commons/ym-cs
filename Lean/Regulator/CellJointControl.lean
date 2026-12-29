import CellSurvivors
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {k : ℤ} {m : ℕ} {τ α A D : ℝ} {ht : 0 < τ}

lemma loss_le {x y r s t : ℝ × ℝ} (a : x + s = both 1)
    (b : y + t = both 1) (v : x ≤ r + y) : t - s ≤ r := by
  have e : x + s = y + t := a.trans b.symm
  have w := add_le_add v (le_refl s)
  rw [e,add_comm r y,add_assoc] at w
  exact sub_le_iff_le_add.mpr (le_of_add_le_add_left w)

/-- The survival test is unnormalized. Subtraction from the original
expectation measures the loss caused by dropping whole paths. -/
def JointControl (l : ℕ+) (ht : 0 < τ) (k : ℤ) (m : ℕ) (α A D : ℝ) :=
  ∃ b : ℝ, 1 ≤ b ∧ ∀ B : ℝ, b ≤ B → ∀ p : 0 ≤ B, ∀ δ : ℝ, 0 ≤ δ →
    ∀ n : ℕ, ∀ M : Shape, Tall m M →
      let price := both (12*count M*exp (-δ)/B^4)
      jointScan l ht k A α D δ n M B p (noneLeft M) ≤ price ∧
      ∀ f : Test M,
        let loss := chancesOf (canonical l ht k n M B p) f - survivors l ht k A α D δ n M B p f
        0 ≤ loss ∧ loss ≤ price

theorem FaceEstimate.control (t : FaceEstimate l ht k m α A) (hl : 2 ≤ l.val)
    (u : 0 < α) (w : 0 ≤ A) (hd : 0 < D)
    (g : ∀ s : ℝ, 1 ≤ s → normal (s/2)/normal s ≤ D) :
    JointControl l ht k m α A D := by
  obtain ⟨b,h,v⟩ := t.joint hl u w hd g
  refine ⟨b,h,?_⟩
  intro B q p δ d n M a price
  have j (f : Test M) : jointScan l ht k A α D δ n M B p f ≤
      price + chancesOf (canonical l ht k n M B p) f := by
    have c := v B q p δ d n M a f
    rwa [show 4*risk M δ B = 12*count M*exp (-δ)/B^4 by unfold risk; ring] at c
  have z (X : Laws M) : chancesOf X (noneLeft M) = 0 := by
    simp [chancesOf,Test.pure,Test.doubled,noneLeft]
  refine ⟨by simpa only [z,add_zero] using j (noneLeft M),?_⟩
  intro f
  have e (U : Field M) : (oppositeTest f).w U + f.w U = 1 := sub_add_cancel _ _
  exact ⟨sub_nonneg.mpr (survivors_le l ht k A α D δ n p f),
    loss_le (joint_partition l ht k A α D δ n p _ _ e)
      (chances_sum (canonical_pair l ht k n M B p).2 e) (j _)⟩
end
end YMCS.Torus.Vacuum.Forest
