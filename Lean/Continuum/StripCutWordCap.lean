import StripCutWordTile
import StripCutBlock
/-! Each masked transfer factor has operator norm at most the leading eigenvalue. Both orientations of a word of arbitrary length obey the product bound. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open ObservationGrid (cell roundSize raster round_side Candidate Profile)
open Vacuum.Forest (count)
open scoped Classical
variable {H : Panel} {c δ : ℝ} {m : ℕ}

open Matrix
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {I : Type} [Fintype I] [DecidableEq I] {P : Mat H.J}
variable {d : ℕ}

def Cap (P : Mat I) (c : ℝ) :=
  ∀ (U : Mat I) (j : I), (((P*U)ᴴ * (P*U)) j j).re ≤ ((Uᴴ * U) j j).re * c^2

lemma cap_single (p : P.PosSemidef) (q : (H.T-P).PosSemidef) :
    Cap P (raw H 0) := by
  intro U j
  rw [conjTranspose_mul,p.1.eq,← Matrix.mul_assoc,Matrix.mul_assoc Uᴴ,← sq]
  exact cap_power (YMCS.StripPrice.Cut.frame p) (cap_eigen p q) U j 2

omit [DecidableEq I] in
lemma Cap.mul {P Q : Mat I} {a b : ℝ} (h : Cap P a) (v : Cap Q b) :
    Cap (P*Q) (a*b) := by
  intro U j
  rw [Matrix.mul_assoc]
  refine (h (Q*U) j).trans ?_
  refine (mul_le_mul_of_nonneg_right (v U j) (sq_nonneg a)).trans_eq ?_
  ring

theorem cap_chain {X : Type} {P : X → Mat H.J}
    (h : ∀ x, (P x).PosSemidef ∧ (H.T-P x).PosSemidef) (u : Fin (d+1) → X) :
    Cap (chain P d u) (raw H 0 ^ (d+1)) ∧ Cap (chain P d u)ᴴ (raw H 0 ^ (d+1)) := by
  have k (x : X) := cap_single (h x).1 (h x).2
  induction d with
  | zero =>
    rw [chain,pow_one,(h _).1.1.eq]
    exact ⟨k _,k _⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (fun i => u i.succ)
    rw [chain,conjTranspose_mul,(h _).1.1.eq,pow_succ _ (n+1)]
    exact ⟨a.mul (k _),by rw [mul_comm (_ ^ _)]; exact (k _).mul b⟩

lemma Cap.column (h : Cap P C) (j : H.J) :
    ∑ i, ‖rotate H P i j‖^2 ≤ C^2 := by
  have v := h (basis H).U j
  have w : (rotate H P)ᴴ * rotate H P = (P*(basis H).U)ᴴ * (P*(basis H).U) := by
    unfold rotate
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc (basis H).U (basis H).Uᴴ,(basis H).right,Matrix.one_mul]
  rw [← w,YMCS.StripPrice.Cut.col_sq,Complex.ofReal_re,(basis H).left,
    Matrix.one_apply_eq,Complex.one_re,one_mul] at v
  exact v

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
