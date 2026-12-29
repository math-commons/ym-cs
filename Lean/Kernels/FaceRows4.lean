import YM.Next.FREE_KERNELS.Current
import YM.Next.FREE_KERNELS.Traffic
import YM.Next.FREE_KERNELS.Primal

/- A local comparison with the November OpenAI YM snapshot.
   This file checks the FOUR-dimensional inputs only. The spatial projection
   and identification with the YMCS compact minimizer are separate. -/
set_option autoImplicit false
noncomputable section
namespace YM.Next.Free.YMCSComparison
open Lattice Laurent Bloch Exterior Matrix Precision RG Work.F08
open scoped BigOperators

/-- The seed of the unmodified recursion is the Wilson face form. -/
theorem wilson_seed (k : ℝ) (hk : 0 < k) (n : Side) :
    (pink k (Train.top 4)).acts n = 1 := by
  have h := (heart_saves k hk (le_refl 4) (fun _ : Unit => Train.top 4)).1.whole ()
  have he := Whole.eq_on h (Whole.coin (TypeFace 2)) (fun p hp =>
    Eq.trans ((heart_true k hk (le_refl 4) (Train.top 4)).1.echo _ hp)
      ((top_metric k hk 4 (base_subset_realCube zone_pos hp)).2.trans
        (read_unit _ p).symm)) n
  exact he.trans (acts_unit n)

/-- All histories with four smoothing averages at this step.
    The constants precede the dilation, history and periods.
    R acts on ordinary curls, with no metric on the source or target. -/
theorem physical_face_rows (K₀ : KernelChoices) :
    ∃ μ D : ℝ, 0 < μ ∧ 0 < D ∧
    ∀ (P : Flight 4 4) {c f : Side} (hc : f.val = c.val * P.L.val),
    let k := K₀.penalty
    let g := P.visitRatio hc
    let A := installed g (P.duo k).A0
    let H := (pink k P.wing).acts f
    let H' := (pink k P.land).acts c
    let R := installed g (Flight.psi k P)
    Inputs (P.visit K₀ hc) A H H' ∧
    d 1 f * A = R * d 1 c ∧
    ∀ x : Body 2 f, (∑ y : Body 2 c, crossW g μ x.1 y.1 * ‖R x y‖) ≤
      D / (P.L.val : ℝ)^2 := by
  let k := K₀.penalty
  have hk : 0 < k := K₀.penalty_pos
  obtain ⟨μ,C,hμ,hC,h⟩ := Flight.stockroom k hk (le_refl 4) (le_refl 4)
  let m : ℝ := Fintype.card (TypeFace 2)
  refine ⟨μ, Real.exp μ * (m*C) + 1, hμ, by unfold m; positivity, ?_⟩
  intro P c f hc
  let g := P.visitRatio hc
  let A := installed g (P.duo k).A0
  let T := installed g (P.duo k).T
  let H := (pink k P.wing).acts f
  let H' := (pink k P.land).acts c
  let U := (blue k P.wing).acts f
  have hinv : U * H = 1 := mul_eq_one_comm.mp (heart_inverse k hk (le_refl 4) P.wing f).1
  have ht := P.tangent K₀ (le_refl 4) hc
  have eq : T * H' * d 1 c = H * d 1 f * A := ht.2.2
  refine ⟨ht.1, ?_, ?_⟩
  · change d 1 f * A = installed g (Flight.psi k P) * d 1 c
    rw [P.psi_bridge k hk (le_refl 4) hc]
    change d 1 f * A = U * T * H' * d 1 c
    rw [Matrix.mul_assoc U T H', Matrix.mul_assoc U, eq,
        ← Matrix.mul_assoc U, ← Matrix.mul_assoc U, hinv, Matrix.one_mul]
  · intro x
    have hstrip : (Flight.psi k P).strip μ (C / (P.L.val : ℝ)^2) := h P [] (by decide)
    refine (cross_sprawl g (R := Flight.psi k P) hμ.le hstrip x).trans ?_
    rw [← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)

end YM.Next.Free.YMCSComparison
