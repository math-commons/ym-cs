import SlotCount
/-!
# A simultaneous scalar test on every thermal shape
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
variable {l : ℕ+} {M : Shape} {τ β r q a u s p α K t δ w : ℝ}
  {W : Comparison.Window l M} {A : Field (fine l M) → ℝ}
  {V : Field M} {U : Field (fine l M)}
  {Z : Form (Slice.bare l M τ A V U)}
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {h b ε η : ℝ} {n d : ℕ}
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {P : Plan l 1} {m : ℕ} {k : ℤ} {I : Laws M}
variable {X : ℕ → Record} {C : Schur.Cov M} {A₀ : Field M → ℝ} {G : Dens M}
variable {D θ σ : ℝ} {K₀ j : ℕ} {g : Grid D θ K₀ l.val} {R : Shape3}
variable {i : ℕ} {x y : Record}
variable {b₀ : ℕ} {z v : ℝ}

namespace Probe
variable {S K B : ℝ}

namespace Replica
open scoped ComplexConjugate
variable {V₁ V₂ : Field M} {N : ℕ} {g₁ g₂ : SU}

namespace LinearDegree
open SiteCut.Paired
variable {w x₁ y₁ : ℝ} {m : ℕ}

namespace Compressed
variable {b₁ : Fin N → Fin 5}

variable {L : Shape} {T : Field L → Field M}
open Signal

open HaarCost
structure Frame (g : Grid D θ K₀ l.val) (R : Shape3) (σ : ℝ) : Prop where
  priced : ReadyFor g R σ
  small : Small (site g.scheme R 0) (LinearDegree.order (betaAt g.scheme 0) (speed g σ)) (speed g σ)

theorem uniform (l : ℕ+) (hd : 0 < D) (ht : 0 < θ) (hσ : 0 < σ) :
    ∀ᶠ k : ℕ in atTop, ∀ (g : Grid D θ k l.val) (R : Shape3), faces R ≤ 648 →
      Frame g R σ := by
  filter_upwards [LinearDegree.uniform l hd ht hσ,
    (growth hd ht).eventually (eventually_ge_atTop 2),
    Replica.allowance hd ht hσ (216*16) 1] with k q b t
  intro g R sz
  have v := q g R sz
  have p : 2 ≤ betaAt g.scheme 0 := by rwa [HaarCost.terminal_eq g]
  refine ⟨v,count p hσ.le v.grid.smallN ?_⟩
  rw [speed,HaarCost.terminal_eq g]
  have a : Forest.count (site g.scheme R 0) ≤ 216*(g.scheme.H:ℝ)^3 := by
    simpa using site_volume g.scheme R 0 sz
  have c : 0 ≤ linkCost 1 σ (HaarCost.terminal D θ k) := by
    unfold linkCost
    linarith only [hσ,Real.log_nonneg (by linarith only [b] : 1 ≤ HaarCost.terminal D θ k)]
  unfold Probe.Links
  rw [costLog] at t
  rw [Forest.count_link]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 3)) c).trans ?_
  change 3*(216*(Level.height D θ k:ℝ)^3)*_ ≤ _
  linarith only [t]

def Single (N : ℕ) (S : ℝ) (I : Laws M) :=
  ∀ p : Index M N, ‖value id I p‖ ≤ exp (S/16)*‖I.trace‖

theorem of_single (h : Small M N S) (s : 0 ≤ S) (p : Single N S I) :
    TestAt N S I := by
  rw [TestAt,pairing_eq,Complex.ofReal_re,← as_energy,costs measurable_id]
  refine (sum_le_sum (fun u _ => pow_le_pow_left₀ (norm_nonneg _) (p u) 2)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,mul_pow,← mul_assoc,← exp_nat_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_right h.wordCount (exp_pos _).le).trans ?_
  rw [← exp_add,Real.exp_le_exp]
  push_cast
  linarith

#print axioms uniform
#print axioms of_single

end Compressed

end LinearDegree

end Replica

end Probe
end YMCS.Level.PureGuard

