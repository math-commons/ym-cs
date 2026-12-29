import ActionJet

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

variable {η D₀ : ℝ} (P : Background l M) (U : Joint l M)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ)
  (Y : Displacement l M)


variable (G : Dens (fine l M))

namespace Assembly
variable {c : ℝ} (L : Lift l M)

variable {θ : ℝ} (H : Form (bare l M τ (normalizedAction β A) 1 1))
  (old : Solved τ (fine l M) β C A)

variable {J : (AngleSlot (fine l M) → ℝ) → ℂ}
    (s : 0 < ρ) (e : ρ ≤ 1)

/-- The wide field stores only the nonlinear part of its link lift. -/
def wide (P : Background l M) (L : Lift l M) : Background l M :=
  { P with angled := L + P.angled }

def Physical (b η : ℝ) (J : (AngleSlot (fine l M) → ℝ) → ℂ) :=
  ∃ v : Variables l M → (AngleSlot (fine l M) → ℝ),
    Tendsto v (𝓝 0) (𝓝 0) ∧
    ∀ᶠ z in 𝓝 (0:Variables l M), readsAngles (wide P L) z.1 z.2 (v z) ∧
      (∃ g, lift (atField b (v z)) = rotate g (rawPoint (highField B η b z.1 z.2))) ∧
      lowAt P z.1 z.2 = (l.val:ℝ) • J (v z) + (penalty B b η z.1 z.2 : ℂ)

lemma argument_quarter (hu : Box u) (hx : Box x) :
    Box ((1/4:ℝ) • argument u x) :=
  Degrees.inside _ (box_arg u x hu hx) (by norm_num)

include s e in
theorem shrink_angles (hu : Box u) (hx : Box x)
    (a : ∀ i, degreePart 1 (L i) = L i) (n : ∀ i, Starts 2 (P.angled i))
    {v : AngleSlot (fine l M) → ℝ}
    (f : readsAngles (wide P L) (ρ • u) (ρ • x) v) :
    readsAngles (adjusted P L ρ) u x (ρ⁻¹ • v) := by
  let y := (1/4:ℝ) • argument u x
  have t : Box y := argument_quarter u x hu hx
  have b : |ρ| ≤ 1 := by rwa [abs_of_pos s]
  intro i
  have k := f i
  change evaluateReal (L i + P.angled i) _ = _ at k
  rw [argument_scale,smul_comm (1/4:ℝ) ρ,
    sum_read (Degrees.inside y t b),homogeneous_ray y t (a i) b,pow_one] at k
  change evaluateReal (L i + ρ⁻¹ • dilate ρ (fromDegree 2 (P.angled i))) y = _
  rw [sum_read t,starts_iff.mp (n i),radial_real s e _ _ t,Pi.smul_apply,
    smul_eq_mul,Complex.ofReal_mul,← k,mul_add,Complex.real_smul,
    Complex.ofReal_inv,inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr s.ne')]

end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
