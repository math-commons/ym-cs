import WhitenedAlphabet

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution WilsonFree

variable {F : Space2 l M → ℝ} (W : Form F)
open Angular
open scoped Matrix.Norms.L2Operator

variable {N : Shape} {J : Type} {r η σ : ℝ}

structure ChartSize (σ η : ℝ) : Prop where
  hp : 0 < σ
  e : 0 < η
  read : ∀ u : SU, dist u 1 < η → put (angle u) = u ∧ ∀ i, |angle u i| < σ/2

lemma chart_size (hp : 0 < σ) : ∃ η, ChartSize σ η := by
  obtain ⟨η,h,b⟩ := uniform_ball (half_pos hp)
  exact ⟨η,hp,h,b⟩

def constantInput (J : Type) (σ : ℝ) (U : Field N) : Input N J :=
  fun e i => atom 0 (↑(parameter σ U e i))

variable {U : Field N} (v : ChartSize σ η) (h : Small η U)

include v h

lemma scale_ok (e : Site N × Axis) (i : Axis) : |parameter σ U e i| ≤ 1/2 := by
  have t := (v.read _ ((deq _ _).symm ▸ h e)).2 i
  rw [parameter,abs_div,abs_of_pos v.hp,div_le_iff₀ v.hp]
  linarith

lemma fixed_fits (p : J → Point N 1) (hr : 0 ≤ r) :
    Fits p hr (constantInput J σ U) (1/2) := by
  intro e i
  rw [constantInput,atomCost]
  simpa [w] using scale_ok v h e i

lemma fixed_reads (x : Value (J →₀ ℕ)) : WilsonFree.Reads (constantInput J σ U) x (parameter σ U) :=
  ⟨fun e i => (scale_ok v h e i).trans (by norm_num),fun _ _ => eval_atom x _⟩

lemma fixed_eq (e : Site N × Axis) : edge σ (parameter σ U e) = U e := by
  have t : (fun i => σ * parameter σ U e i) = angle (U e) := by
    funext i
    rw [parameter,mul_div_cancel₀ _ v.hp.ne']
  change put (fun i => σ * parameter σ U e i) = _
  rw [t]
  exact (v.read _ ((deq _ _).symm ▸ h e)).1

lemma fixed_still : moved σ (parameter σ U) 0 = U := by
  funext e
  rw [moved,fixed_eq v h]
  have z : edge σ ((0:Space N) e) = 1 := by
    change put (fun i => σ * (0:Space N) e i) = 1
    simp; exact put_zero
  rw [z,one_mul]

omit v h in
lemma displaced_link (Y : Space2 l M) (σ : ℝ) {U : Field (fine l M)}
    (t : ∀ e, edge σ (parameter σ U e) = U e) :
    moved σ (parameter σ U) (fill Y) = displace l M U (σ • Y).ofLp := by
  funext e
  rw [moved,t,fill,displace]
  split
  · have z : edge σ 0 = 1 := by
      change put (fun i => σ * (0 : Axis → ℝ) i) = 1
      simp; exact put_zero
    rw [z,one_mul]
  · rfl

omit v h in
lemma moving_eq {U : Field (fine l M)} (v : ChartSize σ η) (h : Small η U)
    (z : ℝ) (u : Slot l M → ℝ) :
    moved σ (parameter σ U) (fill (offset W z (wave u))) =
      displace l M U (offset W (σ*z) (wave u)).ofLp := by
  rw [displaced_link _ σ (fixed_eq v h),offset,offset,smul_smul]


end
end YMCS.Torus.Vacuum.Slice
