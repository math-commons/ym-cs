import RawShiftPrice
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

variable (p : 0 < σ) (u₀ : 64*σ ≤ 1)

namespace Moving
variable (i j k : Slot l M)

variable {m Λ D₁ q J₀ : ℝ}


namespace Frame
open YMCS.Torus.WilsonFree (Six chooseSide)

open Conversion
variable (A₀ : Chart) (X Z : Motion l M) {s₀ d ε : ℝ} (hs : 0 ≤ s₀)
  (f : Rows (markAt l M) (mix l M) hs d X)
  (g : Rows (markAt l M) (mix l M) hs ε Z)
  (sm : d ≤ A₀.radius/2) (ti : ε ≤ A₀.radius/2) (po : 0 ≤ ε)
  (a : Free l M)

variable (v : Value (Letter l M →₀ ℕ)) (b₀ y : Space2 l M)
  (ex : ∀ j, evaluate v (X j) = (b₀ j.1 j.2:ℂ))
  (ez : ∀ j, evaluate v (Z j) = (y j.1 j.2:ℂ))

def raw (b₀ y : Space2 l M) : Space2 l M :=
  WithLp.toLp 2 fun a => WithLp.toLp 2
    (RawFrame.actual (fun j => b₀ a j) (fun j => y a j))

include f g sm ti ex ez in
lemma read (i : Slot l M) :
    evaluate v (subst (A₀.row i.2) (inputs A₀ X Z i.1)) = (raw b₀ y i.1 i.2:ℂ) ∧
    curve (fun j => raw b₀ y i.1 j) 1 =
      Angular.put (fun j => y i.1 j) * curve (fun j => b₀ i.1 j) 1 := by
  let t := chooseSide (fun j => b₀ i.1 j) (fun j => y i.1 j)
  let u := A₀.radius⁻¹ • t
  have p : A₀.radius • u = t := smul_inv_smul₀ A₀.pos.ne' _
  have h (j : Six) : evaluate v (inputs A₀ X Z i.1 j) = (u j:ℂ) := by
    simp only [inputs,Pi.smul_apply,map_smul,u,t,Complex.real_smul,smul_eq_mul,
      Complex.ofReal_mul,chooseSide]
    split
    · rw [ez]
    rw [ex]
  have k (j) := (small A₀ X Z hs f g sm ti i.1 j).trans (by norm_num : (1:ℝ)/2 ≤ 1)
  have b : Box u := by
    intro j
    have a := (contract v _).trans ((boundNorm _ _).trans (k j))
    change ‖evaluate v (inputs A₀ X Z i.1 j)‖ ≤ 1 at a
    rwa [h,Complex.norm_real,Real.norm_eq_abs] at a
  have z := A₀.recover u b
  rw [p] at z
  refine ⟨?_,z⟩
  rw [AbsoluteComposition.eval (mix l M) hs {locate i.1.val.1} (fun _ => locate i.1.val.1)
    _ _ (by simp) k v (unitPoint u b) (fun j => by rw [unitPoint,Occurrence.point]; exact h j),
    A₀.value _ u b,p]
  rfl

include f g sm ti ex ez in
theorem read_step :
    evaluate v (step A₀ X Z i) = ((raw b₀ y i.1 i.2 - b₀ i.1 i.2:ℝ):ℂ) := by
  have a := (read A₀ X 0 hs f (ε := 0) (fun _ => by simp [zeroCost]) sm
    (half_pos A₀.pos).le v b₀ 0 ex (fun j => by simp) i).1
  have t : raw b₀ 0 i.1 i.2 = b₀ i.1 i.2 := by
    change RawFrame.actual _ 0 _ = _
    rw [RawFrame.still]
  rw [step,map_sub,(read A₀ X Z hs f g sm ti v b₀ y ex ez i).1,a,t,Complex.ofReal_sub]

end Frame
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
