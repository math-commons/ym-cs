import StripCutWordTower
/-! Encode all word insertions in one basis. Track the free-arc limits and the two moving widths separately. -/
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

variable {g β : ℝ} {k : ℤ} {A B : ℕ} {α w : ℕ → ℝ} {G : Period → ℝ}

open Matrix MeasureTheory
open scoped ComplexOrder ComplexConjugate MatrixOrder
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
variable {N : Shape} {I J : Type} [Fintype I] [Fintype J]

variable {T : Tower α w g k R x y} {d : ℕ → ℕ}
    {P : ℕ → ℕ → MatrixEntries} {Q : ℕ → MatrixEntries} {M₁ M₂ : ℕ → ℕ}

variable {U : ℕ → Probes α R x y d}

lemma move_sum (H : Panel) (d : ℕ) (D : Finset ℕ) (z : ℕ → ℂ) (P : ℕ → WilsonSlice.Mat H.J) :
    move H d (mix D z P) = mix D z (fun i => move H d (P i)) := by
  funext ij
  simp only [move,block,rotate,mix,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  split_ifs <;> simp [Matrix.mul_sum,Matrix.sum_mul,Matrix.sum_apply,Finset.sum_div,mul_div_assoc]

theorem Admits.encode (s : Admits T) (p : ∀ i, 0 < α i) (q : 0 < g)
    (r : 0 < R) (U : ℕ → Probes α R x y d) :
    ∃ P : ℕ → ℕ → MatrixEntries, (∀ l i, TwoSided (P l i) 1) ∧
    ∀ i m n D z, form D z (provisional T U i m n) =
      (normalized (T.list i) (mix D (orient k ∘ z) (fun l => P l i))
        (period α R d i m n) (duration α R i m) (duration α R i n) : ℂ) := by
  have b (i : ℕ) : 0 ≤ beta g (α i) := (div_pos (by norm_num) (mul_pos (p i) q)).le
  choose P h f using fun i => (s.test i).entries (T.read i) (fun l => U l i)
  refine ⟨fun l i => move (T.panel i) (d i) (P i l),fun l i => h i l,?_⟩
  intro i m n D z
  unfold provisional
  rw [f i,grid_form,Tower.list,period,duration,duration,← move_sum,
    Reads.word (b i) (T.read i) (div_pos (p i) r)]

lemma Admits.error (s : Admits T) (p : ∀ i, 0 < α i) (q : 0 < g)
    (r : 0 < R) (U : ℕ → Probes α R x y d) (a : StrictMono φ)
    (l : Tendsto (fun i => period α R d (φ i) (M₁ i) (M₂ i)) atTop (𝓝 t))
    (j h : ℕ) :
    Tendsto (fun i => dist (provisional T U (φ i) (M₁ i) (M₂ i) j h)
      (measurements g k U (φ i) (M₁ i) (M₂ i) j h)) atTop (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp a.tendsto_atTop)
  filter_upwards [l.eventually (gt_mem_nhds (lt_add_one t)),
    (tendsto_natCast_atTop_atTop.comp a.tendsto_atTop).eventually (eventually_ge_atTop (t+1))]
      with i x y
  have b : 0 ≤ beta g (α (φ i)) := (div_pos (by norm_num) (mul_pos (p _) q)).le
  rw [dist_comm]
  exact (word_error b k _ (U j _) (U h _) _ _).trans
    (s.small _ _ (height_ok p r (x.le.trans y))).le


lemma period_limit (s : StrictMono φ)
    (w : Tendsto (fun i => duration α R i (d i)) atTop (𝓝 h))
    (l : Tendsto (fun i => duration α R (φ i) (M₁ i)) atTop (𝓝 (t-2*h-b)))
    (r : Tendsto (fun i => duration α R (φ i) (M₂ i)) atTop (𝓝 b)) :
    Tendsto (fun i => period α R d (φ i) (M₁ i) (M₂ i)) atTop (𝓝 t) := by
  have a := (l.add r).add ((w.comp s.tendsto_atTop).const_mul 2)
  rw [sub_add_cancel,sub_add_cancel] at a
  refine a.congr' (.of_forall fun i => ?_)
  simp only [duration,period,size,Function.comp_apply,Nat.cast_add,Nat.cast_ofNat,Nat.cast_mul]
  ring

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
