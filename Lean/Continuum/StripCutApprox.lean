import StripCutChoice
/-! A common panel approximation for the exact signed expectation at each pair of separations. The error is uniform over the entire indicated height range. -/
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

variable {T : Tower α w g k R x y} {U : Tests α R x y} {P : ℕ → MatrixEntries}
    {Q : MatrixEntries} {M₁ M₂ : ℕ → ℕ}

def Represents (T : Tower α w g k R x y) (U : Tests α R x y) (P : ℕ → MatrixEntries) :=
  ∀ i m n : ℕ, circumference α R i m n ≤ i →
    dist (observe g k U i m n)
      (normalized (T.list i) (P i) (circumference α R i m n)
        (duration α R i m) (duration α R i n) : ℂ) ≤ 1/((i:ℝ)+1)

lemma height_enough (p : ∀ i, 0 < α i) (r : 0 < R) {i : ℕ}
    (e : circumference α R i m n ≤ i) :
    height2 (m+1) (n+1) ≤ ticksAt α R i i := by
  have a : α i * (height2 (m+1) (n+1):ℝ) ≤ (i:ℝ)*R := by
    unfold circumference at e
    rwa [div_mul_eq_mul_div,div_le_iff₀ r] at e
  have b : ((height2 (m+1) (n+1)):ℝ) ≤ ((i:ℝ)*R)/(α i) := by
    rw [le_div_iff₀ (p i),mul_comm]
    exact a
  exact (Nat.le_floor b).trans (Nat.le_succ _)

theorem Physical.represent (s : Physical T) (p : ∀ i, 0 < α i) (q : 0 < g)
    (r : 0 < R) (U : Tests α R x y) :
    ∃ P : ℕ → MatrixEntries, (∀ i, Bounded (P i) 1) ∧ Represents T U P := by
  have b (i : ℕ) : 0 ≤ beta g (α i) := (div_pos (by norm_num) (mul_pos (p i) q)).le
  choose P h f using fun i => Inserts.matrix (b i) (T.read i) (s.test i) (U i)
  refine ⟨P,h,?_⟩
  intro i m n e
  rw [Tower.list,circumference,duration,duration,f i _ _ (div_pos (p i) r)]
  exact (compare_pair (b i) (s.test i) (U i) m n).trans (s.small i _ (height_enough p r e)).le

lemma circle_limit (e : Tendsto α atTop (𝓝[>] 0)) (k : StrictMono φ)
    (l : Tendsto (fun i => duration α R (φ i) (M₁ i)) atTop (𝓝 a))
    (u : Tendsto (fun i => duration α R (φ i) (M₂ i)) atTop (𝓝 b)) :
    Tendsto (fun i => circumference α R (φ i) (M₁ i) (M₂ i)) atTop (𝓝 (a+b)) := by
  have z := (((tendsto_nhdsWithin_iff.mp e).1.comp k.tendsto_atTop).div_const R).mul_const 2
  rw [zero_div,zero_mul] at z
  have v := (l.add u).add z
  rw [add_zero] at v
  exact v.congr' (.of_forall fun i => by
    simp only [duration,circumference,height2,Function.comp_apply,Nat.cast_add,Nat.cast_ofNat]
    ring)

lemma Represents.error (b : Represents T U P) (q : StrictMono φ)
    (l : Tendsto (fun i => circumference α R (φ i) (M₁ i) (M₂ i)) atTop (𝓝 t)) :
    Tendsto (fun i => dist (observe g k U (φ i) (M₁ i) (M₂ i))
      (normalized (T.list (φ i)) (P (φ i)) (circumference α R (φ i) (M₁ i) (M₂ i))
        (duration α R (φ i) (M₁ i)) (duration α R (φ i) (M₂ i)) : ℂ)) atTop (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp q.tendsto_atTop)
  filter_upwards [l.eventually (gt_mem_nhds (lt_add_one t)),
    (tendsto_natCast_atTop_atTop.comp q.tendsto_atTop).eventually (eventually_ge_atTop (t+1))]
      with i x y
  exact b _ _ _ (x.le.trans y)

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
