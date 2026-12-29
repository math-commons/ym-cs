import PairAngles

open Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.WilsonFree
open Vacuum.Angular Vacuum.Germ
open YMCS.LocalTaylor YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.MeanSeries
open YMCS.Evaluation YMCS.SpatialCost YMCS.RowSubstitution YMCS.Ward.Path
noncomputable section
variable {N : Shape} {J : Type} {r K ρ σ : ℝ}

variable (q : Recipe ρ σ) {p : J → Point N 1} {hr : 0 ≤ r}
    {B Y Z : Input N J}

def chooseSide {D : Type} (x y : Axis → D) (i : Six) := if i.1 then y i.2 else x i.2

def combine (q : Recipe ρ σ) (B Y : Input N J) : Input N J :=
  fun e i => AbsoluteComposition.subst (q.coeff i) (chooseSide (B e) (Y e))

lemma fits_side {u : ℝ} (h : Fits p hr B u) (k : Fits p hr Y u) (e : Site N × Axis)
    (j : Six) :
    cost (w p hr {locate e.1}) (chooseSide (B e) (Y e) j) ≤ u := by
  rw [chooseSide]
  split
  · exact k _ _
  · exact h _ _

lemma combine_fits (h : Fits p hr B 1) (k : Fits p hr Y 1) :
    Fits p hr (combine q B Y) (1/2) := by
  intro e i
  have t := (controls p hr {locate e.1} (fun _ => locate e.1) (q.coeff i)
    _ (by simp) (fits_side h k e)).2
  simp only [Metric.diam_singleton,mul_zero,Real.exp_zero,one_mul] at t
  exact t.trans (q.small i)

lemma combine_diff {ε : ℝ} (t : 0 ≤ ε) (h : Fits p hr B (1/2))
    (k : Fits p hr Y (1/2)) (z : Fits p hr Z 1) (d : Fits p hr (Y-Z) ε) :
    Fits p hr (combine q B Y - combine q B Z) ε := by
  intro e i
  have l (j : Six) : cost (w p hr {locate e.1})
      (chooseSide (B e) (Y e) j - chooseSide (B e) (Z e) j) ≤ ε := by
    simp only [chooseSide]
    split
    · exact d _ _
    · rw [sub_self,zeroCost]; exact t
  have a := variation p hr {locate e.1} (fun _ => locate e.1) (q.coeff i) _ _ (by simp)
    (by norm_num : (1/2:ℝ)<1) t (fits_side h k e) (fits_side (h.expand (by norm_num)) z e) l
  simp only [Metric.diam_singleton,mul_zero,Real.exp_zero,one_mul] at a
  exact a.trans ((mul_le_mul_of_nonneg_right (q.small i)
    (div_nonneg t (by norm_num))).trans_eq (by ring))

lemma zero_fits {u : ℝ} (h : 0 ≤ u) : Fits p hr (0 : Input N J) u := by
  intro e i
  simpa only [Pi.zero_apply,zeroCost] using h

lemma zero_reads (v : Value (J →₀ ℕ)) : Reads (0 : Input N J) v 0 := by
  exact ⟨cube_zero N,fun _ _ => by simp⟩

def moved (σ : ℝ) (b y : Vacuum.Space N) : Field N :=
  fun e => edge σ (y e) * edge σ (b e)

def result (ρ σ : ℝ) (b y : Vacuum.Space N) := parameter ρ (moved σ b y)

lemma side_motion (b y : Vacuum.Space N) (e : Site N × Axis) :
    motion (σ • chooseSide (b e) (y e)) = moved σ b y e := rfl

lemma in_unit {b y : Vacuum.Space N} (hb : Cube b) (hy : Cube y) (e : Site N × Axis)
    (i : Six) : |chooseSide (b e) (y e) i| ≤ 1 := by
  rw [chooseSide]
  split
  · exact hy _ _
  · exact hb _ _

include q in
lemma result_eq {b y : Vacuum.Space N} (hb : Cube b) (hy : Cube y) :
    chart ρ (result ρ σ b y) = moved σ b y := by
  funext e
  have a : (fun i => ρ * result ρ σ b y e i) = angle (moved σ b y e) := by
    funext i
    rw [result,parameter,mul_div_cancel₀ _ q.pos.ne']
  change put (fun i => ρ * result ρ σ b y e i) = _
  rw [a]
  rw [← side_motion]
  exact q.back _ (in_unit hb hy e)

theorem combine_reads (h : Fits p hr B 1) (k : Fits p hr Y 1)
    {v : Value (J →₀ ℕ)} {b y : Vacuum.Space N} (a : Reads B v b) (d : Reads Y v y) :
    Reads (combine q B Y) v (result ρ σ b y) := by
  have l (e : Site N × Axis) (i : Axis) :
      evaluate v (combine q B Y e i) = ↑(result ρ σ b y e i) := by
    let x := chooseSide (b e) (y e)
    have t : ∀ i, |x i| ≤ 1 := in_unit a.1 d.1 e
    have u (j : Six) : evaluate v (chooseSide (B e) (Y e) j) =
        (unitPoint x t).atM (Finsupp.single j 1) := by
      rw [unitPoint,Occurrence.point]
      simp only [x,chooseSide]
      split
      · exact d.2 _ _
      · exact a.2 _ _
    exact (AbsoluteComposition.eval p hr {locate e.1} (fun _ => locate e.1) (q.coeff i)
      _ (by simp) (fits_side h k e) v _ u).trans (q.value i x t)
  refine ⟨?_,l⟩
  intro e i
  have t := (contract v (combine q B Y e i)).trans ((boundNorm _ _).trans (combine_fits q h k e i))
  change ‖evaluate v _‖ ≤ _ at t
  rw [l,Complex.norm_real,Real.norm_eq_abs] at t
  exact t.trans (by norm_num)


end
end YMCS.Torus.WilsonFree
