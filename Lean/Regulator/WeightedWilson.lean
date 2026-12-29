import PatchReach

open Finset Filter
namespace YMCS.MeanSeries
open YMCS.AbsoluteSeries YMCS.Evaluation YMCS.Torus YMCS.Torus.Vacuum
open scoped Classical
noncomputable section
variable {J : Type*} [AddCommMonoid J] {M : Shape} {l : ℕ+}

open Cells Prediction LatticePaths Schur.Estimate AbsoluteComposition
variable {Γ Y : Type*} [PseudoMetricSpace Y]

open SpatialCost RowSubstitution

def faceAt (f : Placement Γ M) (ρ : ℝ) (x : Site M) (i j : Axis) (u : Γ → ℝ) : ℂ :=
  defect (Torus.face (linksOf (angles f ρ u)) x i j)

def lossAt (l : ℕ+) (M : Shape) (f : Placement Γ (fine l M)) (g : Placement Γ M)
    (ρ : ℝ) (e : Site M × Axis) (u : Γ → ℝ) : ℂ :=
  defect (lag l M (linksOf (angles f ρ u)) (linksOf (angles g ρ u)) e)

theorem face_local (a : Site M → Y) (hop : ∀ x i, dist (a x) (a (x + d M i)) ≤ 1)
    (b : Γ → Y) (f : Placement Γ M) (hf : ∀ e k, b (f e k) = a e.1)
    (ρ : ℝ) (x : Site M) (i j : Axis) :
    Local (plaquette f ρ x i j) b (a x) 1 (faceAt f ρ x i j) := by
  refine ⟨plaquette_read _ _ _ _ _,?_⟩
  intro u v e
  have same (y : Site M) (hy : dist (a x) (a y) ≤ 1) (k : Axis) :
      linksOf (angles f ρ u) (y,k) = linksOf (angles f ρ v) (y,k) := by
    apply agree
    intro m
    apply e
    rw [hf,dist_comm]
    exact hy
  unfold faceAt Torus.face
  rw [same x (by simp),same (step x i) (hop x i),same (step x j) (hop x j),same x (by simp)]

theorem loss_local (l : ℕ+) (M : Shape) (a : Site (fine l M) → Y)
    (hop : ∀ x i, dist (a x) (a (x + d _ i)) ≤ 1/l.val)
    (b : Γ → Y) (f : Placement Γ (fine l M)) (g : Placement Γ M)
    (hf : ∀ e k, b (f e k) = a e.1) (hg : ∀ e k, b (g e k) = a (start l e.1))
    {ρ : ℝ} (hr : 0 ≤ ρ) (hs : l.val * ρ ≤ 1/6656) :
    ∃ F : Site M × Axis → Series Γ, ∀ e,
      ‖F e‖ ≤ (1100 * l.val * ρ)^2 ∧ Local (F e) b (a (start l e.1)) 13 (lossAt l M f g ρ e) := by
  obtain ⟨D,hD,h⟩ := mismatch_terms l M f g hr hs
  refine ⟨D,fun e => ⟨hD e,fun u hu => h u hu e,?_⟩⟩
  intro u v hv
  have t := agree (u := u) (v := v) ρ g e (fun k => hv _ (by rw [hg]; simp))
  have p : Vacuum.predict l M (linksOf (angles f ρ u)) e =
      Vacuum.predict l M (linksOf (angles f ρ v)) e := by
    refine predict_local a hop e.1 ?_ e.2
    intro x i hx
    exact agree _ _ _ (fun k => hv _ (by rw [hf]; exact hx))
  unfold lossAt lag
  rw [t,p]

variable {I : Type*} [Finite Y] (p : I → Y) {r : ℝ} (hr : 0 ≤ r)

include hr
/-- Carry a local Taylor series into the actual spatial weight at
the output anchor. The rows are already divided by the local radius.
The very same expansion works for every mask with the indicated bounds. -/
theorem local_row {b : Γ → Y} {y : Y} {D R : ℝ} {F : Series Γ}
    {f : (Γ → ℝ) → ℂ} (hd : 0 ≤ D) (hf : ‖F‖ ≤ R) (hl : Local F b y D f)
    {T : Γ → Series I} (ht : ∀ i, cost (w p hr {b i}) (T i) ≤ 1) :
    cost (w p hr {y}) (place b y D F T) ≤ Real.exp (r * (2*D)) * R ∧
    (∀ (v : Value (I →₀ ℕ)) (u : Γ → ℝ), (∀ i, |u i| ≤ 1) →
      (∀ i, evaluate v (T i) = (u i:ℂ)) → evaluate v (place b y D F T) = f u) ∧
    ∀ (S : Γ → Series I) (ε : ℝ), 0 ≤ ε →
      (∀ i, cost (w p hr {b i}) (S i) ≤ 1/2) →
      (∀ i, cost (w p hr {b i}) (S i - T i) ≤ ε) →
      cost (w p hr {y}) (place b y D F S - place b y D F T) ≤
        Real.exp (r * (2*D)) * R * (2*ε) := by
  have e := mul_le_mul_of_nonneg_left hf (Real.exp_pos (r*(2*D))).le
  refine ⟨(price p hr hd ht F).trans e,correct p hr hd hl ht,?_⟩
  intro S ε he hs hδ
  refine (perturb p hr hd (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) he hs ht hδ F).trans ?_
  rw [show ε/(1-1/2) = 2*ε by ring]
  exact mul_le_mul_of_nonneg_right e (by positivity)

end
end YMCS.MeanSeries
