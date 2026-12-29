import EntropyRate

/-!
# Response left beyond every comparable time period
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical
namespace YMCS.Marked.Stress.Time
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
open Torus.Bridge.Chart Real
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {t x y z u v a b : ℝ} {n m j r : ℕ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}
variable {A C : ι → ℝ} {N M J K : ι → ℕ} {Q : ι → Mesh 1}
variable {F G X : ℕ → ℝ} {B D Y : ι → ℕ → ℝ}
variable {I : Type} [Fintype I] {W : ℕ → ℂ} {c : I → ℝ} {s : I → ℕ}

open Five.Exterior.OneSquare Five.Exterior.OneSquare.Gibbs.Adjacent
open Five.Exterior.Slab.AlongTime.Pressure (size)
variable {R H : ℝ} {k₀ : ℕ} {o : Mesh 1}

open MeasureTheory

open Five.Exterior.LimitRank
variable {δ ε μ D K₀ A₀ : ℝ}
variable {W₁ : Period → ℝ}

def over (f : ℝ → ℝ) (t : ℝ) := ∫ s in Set.Ioi t, density f s

def errorAt (A₀ μ δ D : ℝ) := (1+2/δ)*(2*(A₀*exp (-μ*((1-δ)*D))))

lemma error_zero (q : 0 < μ) (b : δ < 1) (A₀ : ℝ) :
    Tendsto (errorAt A₀ μ δ) atTop (𝓝 0) := by
  have u := tendsto_id.const_mul_atTop (sub_pos.mpr b)
  have w := (((InfiniteBox.Cylinder.exp_fades q A₀).comp u).const_mul 2).const_mul (1+2/δ)
  rw [mul_zero,mul_zero] at w
  exact w

theorem defect_rate (a : Regular P) (w : Replicas.Profile k P) (g : Replicas.Profile k W₁)
    (v : Fast (rect W₁) z n A₀ μ) (o : 0 < n) (q : 0 < μ)
    (h : 0 < δ) (b : δ < 1) (K₀ : ℝ) :
    ∀ᶠ D : ℝ in atTop, ∀ t ∈ Set.Icc D (K₀*D), ∀ x ∈ Set.Icc D (K₀*D),
      ∀ y ∈ Set.Icc D (K₀*D), ∀ X, HeatList (fun s => rect P s x y) X →
      ∀ j, Edge X j → |over (fun s => rect P s x y) t - (log n - log j)| ≤ errorAt A₀ μ δ D := by
  filter_upwards [eventually_gt_atTop 0,entropy_rate a w g v o q h b K₀] with D p y₀ t rt x rx y ry X e j d
  have l := y₀ t rt x rx y ry
  have r := area (a.trace.convex (p.trans_le rx.1) (p.trans_le ry.1)) e d (p.trans_le rt.1)
  rw [r.2.2] at l
  unfold over
  rw [show ∀ u v z : ℝ, u-(v-z) = z+u-v by intros;ring]
  exact l

theorem scalar_defect (a : Regular P) (w : Replicas.Profile k₀ P)
    (c : ThermalBound.Scalar k₀ r) :
    ∃ (n : ℕ) (μ : ℝ), 0 < n ∧ n ≤ r ∧ 0 < μ ∧
      ∀ δ, 0 < δ → δ < 1 → ∀ K₀ : ℝ,
        ∀ᶠ D : ℝ in atTop, ∀ t ∈ Set.Icc D (K₀*D), ∀ x ∈ Set.Icc D (K₀*D),
          ∀ y ∈ Set.Icc D (K₀*D), ∀ X, HeatList (fun s => rect P s x y) X →
          ∀ j, Edge X j → |over (fun s => rect P s x y) t - (log n - log j)| ≤
            errorAt (pref n) μ δ D := by
  obtain ⟨_,_,n,μ,g,o,u,q,v⟩ := c
  exact ⟨n,μ,o,u,q,fun _ h b => defect_rate a w g v o q h b⟩

#print axioms error_zero
#print axioms defect_rate
#print axioms scalar_defect

end YMCS.Marked.Stress.Time
