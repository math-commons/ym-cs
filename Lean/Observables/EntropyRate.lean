import EntropySlope

/-!
# Exponential entropy convergence at all strict subrates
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

lemma same_profile (a : Replicas.Profile k P) (b : Replicas.Profile k W₁)
    (p : 0 < t) (q : 0 < x) (r : 0 < y) :
    rect P t x y = rect W₁ t x y := by
  have e := cell_live p q r
  haveI := thermal_samples one_pos _ e
  exact tendsto_nhds_unique (a.2 _ e) (b.2 _ e)

lemma width (p : 0 < D) (s : t ∈ Set.Icc D (K₀*D)) (h : 0 < δ) (b : δ < 1) :
    t ∈ Set.Icc ((1-δ)*D) ((2*K₀/(1-δ))*((1-δ)*D)) ∧
    (1-δ)*t ∈ Set.Icc ((1-δ)*D) ((2*K₀/(1-δ))*((1-δ)*D)) ∧
    (1+δ)*t ∈ Set.Icc ((1-δ)*D) ((2*K₀/(1-δ))*((1-δ)*D)) := by
  have r := p.trans_le s.1
  rw [← mul_assoc,div_mul_cancel₀ _ (sub_pos.mpr b).ne']
  simp only [Set.mem_Icc]
  exact ⟨⟨by nlinarith [s.1],by nlinarith [s.2]⟩,
    ⟨mul_le_mul_of_nonneg_left s.1 (sub_pos.mpr b).le,by nlinarith [s.2]⟩,
    ⟨by nlinarith [s.1],by nlinarith [s.2]⟩⟩

theorem entropy_rate (a : Regular P) (w : Replicas.Profile k P) (g : Replicas.Profile k W₁)
    (v : Fast (rect W₁) z n A₀ μ) (o : 0 < n) (q : 0 < μ)
    (h : 0 < δ) (b : δ < 1) (K₀ : ℝ) :
    ∀ᶠ D : ℝ in atTop, ∀ t ∈ Set.Icc D (K₀*D), ∀ x ∈ Set.Icc D (K₀*D),
      ∀ y ∈ Set.Icc D (K₀*D), |entropy (fun s => rect P s x y) t - log n| ≤
        (1+2/δ)*(2*(A₀*exp (-μ*((1-δ)*D)))) := by
  have u := tendsto_id.const_mul_atTop (sub_pos.mpr b)
  filter_upwards [eventually_gt_atTop 0,u.eventually (v (2*K₀/(1-δ))),
    u.eventually ((InfiniteBox.Cylinder.exp_fades q A₀).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)))] with D p m j t rt x rx y ry
  have i := p.trans_le rx.1
  have l := p.trans_le ry.1
  have r := p.trans_le rt.1
  have E (s : ℝ) (s₀ : s ∈ Set.Icc ((1-δ)*D) ((2*K₀/(1-δ))*((1-δ)*D))) :
      |rect P s x y - (z*x*y)*s - log n| ≤ 2*(A₀*exp (-μ*((1-δ)*D))) := by
    rw [same_profile w g ((mul_pos (sub_pos.mpr b) p).trans_le s₀.1) i l,
      show z*x*y*s = z*(s*x*y) by ring]
    exact near_log o j.le (m s s₀ x (width p rx h b).1 y (width p ry h b).1)
  obtain ⟨a₁,b₁,c₁⟩ := width p rt h b
  exact entropy_slope (a.trace.convex i l) r (force_at a.trace r i l).differentiableAt
    h b (E _ a₁) (E _ b₁) (E _ c₁)

#print axioms same_profile
#print axioms width
#print axioms entropy_rate

end YMCS.Marked.Stress.Time
