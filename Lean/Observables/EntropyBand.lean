import EntropyDefect

/-!
# Exponential suppression in every time window of bounded aspect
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

def portion (f : ℝ → ℝ) (t u : ℝ) := ∫ s in Set.Ioc t u, density f s

lemma portion_eq (h : ConvexOn ℝ (Set.Ioi 0) f) (e : HeatList f X) (p : 0 < t) (d : t ≤ u) :
    0 ≤ portion f t u ∧ portion f t u = entropy f t - entropy f u := by
  have b := counted e
  obtain ⟨r,j,l⟩ := area h e b p
  obtain ⟨y,_,z⟩ := area h e b (p.trans_le d)
  have w := setIntegral_union (Set.Ioc_disjoint_Ioi (le_refl u)) measurableSet_Ioi
    (r.mono_set (Set.Ioc_subset_Ioi_self (a:=u))) y
  rw [Set.Ioc_union_Ioi_eq_Ioi d] at w
  unfold portion
  exact ⟨setIntegral_nonneg measurableSet_Ioc (fun s q => j s q.1),by linarith⟩

theorem band_rate (a : Regular P) (w : Replicas.Profile k P) (g : Replicas.Profile k W₁)
    (v : Fast (rect W₁) z n A₀ μ) (o : 0 < n) (q : 0 < μ)
    (h : 0 < δ) (b : δ < 1) (K₀ : ℝ) :
    ∀ᶠ D : ℝ in atTop, ∀ t ∈ Set.Icc D (K₀*D), ∀ u ∈ Set.Icc t (K₀*D),
      ∀ x ∈ Set.Icc D (K₀*D), ∀ y ∈ Set.Icc D (K₀*D),
        portion (fun s => rect P s x y) t u ∈ Set.Icc 0 (2*errorAt A₀ μ δ D) := by
  filter_upwards [eventually_gt_atTop 0,entropy_rate a w g v o q h b K₀] with D p y₀ t rt u ru x rx y ry
  have l := abs_le.mp (y₀ t rt x rx y ry)
  have r := abs_le.mp (y₀ u ⟨rt.1.trans ru.1,ru.2⟩ x rx y ry)
  have i := p.trans_le rx.1
  have j := p.trans_le ry.1
  obtain ⟨X,e⟩ := a.trace.lists i j
  obtain ⟨f,s⟩ := portion_eq (a.trace.convex i j) e (p.trans_le rt.1) ru.1
  refine ⟨f,?_⟩
  unfold errorAt
  linarith

#print axioms portion_eq
#print axioms band_rate

end YMCS.Marked.Stress.Time
