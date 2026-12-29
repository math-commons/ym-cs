import EntropyCold

/-!
# Entropy above the exact ground multiplicity as an integrated response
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

def density (f : ℝ → ℝ) (t : ℝ) := t * deriv (deriv f) t

lemma loss_derivative (d : Smooth f) (p : 0 < t) :
    HasDerivAt (fun s => -entropy f s) (density f t) t := by
  have e := ((d t p).derivWithin (m:=⊤) le_top)
  have h : HasDerivAt (deriv f) (deriv (deriv f) t) t :=
    (e.differentiableAt (by simp)).hasDerivAt
  have z := ((d.diff t p).hasDerivAt.sub ((hasDerivAt_id' t).mul h)).neg
  rw [one_mul,sub_add_cancel_left,neg_neg] at z
  exact z

theorem area (h : ConvexOn ℝ (Set.Ioi 0) f) (e : HeatList f X) (b : Edge X n)
    (p : 0 < t) :
    IntegrableOn (density f) (Set.Ioi t) ∧
    (∀ s ∈ Set.Ioi t, 0 ≤ density f s) ∧
    entropy f t = log n + ∫ s in Set.Ioi t, density f s := by
  have d := heat_smooth e
  have i := (loss_derivative d p).continuousAt.continuousWithinAt (s:=Set.Ici t)
  have q : ∀ x ∈ Set.Ioi t, HasDerivAt (fun s => -entropy f s) (density f x) x :=
    fun _ v => loss_derivative d (p.trans v)
  have r : ∀ s ∈ Set.Ioi t, 0 ≤ density f s :=
    fun _ y => mul_nonneg (p.trans y).le (capacity_nonneg h e (p.trans y))
  have z := (cold h e b).neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg i q r z,r,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg i q r z]
  ring

lemma entropy_floor (h : ConvexOn ℝ (Set.Ioi 0) f) (e : HeatList f X) (b : Edge X n)
    (p : 0 < t) : log n ≤ entropy f t := by
  obtain ⟨_,v,w⟩ := area h e b p
  rw [w]
  exact le_add_of_nonneg_right (setIntegral_nonneg measurableSet_Ioi v)

#print axioms loss_derivative
#print axioms area
#print axioms entropy_floor

end YMCS.Marked.Stress.Time
