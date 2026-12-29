import LongShift

/-!
# The infinite-space correlation on arbitrarily elongated admissible boxes
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}
open LimitRank (Fast pref Uniform)
variable {sp : Spectrum (Stress.rect Z₀)} {κ η δ ε γ M ρ σ : ℝ} {i : ℕ}

def Extended (l : ℕ) (sp : Spectrum (Stress.rect Z₀)) (d : ℕ) (γ κ : ℝ) :=
  ∀ {m : ℕ} (P : Plan m), Function.Injective P.pos →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M, ∀ᶠ n in atTop, ∀ X Y, crossSection n M X Y →
      ∀ T, 2*(n:ℝ) ≤ T → Admissible sp d γ n X Y T →
        Clear P (cell T X Y) ∧ dist (torus l X Y P T) (plane l P) ≤ K*exp (-κ)^n

lemma two_errors {x y s : ℂ} (p : 0 ≤ H) (i : 0 ≤ K)
    (a : dist x y ≤ H*exp (-μ)^n) (b : dist y s ≤ K*exp (-ρ)^n) :
    dist x s ≤ (H+K)*exp (-min μ ρ)^n := by
  rw [add_mul]
  refine (dist_triangle _ y _).trans ((add_le_add a b).trans (add_le_add ?_ ?_))
  · gcongr
    exact min_le_left _ _
  gcongr
  exact min_le_right _ _

theorem extend (sp : Spectrum (Stress.rect Z₀))
    (f : Replicas.Profile l Z₀) (a : Fast (Stress.rect Z₀) z d C μ)
    (p : 0 < d) (b : 0 < C) (v : 0 < μ) (q : 0 ≤ γ) (j : γ < μ/2)
    (h : AllBoxes l ρ) (s : 0 < ρ) :
    Extended l sp d γ (min (μ/2-γ) ρ) := by
  intro m P i
  let Q := shift P (offset P)
  have r : Upper Q := ⟨(moved i).1,fun k => (moved i).2 k 2⟩
  obtain ⟨H,e,g⟩ := compare_time sp f a p b v q j h s r
  obtain ⟨K,u,t⟩ := h P i
  refine ⟨H+K,add_nonneg e u,fun M => ?_⟩
  filter_upwards [g M,t (2*max M 1),clear_late i M] with n z w y
  intro X Y c T k d₀
  have m₁ := y _ _ c _ k
  obtain ⟨m₂,v₁⟩ := w _ c.range
  refine ⟨m₁,two_errors e u ?_ v₁⟩
  unfold torus
  rw [translation l m₁ (offset P),translation l m₂ (offset P)]
  exact z X Y c T k d₀

theorem long_boxes (sp : Spectrum (Stress.rect Z₀))
    (f : Replicas.Profile l Z₀) (a : Fast (Stress.rect Z₀) z d (pref d) μ)
    (p : 0 < d) (v : 0 < μ) (q : 0 ≤ γ) (j : γ < μ/2) :
    ∃ κ, 0 < κ ∧ Extended l sp d γ κ := by
  have w : ThermalBound.Scalar l d := ⟨_,_,_,_,f,p,le_rfl,v,a⟩
  obtain ⟨ρ,s,h⟩ := all_boxes w
  exact ⟨_,lt_min (sub_pos.mpr j) s,extend sp f a p (LimitRank.pref_pos d) v q j h s⟩

#print axioms two_errors
#print axioms extend
#print axioms long_boxes

end YMCS.Marked.InfiniteBox.Cylinder
