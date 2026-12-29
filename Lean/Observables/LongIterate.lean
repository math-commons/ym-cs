import LongChoice

/-!
# Exponential approach after the time-first limit and on every sufficiently long torus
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

def Unrestricted (l : ℕ) (κ : ℝ) :=
  ∀ {m : ℕ} (P : Plan m), Function.Injective P.pos →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M, ∀ᶠ n in atTop, ∀ X Y, crossSection n M X Y →
      Separated X Y P ∧ dist (limit l X Y P) (plane l P) ≤ K*exp (-κ)^n ∧
      ∀ T, 2*(n:ℝ) ≤ T → Clear P (cell T X Y) ∧
        dist (torus l X Y P T) (plane l P) ≤ K*exp (-κ)^n

theorem Extended.unrestricted (h : Extended l sp d γ κ) (a : Unsplit sp d) :
    Unrestricted l κ := by
  intro m P i
  obtain ⟨K,p,u⟩ := h P i
  refine ⟨K,p,fun M => ?_⟩
  filter_upwards [u M,a M,eventually_gt_atTop 0] with n w t b
  intro X Y y
  obtain ⟨p,q⟩ := y.pos b
  have f := fun T e => w X Y y T e (Or.inl (t X Y y))
  have g : Separated X Y P := (separated_iff p q).mpr
    ((eventually_ge_atTop _).mono fun T e => (f T e).1)
  refine ⟨g,le_of_tendsto ((tends l p q g).dist tendsto_const_nhds) ?_,f⟩
  exact (eventually_ge_atTop _).mono fun T e => (f T e).2

theorem time_first (f : Replicas.Profile l Z₀) (a : Fast (Stress.rect Z₀) z d (pref d) μ)
    (p : 0 < d) (v : 0 < μ) (w : Unsplit sp d) :
    UniformCylinders l (μ/2) ∧ ∃ κ, 0 < κ ∧ Unrestricted l κ := by
  obtain ⟨κ,q,e⟩ := long_boxes sp f a p v le_rfl (half_pos v)
  exact ⟨(w.separation a p v (LimitRank.pref_pos _)).cylinders f (half_pos v),κ,q,e.unrestricted w⟩

theorem rank_one (s : ThermalBound.Scalar l 1) :
    (∃ σ, 0 < σ ∧ UniformCylinders l σ) ∧ ∃ κ, 0 < κ ∧ Unrestricted l κ := by
  obtain ⟨Z₀,z,d,μ,f,p,r,v,a⟩ := s
  have e : d=1 := by omega
  subst d
  obtain ⟨sp⟩ := spectra (regular f).trace
  have u : Unsplit sp 1 :=
    fun _ => .of_forall fun _ _ _ _ => Flat.one _
  have h := time_first f a p v u
  exact ⟨⟨_,half_pos v,h.1⟩,h.2⟩

#print axioms Extended.unrestricted
#print axioms time_first
#print axioms rank_one

end YMCS.Marked.InfiniteBox.Cylinder
