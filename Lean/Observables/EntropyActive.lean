import EntropyChoices

/-!
# Sharp gap from any admissible adjacent pair with a strict marked signal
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
open InfiniteBox.Cylinder (Unsplit UniformSeparation crossSection grow_two Flat)
variable {sp : Five.Exterior.Spectrum (rect P)}

open InfiniteBox InfiniteBox.Ninety
variable {κ : Type} {J₀ : Filter κ} {B₀ : κ → Mesh 1}

theorem choice_active [J₀.NeBot] (d₀ : Admissible v H) (p : 0 < R) (s : ReadingAt k₀ R H v)
    (u : Tendsto (fun i => (B₀ i).a) J₀ (𝓝 0)) (b : Escape J₀ (fun i => lengths (B₀ i))) :
    Seen k₀ J₀ B₀ ↔ ActivePlane k₀ R := by
  obtain ⟨_,a,w⟩ := Stress.actual k₀
  have y := s.cap a w p d₀.pos
  obtain ⟨_,x,j,z⟩ := d₀
  obtain ⟨_,d,e⟩ := cooled_rate a w p j (y.trans z)
  have j := e.2.1
  rw [seen_iff j u b]
  obtain ⟨_,_,_,_,_,_,_,_,g⟩ := construct j
  refine ⟨fun h => ?_,fun f => g.active.mp (f.2.2.2.2.2 g).2.1⟩
  have m := Mass.exact_gap j h g
  have l := d.trans_le (m.2.2 _ (e.2.2.2.2.1 g).1)
  refine ⟨j,construct j,(Cylinder.order_from_vacuum j g (g.unique j)).1,l,
    (Space.connected_sharp j h m.1).mpr le_rfl,?_⟩
  intro E _ _ _ T φ h₀
  exact ⟨h₀.unique j,h₀.active.mpr h,(Mass.exact_gap j h h₀).2⟩

theorem active_choices_iff [J₀.NeBot] (k₀ : ℕ) (d : Admissible v H)
    (u : Tendsto (fun i => (B₀ i).a) J₀ (𝓝 0)) (b : Escape J₀ (fun i => lengths (B₀ i))) :
    (∃ R, 0 < R ∧ ReadingAt k₀ R H v ∧ Seen k₀ J₀ B₀) ↔ ThermalBound.Scalar k₀ 1 ∧ Survives k₀ := by
  constructor
  · rintro ⟨R,p,w,s⟩
    have g := (adjacent_rank k₀ d).mpr ⟨R,p,w⟩
    exact ⟨g,(seen_iff g u b).mp s⟩
  rintro ⟨g,v⟩
  obtain ⟨R,p,w⟩ := (adjacent_rank k₀ d).mp g
  exact ⟨R,p,w,(seen_iff g u b).mpr v⟩

#print axioms choice_active
#print axioms active_choices_iff

end YMCS.Marked.Stress.Time
