import EntropyCapacity

/-!
# Rank from the time-integrated response of one spatial square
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

def sectionLog (P : Period → ℝ) (R : ℝ) (t : ℝ) := rect P t (2*R) (2*R)

def budget (P : Period → ℝ) (R t H : ℝ) :=
  ∃ (X : ℕ → ℝ) (n : ℕ), HeatList (sectionLog P R) X ∧ Edge X n ∧
    (∫ s in Set.Ioi (t*R), density (sectionLog P R) s) ≤ log H - log n

lemma section_convex (a : Regular P) (p : 0 < R) :
    ConvexOn ℝ (Set.Ioi 0) (sectionLog P R) :=
  a.trace.convex (by positivity) (by positivity)

theorem budget_iff (a : Regular P) (p : 0 < R) (q : 0 < t) :
    budget P R t H ↔ squareEntropy P R t ≤ log H := by
  have d := section_convex a p
  change _ ↔ entropy (sectionLog P R) (t*R) ≤ log H
  constructor
  · rintro ⟨X,n,e,b,y⟩
    rw [(area d e b (mul_pos q p)).2.2]
    linarith
  intro u
  obtain ⟨X,e⟩ := a.trace.lists (show 0 < 2*R by positivity) (show 0 < 2*R by positivity)
  have b := counted e
  refine ⟨X,_,e,b,?_⟩
  rw [(area d e b (mul_pos q p)).2.2] at u
  linarith

theorem integral_rank (o : 0 < r) (p : (r:ℝ) < H) (u : H < (r:ℝ)+1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (n : ℕ) (P : Period → ℝ), Regular P → Replicas.Profile n P →
      ((∃ R, 0 < R ∧ budget P R t H) ↔ ThermalBound.Scalar n r) := by
  filter_upwards [self_mem_nhdsWithin,exact_entropy o p u] with t g h n P a w
  rw [← (h n P a w).1]
  exact exists_congr fun R => and_congr_right fun b => budget_iff a b g

theorem physical_rank (o : 0 < r) (k₀ : ℕ) :
    ∃ P, Regular P ∧ Replicas.Profile k₀ P ∧
      (ThermalBound.Scalar k₀ r ↔
        ∃ᶠ t : ℝ in 𝓝[>] 0, ∃ R, 0 < R ∧ budget P R t (r+1/2)) := by
  obtain ⟨P,a,w⟩ := Stress.actual k₀
  have e := integral_rank o (show (r:ℝ) < r+1/2 by linarith) (by linarith)
  refine ⟨P,a,w,⟨fun h => (e.mono fun _ q => (q k₀ P a w).mpr h).frequently,?_⟩⟩
  intro h
  obtain ⟨t,p,q⟩ := (h.and_eventually e).exists
  exact (q k₀ P a w).mp p

#print axioms section_convex
#print axioms budget_iff
#print axioms integral_rank
#print axioms physical_rank

end YMCS.Marked.Stress.Time
