import AdjacentEvery

/-!
# Rank from one pair of actual signed partition functions even at consecutive counts
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare.Gibbs.Adjacent
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}


open Slab LimitRank Torus.ObservationGrid
open YMCS.Marked
variable {P : Period → ℝ} {k : ℤ} {g₂ S z M : ℝ} {l d : ℕ}

variable {N u B : ℝ} {w : ℕ → ℝ}
variable {m : ℕ}

open Slab.AlongTime.Pressure
open LimitRank (dens)
variable {A D K a c : ℝ} {G : ι → Box} {v v' : ι → ℝ}

variable {w₀ : ι → ℝ}

variable {μ : ℝ} {V₀ : Spectrum (Stress.rect P)}

open Strip.Cutoff Slab.Integrated
open scoped InnerProductSpace ComplexConjugate
variable {α prices : ℕ → ℝ} {H : Strip.Cutoff.Panel}
  {T₀ : Tower α prices g₂ k R x y} {q : ℝ}
  {E : Type} [AddCommGroup E] [Module ℂ E] {π₀ : Slab.V H →ₗ[ℂ] E}

variable {W : ℕ → ℕ → ℝ} {t₀ : ℕ → ℝ}


variable {T₁ : Tower α prices g₂ k R 2 2}
open Slab.AlongTime.Window (maximum)

open Torus.Bridge.Chart
variable {β : ℝ} {a₀ b₀ : ℕ} {o : Mesh S}

def Tail (g : ℝ) (k : ℤ) (S t C : ℝ) :=
  ∀ᶠ R in atTop, ∀ᶠ o in Thin.meshes S R t,
    ∀ m, size o 2 ≤ m → ∀ j, 0 < j →
      Small (beta g o.a) k (size o 0) (size o 1) m j C

theorem raw_exact (o : 0 < r) (p : (r:ℝ) < C) (u : C < (r:ℝ)+1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (l : ℕ) (S : ℝ), 0 < S →
      (Tail 1 l S t C ↔ ThermalBound.Scalar l r) ∧
      (∀ J : Mesh S → ℕ, (∀ w, 0 < J w) →
        (Pair 1 l S t C J ↔ ThermalBound.Scalar l r)) := by
  filter_upwards [Thin.top_enough o u] with t b
  intro l S i
  obtain ⟨P,a,_⟩ := Descent.common_profile (l:ℤ) one_pos
  have e := AlongTime.Window.standard_iff (r:=r) a
  refine ⟨⟨?_,fun v => uniform a one_pos i b.1 (b.2.1.trans (by norm_num)) p (e.mpr v)⟩,
    fun J s => (pair_iff a one_pos i p b s).trans e⟩
  intro h
  obtain ⟨R,y,w⟩ := ((eventually_gt_atTop 0).and h).exists
  haveI := Thin.live i y b.1
  exact e.mp ((pair_iff a one_pos i p b (J:=fun _ => 1) (fun _ => one_pos)).mp
    ⟨R,y,(w.mono fun _ z => z _ le_rfl _ one_pos).frequently⟩)

theorem consecutive (o : 0 < r) (l : ℕ) (i : 0 < S) :
    (∃ᶠ t : ℝ in 𝓝[>] 0, Pair 1 l S t (r+1/2) (fun _ => 1)) ↔ ThermalBound.Scalar l r := by
  have e := raw_exact o (show (r:ℝ) < r+1/2 by linarith) (by linarith)
  constructor
  · intro h
    obtain ⟨_,v,w⟩ := (h.and_eventually e).exists
    exact ((w l S i).2 _ (fun _ => one_pos)).mp v
  intro h
  exact (e.mono fun _ z => ((z l S i).2 _ (fun _ => one_pos)).mpr h).frequently

#print axioms raw_exact
#print axioms consecutive

end YMCS.Five.Exterior.OneSquare.Gibbs.Adjacent
