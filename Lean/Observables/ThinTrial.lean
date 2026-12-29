import ThinPanelLimit

/-!
# A variational characterization using just one state on a positive slab
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare.Thin
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}


open Slab LimitRank Torus.ObservationGrid
open YMCS.Marked
variable {P : Period → ℝ} {k : ℤ} {g₂ S z M : ℝ} {l d : ℕ}

variable {N V u B : ℝ} {w : ℕ → ℝ}
variable {m : ℕ}

open Strip.Cutoff Slab.Integrated Slab.AlongTime.Window
open scoped InnerProductSpace ComplexConjugate
variable {α prices : ℕ → ℝ} {H : Strip.Cutoff.Panel}
variable {T₀ : Tower α prices g₂ k R 2 2}

def OneState (α prices : ℕ → ℝ) (g : ℝ) (k : ℤ) (t C : ℝ) :=
  ∃ R : ℝ, 0 < R ∧ ∃ T : Tower α prices g k R 2 2, ∃ᶠ i in atTop, Trial T t C i

theorem trial_late (f : Profile α prices g₂ k P) (j : ∀ i, 0 < α i)
    (v : Tendsto α atTop (𝓝[>] 0)) (a : Candidate g₂ k P) (q : 0 < g₂)
    (p : (r:ℝ) < C) (b : 0 < t) (e : t ≤ 1/2) (w : Stable (Stress.rect P) r) :
    ∀ᶠ R in atTop, ∀ T : Tower α prices g₂ k R 2 2, ∀ᶠ i in atTop, Trial T t C i := by
  obtain ⟨_,d,o,t₀,y⟩ := w
  filter_upwards [(reading_limit y o b e).eventually
    (gt_mem_nhds (lt_of_le_of_lt (Nat.cast_le.mpr t₀) p)),eventually_gt_atTop 0] with R u i
  obtain ⟨X,h⟩ := (unpriced q a i).lists two_pos two_pos
  exact trial_fine f j v i h ((Nat.cast_nonneg _).trans p.le) b ((at_most_count h b).trans_lt u)

theorem one_iff (f : Profile α prices g₂ k P) (j : ∀ i, 0 < α i)
    (v : Tendsto α atTop (𝓝[>] 0)) (a : Candidate g₂ k P) (q : 0 < g₂)
    (p : (r:ℝ) < C) (b : TopEnough r t C) :
    OneState α prices g₂ k t C ↔ Stable (Stress.rect P) r := by
  constructor
  · rintro ⟨R,i,_,w⟩
    obtain ⟨X,h⟩ := (unpriced q a i).lists two_pos two_pos
    exact b.2.2 a q i h (trial_limit f j v i h ((Nat.cast_nonneg _).trans p.le) b.1 w)
  intro w
  obtain ⟨R,i,y⟩ := ((eventually_gt_atTop 0).and (trial_late f j v a q p b.1 b.2.1 w)).exists
  obtain ⟨T⟩ := towers j q prices k R 2 2
  exact ⟨R,i,T,(y T).frequently⟩

theorem trial_exact (o : 0 < r) (p : (r:ℝ) < C) (u : C < (r:ℝ)+1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ l : ℕ, ∃ α : ℕ → ℝ, (∀ i, 0 < α i) ∧
      Tendsto α atTop (𝓝[>] 0) ∧ (∀ R, Nonempty (Tower α (truePrice α 1 l) 1 l R 2 2)) ∧
      (OneState α (truePrice α 1 l) 1 l t C ↔ ThermalBound.Scalar l r) := by
  filter_upwards [top_enough o u] with t b
  intro l
  obtain ⟨P,α,a,_,j,v,f,y,_⟩ := calibrated_gap.{0} (l:ℤ) one_pos
  exact ⟨α,j,v,fun R => y R 2 2,(one_iff f j v a one_pos p b).trans
    (AlongTime.Window.standard_iff a)⟩

#print axioms trial_late
#print axioms one_iff
#print axioms trial_exact

end YMCS.Five.Exterior.OneSquare.Thin
