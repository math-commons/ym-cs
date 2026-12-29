import AdjacentMoments

/-!
# The untruncated test on arbitrary shapes approaching a square slab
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

abbrev twin (o : Mesh S) := replicateSides (timeCopies 2) o

lemma twin_limit (p : 0 < t) (R S : ℝ) :
    Tendsto twin (Thin.meshes S R (t/2)) (Thin.meshes S R t) := by
  have v := time_limit 2 (t/2*R) (2/(t/2)) (2/(t/2)) S
  have u : ((2:ℕ+).val:ℝ) * (t/2*R) = t*R := by
    change ((2:ℕ):ℝ) * (t/2*R) = _
    push_cast
    ring
  rw [u,show 2/(t/2)*(t/2*R) = 2/t*(t*R) by field_simp] at v
  unfold Thin.meshes shapeFilter
  dsimp only
  rw [show 2/(t/2)*(t/2*R) = 2/t*(t*R) by field_simp]
  exact v

theorem many (a : Candidate g₂ k P) (q : 0 < g₂) (i : 0 < S) (p : 0 < t)
    (b : t ≤ 1) (u : (r:ℝ) < C) (w : Stable (Stress.rect P) r) :
    ∀ᶠ R in atTop, ∃ᶠ o in Thin.meshes S R t, ∀ j, 0 < j → AtMesh g₂ k o j C := by
  obtain ⟨_,d,o,t₀,y⟩ := w
  have z := div_pos p two_pos
  filter_upwards [(Thin.reading_limit y o z (by linarith)).eventually
    (gt_mem_nhds (lt_of_le_of_lt (Nat.cast_le.mpr t₀) u)),eventually_gt_atTop 0] with R v j
  haveI := Thin.live i j z
  intro e
  obtain ⟨l,h,s⟩ := (((Thin.raw_limit a q i j z).eventually (gt_mem_nhds v)).and
    ((twin_limit p R S).eventually e)).exists
  exact s (fun _ m => doubled q h m)

def Pair (g : ℝ) (k : ℤ) (S t C : ℝ) (J : Mesh S → ℕ) :=
  ∃ R, 0 < R ∧ ∃ᶠ o in Thin.meshes S R t, AtMesh g k o (J o) C

theorem pair_iff (a : Candidate g₂ k P) (q : 0 < g₂) (i : 0 < S)
    (u : (r:ℝ) < C) (b : Thin.TopEnough r t C) {J : Mesh S → ℕ} (s : ∀ o, 0 < J o) :
    Pair g₂ k S t C J ↔ Stable (Stress.rect P) r := by
  constructor
  · rintro ⟨R,y,w⟩
    obtain ⟨X,h⟩ := (unpriced q a y).lists two_pos two_pos
    exact b.2.2 a q y h (mass_cap a q i y h b.1 ((Nat.cast_nonneg _).trans u.le)
      (w.mono fun o e => ⟨_,s o,e⟩))
  intro w
  obtain ⟨R,j,e⟩ := ((eventually_gt_atTop 0).and
    (many a q i b.1 (b.2.1.trans (by norm_num)) u w)).exists
  exact ⟨R,j,e.mono fun o v => v _ (s o)⟩

#print axioms twin_limit
#print axioms many
#print axioms pair_iff

end YMCS.Five.Exterior.OneSquare.Gibbs.Adjacent
