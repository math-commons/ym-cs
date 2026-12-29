import GibbsNecessary

/-!
# Finite rank from one-step comparison with a Gibbs mean
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare.Gibbs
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

def Single (α prices : ℕ → ℝ) (g₂ : ℝ) (k : ℤ) (r : ℕ) (A D ε : ℝ) :=
  ∃ R x y, 0 < R ∧ Rectangle.Fits A D x y ∧
    ∃ U : Tower α prices g₂ k R x y, ∃ᶠ i in atTop, PanelTest U r ε i

theorem rank (f : Profile α prices g₂ k P) (j : ∀ i, 0 < α i)
    (v : Tendsto α atTop (𝓝[>] 0)) (a : Candidate g₂ k P) (q : 0 < g₂)
    (o : 1 < A) (e : 0 < ε) (h : Rectangle.Sufficient r A D ε)
    (s : Single α prices g₂ k r A D ε) : Stable (Stress.rect P) r := by
  obtain ⟨R,x,y,i,u,T,w⟩ := s
  have ox := (zero_lt_one.trans o).trans_le u.1.1
  have oy := (zero_lt_one.trans o).trans_le u.2.1
  obtain ⟨X,b⟩ := (unpriced q a i).lists ox oy
  exact h a q i u b (panel_limit j v i (T.data f j v i ox oy) b e.le w)

theorem single_iff (f : Profile α prices g₂ k P) (j : ∀ i, 0 < α i)
    (v : Tendsto α atTop (𝓝[>] 0)) (a : Candidate g₂ k P) (q : 0 < g₂)
    (o : 1 < A) (u : A ≤ D) (e : 0 < ε) (h : Rectangle.Sufficient r A D ε) :
    Single α prices g₂ k r A D ε ↔ Stable (Stress.rect P) r := by
  refine ⟨rank f j v a q o e h,?_⟩
  intro b
  obtain ⟨R,i,y⟩ := ((eventually_gt_atTop 0).and
    (late f j v a q b o.le (o.le.trans u) e)).exists
  obtain ⟨T⟩ := towers j q prices k R A D
  exact ⟨R,A,D,i,⟨⟨le_rfl,u⟩,u,le_rfl⟩,T,(y T).frequently⟩

theorem exact (j : 0 < r) (o : 1 < A) (u : A ≤ D) :
    ∃ ε > 0, ∀ l : ℕ, ∃ α : ℕ → ℝ, (∀ i, 0 < α i) ∧
      Tendsto α atTop (𝓝[>] 0) ∧
      (∀ R x y, Nonempty (Tower α (truePrice α 1 l) 1 l R x y)) ∧
      (Single α (truePrice α 1 l) 1 l r A D ε ↔ ThermalBound.Scalar l r) := by
  obtain ⟨ε,e,h⟩ := Rectangle.positive j o u
  refine ⟨ε,e,?_⟩
  intro l
  obtain ⟨P,α,a,_,i,v,f,y,_⟩ := calibrated_gap.{0} (l:ℤ) one_pos
  exact ⟨α,i,v,y,(single_iff f i v a one_pos o u e h).trans
    (AlongTime.Window.standard_iff a)⟩

#print axioms rank
#print axioms single_iff
#print axioms exact

end YMCS.Five.Exterior.OneSquare.Gibbs
