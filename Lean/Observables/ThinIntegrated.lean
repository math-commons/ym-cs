import ThinOccupancy

/-!
# An integrated criterion on arbitrarily thin slabs at one spatial shape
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

variable {κ : Type} [Fintype κ] {ρ ν Y : κ → ℝ} {a c v : ℝ}

open Matrix Slab.AlongTime
open scoped ComplexOrder MatrixOrder
variable {I : Type} [Fintype I] [DecidableEq I] {F₀ P₀ D₀ : FieldM κ I}
variable {E₀ : Matrix I I ℂ} {cuts : FieldM κ H.J}

theorem bounded_share (f : Profile α prices g₂ k P) (j : ∀ i, 0 < α i)
    (v : Tendsto α atTop (𝓝[>] 0)) (a : Candidate g₂ k P) (q : 0 < g₂)
    (o : 0 < r) (p : 0 ≤ C) (e : C < (r:ℝ)+1)
    (h : ∃ᶠ t : ℝ in 𝓝[>] 0, OneState α prices g₂ k t C) : Stable (Stress.rect P) r := by
  obtain ⟨_,⟨R,i,T,y⟩,b⟩ := (h.and_eventually (top_enough o e)).exists
  obtain ⟨X,g⟩ := (unpriced q a i).lists two_pos two_pos
  exact b.2.2 a q i g (trial_limit f j v i g p b.1 y)

theorem arbitrarily_thin (f : Profile α prices g₂ k P) (j : ∀ i, 0 < α i)
    (v : Tendsto α atTop (𝓝[>] 0)) (a : Candidate g₂ k P) (q : 0 < g₂)
    (h : Stable (Stress.rect P) r) (p : (r:ℝ) < C) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, OneState α prices g₂ k t C := by
  filter_upwards [short] with t b
  obtain ⟨R,i,y⟩ := ((eventually_gt_atTop 0).and (trial_late f j v a q p b.1 b.2 h)).exists
  obtain ⟨T⟩ := towers j q prices k R 2 2
  exact ⟨R,i,T,(y T).frequently⟩

theorem integrated_iff (f : Profile α prices g₂ k P) (j : ∀ i, 0 < α i)
    (v : Tendsto α atTop (𝓝[>] 0)) (a : Candidate g₂ k P) (q : 0 < g₂) :
    (∃ b C, 0 < b ∧ 0 ≤ C ∧ ∃ᶠ t : ℝ in 𝓝[>] 0, Testing α prices g₂ k t b C) ↔
    ∃ r, Stable (Stress.rect P) r := by
  constructor
  · rintro ⟨b,C,i,u,h⟩
    obtain ⟨r,z⟩ := exists_nat_gt (exp ((C+1)/b))
    have o : 0 < r := by exact_mod_cast (exp_pos _).trans z
    exact ⟨r,bounded_share f j v a q o (exp_pos _).le (z.trans (lt_add_one _))
      (h.mono fun _ w => w.one i u)⟩
  rintro ⟨r,h⟩
  have t := arbitrarily_thin f j v a q h (lt_add_one (r:ℝ))
  exact ⟨(1/((r:ℝ)+1))^2,0,by positivity,le_rfl,
    (t.mono fun _ y => tilt_of_trial y (by positivity)).frequently⟩

theorem common (l : ℕ) :
    ∃ α : ℕ → ℝ, (∀ i, 0 < α i) ∧ Tendsto α atTop (𝓝[>] 0) ∧
      (∀ R, Nonempty (Tower α (truePrice α 1 l) 1 l R 2 2)) ∧
      ((∃ b C, 0 < b ∧ 0 ≤ C ∧ ∃ᶠ t : ℝ in 𝓝[>] 0, Testing α (truePrice α 1 l) 1 l t b C) ↔
        ∃ r, ThermalBound.Scalar l r) ∧
      ∀ r : ℕ, 0 < r → ∀ C : ℝ, (r:ℝ) < C → C < (r:ℝ)+1 →
      ((∃ᶠ t : ℝ in 𝓝[>] 0, OneState α (truePrice α 1 l) 1 l t C) ↔ ThermalBound.Scalar l r) := by
  obtain ⟨P,α,a,_,j,v,f,y,_⟩ := calibrated_gap.{0} (l:ℤ) one_pos
  refine ⟨α,j,v,fun R => y R 2 2,(integrated_iff f j v a one_pos).trans
    (exists_congr fun _ => AlongTime.Window.standard_iff a),?_⟩
  intro r o C p e
  rw [← AlongTime.Window.standard_iff (r:=r) a]
  exact ⟨bounded_share f j v a one_pos o ((Nat.cast_nonneg _).trans p.le) e,
    fun h => (arbitrarily_thin f j v a one_pos h p).frequently⟩

#print axioms bounded_share
#print axioms arbitrarily_thin
#print axioms integrated_iff
#print axioms common

end YMCS.Five.Exterior.OneSquare.Thin
