import AverageOmitted

/-!
# A two-time average comparison at one rectangle exactly detects thermal rank
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare.Gibbs.Average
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


open Matrix
open scoped ComplexOrder MatrixOrder
variable {P₀ Q₁ W₁ : Matrix H.J H.J ℂ}
  {τ : ℕ → ℝ}

def One (α prices : ℕ → ℝ) (g₂ : ℝ) (k : ℤ) (r : ℕ) (A D ε : ℝ) :=
  ∃ R x y, 0 < R ∧ Rectangle.Fits A D x y ∧
    ∃ U : Tower α prices g₂ k R x y,
      ∃ᶠ i in atTop, Test (U.panel i) r (half α R i) ε

lemma population (j : ∀ i, 0 < α i) (v : Tendsto α atTop (𝓝[>] 0)) (p : 0 < R)
    (d : Data f T₀.list) (h : HeatList f X)
    (b : ∃ᶠ i in atTop, Test (T₀.panel i) r (half α R i) ε) :
    fraction X r 1 ≤ ε := by
  have l := half_limit j v p
  have z : Tendsto (fun i => α i/R * ((half α R i+half α R i:ℕ):ℝ)) atTop (𝓝 1) := by
    simpa only [Nat.cast_add,mul_add,show (1:ℝ)/2+1/2=1 by norm_num] using l.add l
  exact rest_fraction h one_pos (trial_limit d h one_pos z
    (b.mono fun i o => o.trial (half_pos ..) (div_pos (j i) p) _))

theorem iff_rank (f : Profile α prices g₂ k P) (j : ∀ i, 0 < α i)
    (v : Tendsto α atTop (𝓝[>] 0)) (a : Candidate g₂ k P) (q : 0 < g₂)
    (o : 1 < A) (u : A ≤ D) (e : 0 < ε) (h : Rectangle.Sufficient r A D ε) :
    One α prices g₂ k r A D ε ↔ Stable (Stress.rect P) r := by
  constructor
  · rintro ⟨R,x,y,i,s,T,b⟩
    have ox := (zero_lt_one.trans o).trans_le s.1.1
    have oy := (zero_lt_one.trans o).trans_le s.2.1
    obtain ⟨X,w⟩ := (unpriced q a i).lists ox oy
    exact h a q i s w (population j v i (T.data f j v i ox oy) w b)
  intro w
  obtain ⟨R,x,y,i,s,T,b⟩ := (single_iff f j v a q o u e h).mpr w
  exact ⟨R,x,y,i,s,T,b.mono fun i k => of_check k (half_pos ..)⟩

theorem actual (l : ℕ) :
    ∃ α : ℕ → ℝ, (∀ i, 0 < α i) ∧ Tendsto α atTop (𝓝[>] 0) ∧
      (∀ R x y, Nonempty (Tower α (truePrice α 1 l) 1 l R x y)) ∧
      ∀ (r : ℕ) (A D : ℝ), 0 < r → 1 < A → A ≤ D →
      ((∀ ε > 0, One α (truePrice α 1 l) 1 l r A D ε) ↔ ThermalBound.Scalar l r) := by
  obtain ⟨P,α,a,_,i,v,f,y,_⟩ := calibrated_gap.{0} (l:ℤ) one_pos
  refine ⟨α,i,v,y,?_⟩
  intro r A D j o u
  obtain ⟨ε,e,h⟩ := Rectangle.positive j o u
  rw [← AlongTime.Window.standard_iff a]
  refine ⟨fun b => (iff_rank f i v a one_pos o u e h).mp (b ε e),?_⟩
  intro w δ p
  obtain ⟨R,t,z⟩ := ((eventually_gt_atTop 0).and
    (late f i v a one_pos w o.le (o.le.trans u) p)).exists
  obtain ⟨T⟩ := y R A D
  exact ⟨R,A,D,t,⟨⟨le_rfl,u⟩,u,le_rfl⟩,T,
    ((z T).mono fun _ b => of_check b (half_pos ..)).frequently⟩

#print axioms population
#print axioms iff_rank
#print axioms actual

end YMCS.Five.Exterior.OneSquare.Gibbs.Average
