import AverageCenter

/-!
# The single-matrix cost at every physical margin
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

open scoped Matrix.Norms.Frobenius
variable {I : Type} [Fintype I] {Y Z U₀ V₁ : Matrix I I ℂ}
  {κ : Type} [Fintype κ] {η γ : ℝ}

def Budget (H : Strip.Cutoff.Panel) (r m : ℕ) (B : ℝ) :=
  warm H ∧ B ≤ m ∧ ∃ P : Matrix H.J H.J ℂ, Effect H P r ∧
    B*mean H m*norm2 (work H m P) ≤ cost H m (work H m P)

def Witness (α prices : ℕ → ℝ) (g₂ : ℝ) (k : ℤ) (r : ℕ) (A D B : ℝ) :=
  ∃ R x y, 0 < R ∧ Rectangle.Fits A D x y ∧
    ∃ U : Tower α prices g₂ k R x y,
      ∃ᶠ i in atTop, Budget (U.panel i) r (half α R i) B

lemma of_margin (i : 0 < m) (marg : Margin H r m B) : Budget H r m B := by
  obtain ⟨p,j,u⟩ := marg
  refine ⟨p,j,kept H r,effect H r,(cost_iff (effect H r) i).mpr
    ((kept_ratio H r (m+m)).trans ?_)⟩
  exact mul_le_mul_of_nonneg_right (u.lower (mul_nonneg (target_nn i j) (mean_pos p i).le))
    (nn (effect H r).other _)

lemma Witness.one (u : Witness α prices g₂ k r A D B) :
    One α prices g₂ k r A D (exp (-B)) := by
  obtain ⟨R,x,y,i,s,T,h⟩ := u
  refine ⟨R,x,y,i,s,T,h.mono fun i z => ?_⟩
  obtain ⟨p,j,P,d,b⟩ := z
  exact test d p (half_pos ..) j b

theorem scaled (f : Profile α prices g₂ k P) (j : ∀ i, 0 < α i)
    (v : Tendsto α atTop (𝓝[>] 0)) (a : Candidate g₂ k P) (q : 0 < g₂)
    (o : 1 < A) (u : A ≤ D) (h : 0 < r) :
    (∀ B ≥ 0, Witness α prices g₂ k r A D B) ↔ Stable (Stress.rect P) r := by
  constructor
  · intro w
    obtain ⟨ε,e,i⟩ := Rectangle.positive h o u
    let B := max 0 (-log ε)
    have m : exp (-B) ≤ ε := (le_log_iff_exp_le e).mp (by
      linarith only [show -log ε ≤ B from le_max_right ..])
    exact (iff_rank f j v a q o u (exp_pos _)
      (fun z g k t l d => i z g k t l (d.trans m))).mp (w _ (le_max_left ..)).one
  intro w B p
  obtain ⟨R,i,y⟩ := ((eventually_gt_atTop 0).and
    (margins f j v a q w o.le (o.le.trans u) p)).exists
  obtain ⟨T⟩ := towers j q prices k R A D
  exact ⟨R,A,D,i,⟨⟨le_rfl,u⟩,u,le_rfl⟩,T,
    ((y T).mono fun _ a => of_margin (half_pos ..) a).frequently⟩

#print axioms of_margin
#print axioms Witness.one
#print axioms scaled

end YMCS.Five.Exterior.OneSquare.Gibbs.Average
