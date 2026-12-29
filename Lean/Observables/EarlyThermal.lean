import EarlyShare

/-!
# A fixed integrated deficit controls the rank on a thin square slab
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare.Gibbs.Early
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

variable {F₀ : Type} [NormedAddCommGroup F₀] [InnerProductSpace ℂ F₀]
  {z₀ Y₀ G₀ : F₀} {β ξ : ℝ}


open Average Adjacent
open Slab.AlongTime.Window (maximum)
variable {T₁ : Tower α prices g₂ k R 2 2} {J : ℕ → ℕ}

def Hit (α prices : ℕ → ℝ) (g : ℝ) (k : ℤ) (r : ℕ) (t B : ℝ) :=
  ∃ R, 0 < R ∧ ∃ T : Tower α prices g k R 2 2,
    ∃ᶠ i in atTop, Budget (T.panel i) r (Adjacent.span α R t i) B

lemma at_double (j : ∀ i, 0 < α i) (e : Tendsto α atTop (𝓝[>] 0)) (p : 0 < R)
    (d : Data f T₁.list) (h : HeatList f X) (a : 0 < t) (b : 0 < B)
    (v : ∃ᶠ i in atTop, Budget (T₁.panel i) r (Adjacent.span α R t i) B) :
    mass (thermal X (t+t)) ≤ cap r B := by
  have z := span_limit j e p a
  have y : Tendsto (fun i => α i/R * ((Adjacent.span α R t i +
      Adjacent.span α R t i:ℕ):ℝ)) atTop (𝓝 (t+t)) := by
    simpa only [Nat.cast_add,mul_add] using z.add z
  refine Thin.share_limit d h (add_pos a a) y (v.mono fun i w => ?_)
  have l := span_pos α R t i
  rw [Tower.list,Thin.price_free _ _ _ (div_pos (j i) p) (add_pos l l)]
  exact (Thin.share_iff (cap_nn r b) (add_pos l l) (pow_pos w.1 _)).mp (share w l b)

theorem rank_cap (f : Profile α prices g₂ k P) (j : ∀ i, 0 < α i)
    (v : Tendsto α atTop (𝓝[>] 0)) (a : Candidate g₂ k P) (q : 0 < g₂)
    (u : 0 < t) (p : 0 < B) (w : Thin.TopEnough d (t+t) (cap r B))
    (y : Hit α prices g₂ k r t B) : Stable (Stress.rect P) d := by
  obtain ⟨R,i,T,e⟩ := y
  obtain ⟨X,h⟩ := (unpriced q a i).lists two_pos two_pos
  exact w.2.2 a q i h (at_double j v i (T.data f j v i two_pos two_pos) h u p e)

theorem hit (f : Profile α prices g₂ k P) (j : ∀ i, 0 < α i)
    (v : Tendsto α atTop (𝓝[>] 0)) (a : Candidate g₂ k P) (q : 0 < g₂)
    (u : 0 < t) (p : 0 ≤ B) (w : Stable (Stress.rect P) r) : Hit α prices g₂ k r t B := by
  obtain ⟨R,i,y⟩ := ((eventually_gt_atTop 0).and (margins_at f j v a q w u p)).exists
  obtain ⟨T⟩ := towers j q prices k R 2 2
  exact ⟨R,i,T,((y T).mono fun _ z => of_margin (span_pos ..) z).frequently⟩

#print axioms at_double
#print axioms rank_cap
#print axioms hit

end YMCS.Five.Exterior.OneSquare.Gibbs.Early
