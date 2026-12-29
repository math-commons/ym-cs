import GibbsRank

/-!
# Variational test for the first omitted one-step weight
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

lemma Form.lower (h : Form H r q) (p : 0 ≤ q) : Strip.Cutoff.raw H r ≤ q := by
  by_cases k : r < Fintype.card H.J
  · obtain ⟨E,_,_,_,A,i,z⟩ := h
    let s : Fin (r+1) → Fin (Fintype.card H.J) := fun j => ⟨j.val,by omega⟩
    have inj : Function.Injective s := fun _ _ e =>
      Fin.ext (congrArg (fun j : Fin (Fintype.card H.J) => j.val) e)
    let a := (frame H) ∘ listing H ∘ s
    have g : Orthonormal ℂ a := (frame H).orthonormal.comp _ ((listing H).injective.comp inj)
    have e (j : Fin (r+1)) :
        tick H 1 (a j) = ((basis H).e (listing H (s j)):ℂ) • a j := tick_one H _
    refine minmax i z g e ?_
    intro j
    simp only [Strip.Cutoff.raw,pad,dif_pos k]
    exact sorted H (show s j ≤ ⟨r,k⟩ from Nat.le_of_lt_succ j.isLt)
  simpa only [Strip.Cutoff.raw,pad,dif_neg k] using p

theorem form_iff (p : 0 ≤ q) : Form H r q ↔ Strip.Cutoff.raw H r ≤ q :=
  ⟨fun h => h.lower p,upper⟩

def Check (H : Strip.Cutoff.Panel) (r m : ℕ) (ε : ℝ) :=
  warm H ∧ ∃ q : ℝ, 0 ≤ q ∧ q^m ≤ ε ∧ Form H r (q * mean H m)

theorem check_iff (p : warm H) (i : 0 < m) :
    Check H r m ε ↔ Strip.Cutoff.raw H r ^ m ≤ ε * mean H m ^ m := by
  have b := mean_pos p i
  constructor
  · rintro ⟨_,q,a,c,h⟩
    have g := pow_le_pow_left₀ (raw_nn H r) (h.lower (mul_nonneg a b.le)) m
    rw [mul_pow] at g
    exact g.trans (mul_le_mul_of_nonneg_right c (pow_nonneg b.le _))
  intro h
  exact ⟨p,Strip.Cutoff.raw H r / mean H m,div_nonneg (raw_nn H r) b.le,
    by rw [div_pow]; exact (div_le_iff₀ (pow_pos b _)).mpr h,
    upper (div_mul_cancel₀ _ b.ne').ge⟩

#print axioms Form.lower
#print axioms form_iff
#print axioms check_iff

end YMCS.Five.Exterior.OneSquare.Gibbs
