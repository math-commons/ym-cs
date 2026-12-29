import StripCutWordBandBox
/-! The spectral test is evaluated on the original word at its own width, with the polynomial degree limit taken before the mesh and volume limits. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
namespace Band
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open MeasureTheory
open scoped Classical ComplexOrder ComplexConjugate MatrixOrder
variable {H : Panel} {m n s d : ℕ} {η κ : ℝ}
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A : Law} {C₀ : ℕ → Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ}

def Survey (g : ℝ) (k : ℤ) (U : ListWords α R L D) (H : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (A : Law) (ι : ℕ → ℕ) :=
  ∀ i x y, x+y=3 → Nested (sample g k U H ψ φ i x y) (A.data (1+y) (ι i) (ι i)).re

def Persistent (g : ℝ) (k : ℤ) (U : ListWords α R L D) (H : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (i : ℕ) (η κ : ℝ) :=
  ∀ᶠ a in atTop, ∀ᶠ t in atTop, ∀ᶠ j in atTop,
    hit (Torus.beta g (α (ψ t))) k j (U i (φ a) (ψ t))
      (ticksAt α R (L (φ a)-2*H i-4) (ψ t)-1)
      (ticksAt α R 1 (ψ t)-1) (ticksAt α R 1 (ψ t)) η κ

lemma Survey.read (v : Survey g k U H₀ ψ φ A ι)
    (i x y : ℕ) (u : x+y=3) {s : ℝ} (e : (1:ℝ)+y=s) :
    Nested (sample g k U H₀ ψ φ i x y) (A.data s (ι i) (ι i)).re := by
  subst s
  exact v i x y u

lemma Survey.curvature (v : Survey g k U H₀ ψ φ A ι)
    (p : ∀ i, 0 < α i) (q : 0 < g) (e : 0 ≤ η)
    (h : Persistent g k U H₀ ψ φ i η κ) :
    η^2*κ ≤ (A.data 2 (ι i) (ι i)).re + (A.data 4 (ι i) (ι i)).re -
      2*(A.data 3 (ι i) (ι i)).re := by
  have y := (v.read i 2 1 rfl (by norm_num : (1:ℝ)+(1:ℕ)=2)).sub
    ((v.read i 0 3 rfl (by norm_num : (1:ℝ)+(3:ℕ)=4)).scale (-1))
  have a := y.sub ((v.read i 1 2 rfl (by norm_num : (1:ℝ)+(2:ℕ)=3)).scale 2)
  simp only [neg_one_mul,sub_neg_eq_add] at a
  refine a.lower ?_
  filter_upwards [h] with x u
  filter_upwards [u] with t d
  have j : 0 ≤ Torus.beta g (α (ψ t)) := (div_pos (by norm_num) (mul_pos (p _) q)).le
  exact force_signal j e d

lemma Survey.catch (v : Survey g k U H₀ ψ φ A ι)
    (p : ∀ i, 0 < α i) (q : 0 < g) (e : 0 ≤ η) (r : η ≤ 1)
    (d : κ+3*η < (A.data 2 (ι i) (ι i)).re - (A.data 4 (ι i) (ι i)).re) :
    Persistent g k U H₀ ψ φ i η κ := by
  obtain ⟨_,y,t⟩ := (v.read i 2 1 rfl (by norm_num : (1:ℝ)+(1:ℕ)=2)).sub
    (v.read i 0 3 rfl (by norm_num : (1:ℝ)+(3:ℕ)=4))
  filter_upwards [t,y.eventually (lt_mem_nhds d)] with a u h
  filter_upwards [u.eventually (lt_mem_nhds h)] with s m
  have b : 0 ≤ Torus.beta g (α (ψ s)) := (div_pos (by norm_num) (mul_pos (p _) q)).le
  exact detect_band b e r m

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
