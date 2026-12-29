import RectFactor
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open WilsonFree
namespace Repeated
variable {ε : ℝ} {U : Field M} {V : Field N} {x : Site M} {y : Site N} {m : ℕ}
open YMCS.HighForm Slice.Continuation YMCS.SignedCover.TiltDisk
variable (a : Rect M N)
  {A₀ : Field (fine l M) → ℝ} {D₀ : Field (fine l N) → ℝ}
  {U₀ : Field (fine l M)} {V₀ : Field M}
  (P : Form (Slice.bare l M τ A₀ V₀ U₀))
  (Q : Form (Slice.bare l N τ D₀ (a.copy V₀) ((a.finer l).copy U₀)))

variable (g : Translation a) (g₀ : Field (fine l N) → ℂ)
  (q : ∀ x, Q.op (g.permute l x) = g.permute l (Q.op x))

include q in
theorem Translation.packet (x : Modes l N)
    (h : g₀ ((g.finer l).roll (Comparison.displaced Q t x)) = g₀ (Comparison.displaced Q t x)) :
    signedPacket Q g₀ t R (x ∘ g.alias l) = signedPacket Q g₀ t R x := by
  have v : Slice.offset Q t (x ∘ g.alias l) = g.permute l (Slice.offset Q t x) := by
    rw [Slice.offset,Slice.offset,map_smul]
    exact congrArg (t • ·) (functions Q.symm Q.symm (fun r => (Real.sqrt r)⁻¹)
      q (WithLp.toLp 2 x))
  have w : Comparison.displaced Q t (x ∘ g.alias l) =
      (g.finer l).roll (Comparison.displaced Q t x) := by
    rw [Comparison.displaced,Comparison.displaced,v]
    simpa only [Translation.roll_copy] using! g.roll_displace
      ((a.finer l).copy U₀) (Slice.offset Q t x).ofLp
  have r := g.exchange_factors (Z := (a.finer l).copy U₀) (V := a.copy V₀)
    (heat τ t) (Slice.offset Q t x).ofLp (cancelGaussian x)
  rw [Translation.roll_copy,g.roll_copy] at r
  rw [signed_value,signed_value,w,h,v]
  exact congrArg (fun u : ℝ => (_:ℂ) * (u:ℂ)) r

theorem Rect.copies (f : Modes l N → ℂ)
    (q : ∀ g : Translation a, ∀ x ∈ Gibbs.box (Free l N) R, f (x ∘ g.alias l) = f x) :
    Copies (a.slot (l := l)) R f := by
  intro i j e y hy z hz
  obtain ⟨w,k⟩ := a.transitive e.symm
  have s : Function.update (Gibbs.pull a.slot y) i z ∘ w.alias l =
      Function.update (Gibbs.pull a.slot y) j z := by
    funext o
    by_cases p : o = j
    · subst o; simp [k]
    have u : w.alias l o ≠ i := k ▸ (w.alias l).injective.ne p
    simp [Gibbs.pull,p,u,w.slot_same]
  exact ((congrArg f s).symm.trans (q w _ (Gibbs.inside (Gibbs.pull_in hy _) i hz))).symm

end Repeated

end
end YMCS.Torus.Vacuum.Forest
