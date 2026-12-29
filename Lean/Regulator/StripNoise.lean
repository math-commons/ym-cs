import StripLifts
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

namespace Coupling
variable {x : Site M} {y : Site N} {U : Field M} {V : Field N} {g : Test N}

theorem compare (h : Tall (2*n+1) M) (j : Tall (2*n+1) N)
    (F : Field M → ℝ) (G : Field N → ℝ) (s : ℝ)
    (e : ∀ U V, Match x y n U V → F U = G V) : expect s F = expect s G := by
  let a := insertAt (n := n) x
  let b := insertAt (n := n) y
  have i : Function.Injective a := embed x h
  have u : Function.Injective b := embed y j
  let φ := fun Z => F (Function.extend a Z 1)
  let ψ := fun Z => G (Function.extend b Z 1)
  have r : φ = ψ := by
    funext Z
    exact e _ _ (agree ((Function.extend_comp i Z 1).trans (Function.extend_comp u Z 1).symm))
  have w : F = fun U => ψ (U ∘ a) := by
    funext U
    exact e _ _ (agree (Function.extend_comp u (U ∘ a) 1).symm)
  have v : G = fun V => φ (V ∘ b) := by
    funext V
    exact (e _ _ (agree (Function.extend_comp i (V ∘ b) 1))).symm
  exact (congrArg (expect s) w).trans ((project s ψ a i).trans
    ((congrArg (expect s) r.symm).trans ((project s φ b u).symm.trans
      (congrArg (expect s) v.symm))))

lemma noise (hs : 0 ≤ s) (U : Field (fine l M)) (f : Test M) :
    (Test.back (Cut.whole l M) hs f).w U =
      expect s (fun Z => f.w (Z * Vacuum.predict l M U)) := by
  rw [back_noise]
  simp only [expect,weight,prod_div_distrib,prod_const,card_univ,std,law,prior]

lemma Match.path (h : Match x y n U V) (p : List Dir) (hp : p.length ≤ n) :
    (links U).along x p = (links V).along y p := by
  induction p generalizing n x y with
  | nil => rfl
  | cons a p ih =>
    simp only [List.length_cons] at hp
    have w : (links U).U x a = (links V).U y a := by
      rcases a with ⟨i,b⟩
      cases b
      · simpa [Links.endAt,links] using h [] (by simp) i
      · simpa [Links.endAt,links,sub_eq_add_neg] using congrArg Inv.inv
          (h [(i,true)] (by simp; omega) i)
    rw [Links.along,Links.along,w]
    refine congrArg ((links V).U y a * ·) (ih (n := p.length) ?_ le_rfl)
    intro q hq i
    rw [← Links.start,← Links.start]
    exact h (a :: q) (by simp; omega) i

end Coupling

end
end YMCS.Torus.Vacuum.Forest
