import WideCorners
/-!
# Three reflections give lower control from a single central reading
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.WindowTest
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open FiveBox
open Torus.ShortTrace (Padded)
variable {B : Schedule} {l j t x y a b c i s n m r Q d : ℕ}
variable {U : Modes} {F : Logs} {p q u v ε : ℝ}
variable {L : ℕ} {C z : ℝ} {w Z : ℕ → ℝ}


open Corner (Within)

lemma reflected (w : Ends (B.logs l j) L p z) (g : c+c = L+1)
    (u : Within L t) (v : Within L x) (a : Within L y) :
    2*value (B.logs l j) p (c,x,y) ≤ value (B.logs l j) p (t,x,y) + z := by
  obtain ⟨i,k⟩ := u
  have e : Within L (L+1-t) := ⟨by omega,by omega⟩
  have d := lower (line p B l j x y) i e.1 (by omega : c+c=t+(L+1-t))
  exact d.trans (add_le_add le_rfl (w.upper e v a))

theorem around (w : Ends (B.logs l j) L p (C+ε)) (g : c+c = L+1)
    (nn : 0 ≤ ε) (mid : C ≤ value (B.logs l j) p (c,c,c)) :
    Local (B.logs l j) p C (7*ε) L := by
  intro t x y u v z i k a
  have e : Within L c := ⟨by omega,by omega⟩
  have ht : Within L t := ⟨u,i⟩
  have hx : Within L x := ⟨v,k⟩
  have hy : Within L y := ⟨z,a⟩
  have h := w.upper ht hx hy
  have h₁ := reflected w g ht hx hy
  have h₂ := reflected w g hy e hx
  have h₃ := reflected w g hx e e
  rw [turn (B.rotation l j) e.1 v z] at h₁
  rw [turn (B.rotation l j) e.1 e.1 v] at h₂
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h,nn,mid]

#print axioms around

end YMCS.Marked.FiniteLevel.WindowTest
