import StripTwin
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

def Reads (W : Laws N) (X : Laws M) (f : Test M) (g : Test N) :=
  f.pure X = g.pure W ∧ f.doubled X = g.doubled W ∧ f.signed X = g.signed W

lemma Reads.next (Q : Cut l M) (hs : 0 ≤ s) (d : Reads W I (Test.back Q hs f) g) :
    Reads W (I.out Q hs) f g :=
  ⟨(Test.empty Q f hs I).trans d.1,(Test.pair Q f hs I).trans d.2.1,
    (Test.complex Q f hs I).trans d.2.2⟩

lemma backwards_radius {m : ℕ} (hl : 2 ≤ l.val) (h : n+26 ≤ m) :
    l.val*n + 13*l.val + 26 ≤ l.val*m := by
  have a := Nat.mul_le_mul_left l.val h
  rw [Nat.mul_add] at a
  omega

lemma enough {m : ℕ} (h : n+26 ≤ m) (t : Tall (2*m) M) : Tall (2*n+1) M :=
  fun i => le_trans (by omega : 2*n+1 ≤ 2*m) (t i)

lemma expand_room {m : ℕ} (l : ℕ+) (t : Tall (2*m) M) : Tall (2*(l.val*m)) (fine l M) := by
  intro i
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left l.val (t i)

variable {m a : ℕ}

theorem pull (hl : 2 ≤ l.val)
    (h : ForwardHistory l τ r ρ k n B W X Y)
    (h' : ForwardHistory l τ r ρ k n B W' X' Y')
    (t : Tall (2*m) M) (t' : Tall (2*m) M') (p : a+26 ≤ m)
    {x' : Site M'} {f' : Test M'} (q : Twin x x' a f f') :
    ∃ (u : Site N) (v : Site N') (g : Test N) (g' : Test N'),
      Twin u v (l.val^n*m) g g' ∧ Reads W X f g ∧ Reads W' X' f' g' ∧
      (∀ i, (u i).val = l.val^n*(x i).val) ∧
      (∀ i, (v i).val = l.val^n*(x' i).val) := by
  induction h generalizing m a M' N' with
  | bare =>
    cases h' with
    | bare =>
      simp only [pow_zero,one_mul]
      exact ⟨_,_,_,_,q.enlarge (by omega),⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,
        fun _ => rfl,fun _ => rfl⟩
  | @next n N M B s W I J prev Q hs e _ ih =>
    cases h' with
    | @next _ _ M' _ s' _ _ _ prev' Q' hs' e' _ =>
      have w : s' = s := e'.trans e.symm
      clear e'
      subst s'
      obtain ⟨u,v,g,g',j,o,o',b,b'⟩ := ih prev' (expand_room l t) (expand_room l t')
        (backwards_radius hl p) (q.back l hs (enough p t) (enough p t'))
      simp only [pow_succ,mul_assoc]
      refine ⟨u,v,g,g',j,o.next _ hs,o'.next _ hs,?_,?_⟩
      · intro i
        rw [b,start_val]
      · intro i
        rw [b',start_val]

end Coupling

end
end YMCS.Torus.Vacuum.Forest
