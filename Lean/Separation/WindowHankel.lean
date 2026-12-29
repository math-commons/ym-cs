import LoopTimeBarForm
import LoopTimeLipschitz
/-! Both parities of reflection for translated observables of nonzero width. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Time.Separation
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked

variable {N : Shape} {β : ℝ} {l r n : ℕ} {R h : ℤ} {ι : Type}
    {K : ℤ → ι → ι → ℂ}


def Hankel (R : ℤ) (K : ℤ → ι → ι → ℂ) : Prop :=
  ∀ {α : Type} [Fintype α] (i : α → ι) (x : α → ℤ), (∀ a, |x a| ≤ R) →
    ∀ d : ℤ, d = 0 ∨ d = 1 →
      LinkRP.formPositive (fun a b => K (x a+x b+d) (i a) (i b))

structure Supported (β : ℝ) (l : ℕ) (e : (N 2).val = endIndex n + 1)
    (u : (N 2).val = r+1+r+1) (R : ℤ)
    (F : ι → ℤ → Field N → ℂ) (K : ℤ → ι → ι → ℂ) : Prop where
  cont : ∀ i x, |x| ≤ R → Continuous (F i x)
  near : ∀ i x, |x| ≤ R → NearSide (origin e) (F i x)
  patch : ∀ i x, |x| ≤ R → ∀ U, F i x (LinkRP.fill (Plane.early u U)) = F i x U
  site : ∀ i j x y, |x| ≤ R → |y| ≤ R → K (x+y+0) i j =
    expectation β l (fun U => conj (F j y ((origin e).mirror U)) * F i x U)
  link : ∀ i j x y, |x| ≤ R → |y| ≤ R → K (x+y+1) i j =
    expectation β l (fun U => F i x U * conj (F j y (LinkRP.reflectField U)))

lemma reflection_cont : Continuous (LinkRP.reflectField (N:=N)) := by
  apply continuous_pi
  rintro ⟨x,i⟩
  by_cases a : i = 2
  · subst i
    simp only [LinkRP.time]
    exact (continuous_apply _).inv
  simp only [LinkRP.space _ _ a]
  exact continuous_apply _

theorem Supported.hankel {e : (N 2).val = endIndex n + 1}
    {u : (N 2).val = r+1+r+1} {F : ι → ℤ → Field N → ℂ}
    (p : Supported β l e u R F K) (a : EvenBox N) (b : 1 ≤ β) :
    Hankel R K := by
  intro α _ i x q d s
  have c := fun j => p.cont (i j) (x j) (q j)
  rcases s with rfl|rfl
  · have v := Bar.plain (l:=l) (origin e) a b (fun j => F (i j) (x j)) c
      (fun j => p.near (i j) (x j) (q j))
    simpa only [fun i₁ j => p.site (i i₁) (i j) (x i₁) (x j) (q i₁) (q j)] using v
  have v := LinkRP.link_form u (zero_le_one.trans b) l (fun j => F (i j) (x j))
    (fun j U => conj (F (i j) (x j) (LinkRP.reflectField U))) c
    (fun j => Complex.continuous_conj.comp ((c j).comp reflection_cont))
    (fun j => p.patch (i j) (x j) (q j)) (fun _ _ => rfl)
  simpa only [fun i₁ j => p.link (i i₁) (i j) (x i₁) (x j) (q i₁) (q j)] using v

#print axioms Supported.hankel

end YMCS.Torus.WilsonLoop.Time.Separation

