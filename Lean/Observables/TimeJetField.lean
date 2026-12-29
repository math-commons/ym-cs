import TimeJetRules

/-!
# Products and reciprocals of convergent difference arrays
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical
namespace YMCS.Marked.Stress.Time
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
open Torus.Bridge.Chart Real
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {t x y z u v a b : ℝ} {n m j r : ℕ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}
variable {A C : ι → ℝ} {N M J K : ι → ℕ} {Q : ι → Mesh 1}
variable {F G X : ℕ → ℝ} {B D Y : ι → ℕ → ℝ}

lemma constant (a : Tendsto C l (𝓝 x)) (A : ι → ℝ) (r : ℕ) :
    Jets A l r (fun i _ => C i) (fun _ => x) := by
  induction r generalizing C x with
  | zero => exact fun _ _ _ _ => a
  | succ r ih =>
    refine ⟨fun _ _ _ _ => a,fun _ _ => differentiableAt_const _,
      (ih (tendsto_const_nhds (x:=(0:ℝ)))).replace ?_ ?_⟩
    · intro i n; simp [delta,down]
    intro t _; simp [negD]

lemma Jets.mul (h : Jets A l r B f) (e : Jets A l r D g) (p : Fine A l) :
    Jets A l r (fun i n => B i n * D i n) (fun t => f t * g t) := by
  induction r generalizing B f D g with
  | zero => exact fun t b N u => (h.zero t b N u).mul (e.zero t b N u)
  | succ r ih =>
    refine ⟨fun t b N u => (h.zero t b N u).mul (e.zero t b N u),
      fun t b => (h.2.1 t b).mul (e.2.1 t b),?_⟩
    apply ((ih h.2.2 e.trim).add (ih (h.trim.ahead p) e.2.2)).replace
    · intro i n
      simp only [delta,down,Time.ahead]
      ring
    intro t b
    simp only [negD,deriv_fun_mul (h.2.1 t b) (e.2.1 t b)]
    ring

lemma Jets.inv (h : Jets A l r B f) (p : Fine A l) (a : ∀ i n, B i n ≠ 0)
    (b : ∀ t, 0 < t → f t ≠ 0) :
    Jets A l r (fun i n => (B i n)⁻¹) (fun t => (f t)⁻¹) := by
  induction r with
  | zero => exact fun t y N u => (h.zero t y N u).inv₀ (b t y)
  | succ r ih =>
    refine ⟨fun t y N u => (h.zero t y N u).inv₀ (b t y),
      fun t y => (h.2.1 t y).inv (b t y),?_⟩
    have w := ih h.trim
    have z := constant (l:=l) (tendsto_const_nhds (x:=(-1:ℝ))) A r
    apply ((((z.mul h.2.2 p).mul w p).mul (w.ahead p) p)).replace
    · intro i n
      simp only [delta,down,Time.ahead]
      have c := p.1 i
      have q := a i n
      have d := a i (n+1)
      field_simp
      ring
    intro t y
    simp only [negD,deriv_fun_inv'' (h.2.1 t y) (b t y)]
    ring

#print axioms constant
#print axioms Jets.mul
#print axioms Jets.inv

end YMCS.Marked.Stress.Time
