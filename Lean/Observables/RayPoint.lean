import ElementarySequence

/-!
# Two transverse directions and the signed singleton overlap
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Elementary
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {p₀ : Label} {u v b₀ d₀ : Period} {i j : Fin m}
variable {V W : Locations m} {z₁ z₂ : ℝ} {t₀ t₁ : ℝ≥0} {k : Axis}
variable {p₁ : Label} {X₀ Y₀ τ R₀ : ℝ} {α : ℝ≥0}
variable {b₁ b₂ : Bool} {x₁ x₂ t₂ t₃ t₄ : ℝ}

def seat (b : Bool) (x t : ℝ) : Period := if b then ![0,2*x,t] else ![2*x,0,t]

lemma seat_time (b : Bool) (x t : ℝ) : seat b x t 2 = t := by cases b <;> rfl

lemma seat_zero (b : Bool) (t : ℝ) : seat b 0 t = clock t := by
  funext k
  cases b <;> fin_cases k <;> simp [seat,clock]

def seated (p : Label) (b : Bool) (x : ℝ) {t : ℝ} (h : 0 < t) :=
  point p (seat b x t) (by rwa [seat_time])

def facing (p : Label) (b : Bool) (x t : ℝ) :=
  pair (atom p (seat b x t)) (atom p (clock t))

def overlap (l : ℕ) (p : Label) (b : Bool) (x t : ℝ) :=
  (parity 2 p * plane l (facing p b x t)).re

def ray (l : ℕ) (p : Label) (t : ℝ) := ‖plane l (upright p t)‖

lemma ray_eq (g : Theory l A φ) (p : Label) (b : Bool) (x : ℝ) (h : 0 < t₂) :
    ray l p t₂ = ‖φ (seated p b x h)‖^2 := by
  have a : 0 < seat b x t₂ 2 := by rwa [seat_time]
  have u : 0 < clock t₂ 2 := by rwa [clock_two]
  have q := same_height l p a u (by rw [seat_time,clock_two]) 0
  simp only [response,Nat.cast_zero,← g.products.inner,← g.shifts.2,A.start,
    inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,
    Complex.ofReal_re] at q
  unfold seated
  rw [q,norm_point g]
  rfl

lemma seat_translate (b : Bool) (x y t : ℝ) :
    seat b x t = seat b (x-y) t + seat b y 0 := by
  funext k
  cases b <;> fin_cases k <;> simp [seat] <;> ring

lemma overlap_eq (g : Theory l A φ) (p : Label) (b : Bool) (x y : ℝ) (h : 0 < t₂) :
    overlap l p b (x-y) t₂ =
      (⟪φ (seated p b y h),φ (seated p b x h)⟫_ℂ).re := by
  have w : clock t₂ + seat b y 0 = seat b y t₂ := by
    rw [← seat_zero b]
    simpa only [sub_self] using (seat_translate b y y t₂).symm
  have a : 0 < seat b (x-y) t₂ 2 := by rwa [seat_time]
  have c : 0 < clock t₂ 2 := by rwa [clock_two]
  have e := transverse_kernel l p a c (b₀:=seat b y 0)
    (by rwa [← seat_translate,seat_time]) (by rwa [w,seat_time]) (seat_time _ _ _)
  simp only [← seat_translate,w] at e
  rw [seated,seated,g.products.inner,← e]
  have z : InfiniteBox.sign (atom p (clock t₂)) = parity 2 p := by
    simp [InfiniteBox.sign,atom]
  change _ = (InfiniteBox.sign (atom p (clock t₂)) * plane l (facing p b (x-y) t₂)).re
  rw [z]
  rfl

#print axioms seat_time
#print axioms seat_zero
#print axioms ray_eq
#print axioms seat_translate
#print axioms overlap_eq

end YMCS.Marked.InfiniteBox.Elementary
