import FiveThreshold

/-! A five-value test implies a common pressure fit for every real shape. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ObservationGrid Torus.ShortTrace

variable {F : Box} {D d : ℕ} {x y t : ℝ}

def fitPlane (F : Box) (d : ℕ) : Plane :=
  ⟨log d,0,0,F 1 1 1-log d⟩

lemma Common.step (h : Common F d) (w : Curved F) (a : x ∈ band) (b : y ∈ band) :
    |residual F (fitPlane F d) 3 x y - 3*residual F (fitPlane F d) 1 x y| ≤ 264*delta F := by
  have r := abs_le.mp (h x a y b)
  have q := w.line_bound a b
  unfold residual Plane.eval fitPlane
  dsimp only
  unfold bend at q
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma Common.vertices (h : Common F d) (w : Curved F) :
    let G := residual F (fitPlane F d)
    |G 1 1 1| ≤ 3432*delta F ∧ |G 1 1 3| ≤ 3432*delta F ∧
      |G 1 3 3| ≤ 3432*delta F ∧ |G 3 3 3| ≤ 3432*delta F := by
  let G := residual F (fitPlane F d)
  have c : Curved G := w.residual _
  have z : G 1 1 1 = 0 := by simp [G,residual,Plane.eval,fitPlane]
  have a : |G 1 1 3| ≤ 264*delta F := by
    rw [c.turn b1 b1 b3]
    have u : |G 3 1 1 - 3*G 1 1 1| ≤ _ := h.step w b1 b1
    rwa [z,mul_zero,sub_zero] at u
  have b : |G 1 3 3| ≤ 1056*delta F := by
    rw [c.turn b1 b3 b3]
    have u : |G 3 1 3 - 3*G 1 1 3| ≤ _ := h.step w b1 b3
    exact abs_le.mpr ⟨by linarith [abs_le.mp u,abs_le.mp a],by linarith [abs_le.mp u,abs_le.mp a]⟩
  have v : |G 3 3 3 - 3*G 1 3 3| ≤ _ := h.step w b3 b3
  have e := w.nonneg
  exact ⟨by change |G 1 1 1| ≤ _; rw [z,abs_zero]; positivity,a.trans (by linarith),b.trans (by linarith),
    abs_le.mpr ⟨by linarith [abs_le.mp v,abs_le.mp b],by linarith [abs_le.mp v,abs_le.mp b]⟩⟩

lemma Plane.curved (p : Plane) : Curved p.eval := by
  constructor
  · intro t x y _ _ _
    unfold eval
    ring
  intro x y _ _
  refine ⟨convex_Ioi _,?_⟩
  intro t _ s _ u v _ _ h
  simp only [smul_eq_mul]
  exact le_of_eq (by unfold eval; rw [show v = 1-u by linarith]; ring)

lemma fit_corners (F : Box) :
    (interp F).eval 1 1 1 = F 1 1 1 ∧ (interp F).eval 1 1 3 = F 1 1 3 ∧
    (interp F).eval 1 3 3 = F 1 3 3 ∧ (interp F).eval 3 3 3 = F 3 3 3 := by
  simp only [interp,Plane.eval]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem Common.uniform (h : Common F d) (w : Curved F)
    (a : t ∈ band) (b : x ∈ band) (c : y ∈ band) :
    |F t x y - (log d + (F 1 1 1 - log d)*t*x*y)| ≤ 3440*delta F := by
  let p := fitPlane F d
  have u : Corners (residual F p) (3432*delta F) ∧
      Corners (residual p.eval (interp F)) (3432*delta F) := by
    obtain ⟨i,j,k,l⟩ := h.vertices w
    obtain ⟨r,s,v,z⟩ := fit_corners F
    simp only [Corners,residual,r,s,v,z]
    unfold residual at i j k l
    dsimp only [p]
    exact ⟨⟨(abs_le.mp i).2,(abs_le.mp j).2,(abs_le.mp k).2,(abs_le.mp l).2⟩,
      ⟨by linarith [(abs_le.mp i).1],by linarith [(abs_le.mp j).1],
       by linarith [(abs_le.mp k).1],by linarith [(abs_le.mp l).1]⟩⟩
  have m := (w.residual p).cap u.1 a b c
  have n := (p.curved.residual (interp F)).cap u.2 a b c
  have e := (w.interpolate a b c).2
  have j : p.eval t x y = log d + (F 1 1 1 - log d)*t*x*y := by
    simp [p,fitPlane,Plane.eval]
  rw [← j]
  unfold residual at m n
  exact abs_le.mpr ⟨by linarith only [n,e],by linarith only [m,w.nonneg]⟩

theorem Trace.uniform_fit (w : Trace F) (c : ContinuousOn (onSquare F) square)
    (p : Small F D) : ∃ d : ℕ, 0 < d ∧ d ≤ D ∧
    ∀ t ∈ band, ∀ x ∈ band, ∀ y ∈ band,
      |F t x y - (log d + (F 1 1 1 - log d)*t*x*y)| ≤ 3440*delta F := by
  obtain ⟨d,a,b,h⟩ := w.common c p
  exact ⟨d,a,b,fun _ i _ j _ l => h.uniform w.curved i j l⟩

end YMCS.Five
end
