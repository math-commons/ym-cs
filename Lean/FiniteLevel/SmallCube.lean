import SeedLines
/-!
# A bound throughout the integer cube from four corner types and its centre
The exact centre residual is zero with this choice of bulk slope.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox

def Edge (i : ℕ) := i = 1 ∨ i = 3
def Small (i : ℕ) := 1 ≤ i ∧ i ≤ 3

variable {r x y z : ℕ} {F : Logs}

lemma Edge.small (h : Edge x) : Small x := by unfold Edge at h; unfold Small; omega
lemma Small.pos (h : Small x) : 0 < x := h.1

lemma corners (a : Fit F r) (c : CyclicLogs F) (i : Edge x) (j : Edge y) (k : Edge z) :
    errorAt F (x,y,z) ≤ tolerance r := by
  have h (s : Shape3) (v : Boxes s) := (le_abs_self _).trans (a.residual s v)
  have l := h little (.inl rfl)
  have p := h triple (.inr (.inr (.inl rfl)))
  have q := h sheet (.inr (.inr (.inr (.inl rfl))))
  have t := h cube (.inr (.inr (.inr (.inr rfl))))
  rcases i with rfl|rfl <;> rcases j with rfl|rfl <;> rcases k with rfl|rfl
  · exact l
  · exact p
  · rw [error_turn c (by decide) (by decide) (by decide)]
    exact p
  · exact q
  · rw [error_turn c (by decide) (by decide) (by decide),
      error_turn c (by decide) (by decide) (by decide)]
    exact p
  · rw [error_turn c (by decide) (by decide) (by decide),
      error_turn c (by decide) (by decide) (by decide)]
    exact q
  · rw [error_turn c (by decide) (by decide) (by decide)]
    exact q
  · exact t

lemma fill (a : PowerLines F) (i : Small x) (j : Small y) (k : Small z)
    (e : ∀ n, Edge n → errorAt F (n,y,z) ≤ tolerance r) :
    errorAt F (x,y,z) ≤ tolerance r := by
  by_cases t : x = 2
  · subst x
    linarith only [error_mid a j.pos k.pos,e 1 (.inl rfl),e 3 (.inr rfl)]
  apply e
  unfold Small at i
  unfold Edge
  omega

theorem upper (a : Fit F r) (c : CyclicLogs F) (b : PowerLines F)
    (i : Small x) (j : Small y) (k : Small z) :
    errorAt F (x,y,z) ≤ tolerance r := by
  apply fill b i j k
  intro n v
  rw [error_turn c v.small.pos j.pos k.pos]
  apply fill b k v.small j
  intro m w
  rw [error_turn c w.small.pos v.small.pos j.pos]
  apply fill b j w.small v.small
  exact fun d h => corners a c h w v

lemma twoSmall : Small 2 := ⟨by decide,by decide⟩

lemma below (a : Fit F r) (c : CyclicLogs F) (b : PowerLines F)
    (i : Small x) (j : Small y) (k : Small z) :
    2 * errorAt F (2,y,z) - tolerance r ≤ errorAt F (x,y,z) := by
  have h := error_mid b j.pos k.pos
  unfold Small at i
  obtain ⟨p,q⟩ := i
  interval_cases x
  · linarith only [h,upper a c b (x:=3) (by unfold Small; omega) j k]
  · linarith only [upper a c b twoSmall j k]
  · linarith only [h,upper a c b (x:=1) (by unfold Small; omega) j k]

theorem first_box (a : Fit F r) (c : CyclicLogs F) (b : PowerLines F)
    (i : Small x) (j : Small y) (k : Small z) :
    -7 * tolerance r ≤ errorAt F (x,y,z) ∧ errorAt F (x,y,z) ≤ tolerance r := by
  have h := below a c b i j k
  have u := below a c b k twoSmall j
  have v := below a c b j twoSmall twoSmall
  rw [error_turn c two_pos j.pos k.pos] at h
  rw [error_turn c two_pos two_pos j.pos] at u
  have q : errorAt F (2,2,2) = 0 := by
    norm_num [errorAt,bulk,vol,big,offset]; ring
  exact ⟨by linarith only [h,u,v,q],upper a c b i j k⟩

#print axioms corners
#print axioms fill
#print axioms upper
#print axioms below
#print axioms first_box

end FiveBox
end YMCS.Marked.FiniteLevel
