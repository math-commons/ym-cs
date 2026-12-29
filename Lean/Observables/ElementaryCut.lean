import ElementaryFixed

/-!
# Isolating one earliest insertion as a reflected one-point word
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
variable {Q : Period → Period → Prop} {i₀ : Fin (n+1)} {P₀ : Plan (n+1)}
variable {V₀ W₀ : Locations (n+1)} {s₀ : ℝ}

def First (V : Locations m) (i : Fin m) (k : Axis) := ∀ j, j ≠ i → V i k < V j k

def Others (V W : Locations m) (i : Fin m) := ∀ j, j ≠ i → V j = W j

def Isolated (V : Locations m) (i : Fin m) (s : ℝ) :=
  V i 2 < s ∧ ∀ j, j ≠ i → s < V j 2

lemma middle (a : First V i 2) (b : First W i 2) (e : Others V W i) :
    ∃ s, Isolated V i s ∧ Isolated W i s := by
  let r := max (V i 2) (W i 2)
  have y : ∀ᶠ s in 𝓝[>] r, ∀ j, j ≠ i → s < V j 2 := by
    refine eventually_all.mpr fun j => ?_
    by_cases u : j = i
    · exact Eventually.of_forall fun _ h => (h u).elim
    have z : r < V j 2 := max_lt (a j u) (by rw [e j u];exact b j u)
    exact ((gt_mem_nhds z : ∀ᶠ s in 𝓝 r, s < V j 2).filter_mono nhdsWithin_le_nhds).mono
      fun _ o _ => o
  obtain ⟨s,p,q⟩ := (y.and self_mem_nhdsWithin).exists
  have t := max_lt_iff.mp (show r < s from q)
  exact ⟨s,⟨t.1,p⟩,t.2,fun j u => by rw [← e j u];exact p j u⟩

def swapEnd (i : Fin (n+1)) := Equiv.swap (Fin.last n) i

lemma swap_last (i : Fin (n+1)) (j : Fin 1) : swapEnd i (Fin.natAdd n j) = i := by
  rw [show Fin.natAdd n j = Fin.last n by rw [Subsingleton.elim j (Fin.last 0)];rfl]
  exact Equiv.swap_apply_left _ _

def prior (i : Fin (n+1)) (j : Fin n) := swapEnd i (Fin.castAdd 1 j)

lemma prior_ne (i : Fin (n+1)) (j : Fin n) : prior i j ≠ i := by
  intro e
  have a := (swapEnd i).injective (e.trans (swap_last i 0).symm)
  exact Fin.castSucc_ne_last j a

def remaining (P : Plan (n+1)) (i : Fin (n+1)) (s : ℝ) : Plan n :=
  ⟨P.labels ∘ prior i,fun j => P.pos (prior i j) + clock (-s)⟩

def mirrorAt (s : ℝ) (u : Period) := negateTime (u + clock (-s))

lemma mirror_pos (h : u 2 < s₀) : 0 < mirrorAt s₀ u 2 := by
  simp only [mirrorAt,negateTime,if_true,Pi.add_apply,clock_two]
  linarith

lemma remaining_upper (a : Function.Injective P₀.pos) (h : Isolated P₀.pos i₀ s₀) :
    Upper (remaining P₀ i₀ s₀) := by
  constructor
  · intro j k e
    have y := (swapEnd i₀).injective (a (add_right_cancel e))
    exact Fin.ext (congrArg (@Fin.val (n+1)) y)
  intro j
  change 0 < P₀.pos (prior i₀ j) 2 + clock (-s₀) 2
  rw [clock_two]
  linarith [h.2 _ (prior_ne i₀ j)]

#print axioms middle
#print axioms swap_last
#print axioms prior_ne
#print axioms mirror_pos
#print axioms remaining_upper

end YMCS.Marked.InfiniteBox.Elementary
