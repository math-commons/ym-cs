import StripBound
/-!
# Only a controlled fraction of the translations intersect the short strip
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.FiniteLevel.Flow.Strips
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S R : Type} [Fintype I] [Fintype J] [Fintype S] [Fintype R]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}
open FiveBox FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
open Physical
variable {C D c δ : ℝ}

def earlier (t : Date N) (F : Layer N 2) : Layer N 2 where
  atSite := F.atSite + move N (-t)
  fn U := F.fn (Rigid.slide (move N (-t)) U)
  cont := F.cont.comp (continuous_pi fun _ => continuous_apply _)
  bound _ := F.bound _
  depends U V h := by
    apply F.depends
    intro x i v z
    exact h (x+move N (-t)) i (by rw [Pi.add_apply,Pi.add_apply,v]) z

def translate (t : Date N) (L : History N) := L.map (earlier t)

lemma arrived (t : Date N) (L : History N) (U : Torus.Field N) :
    Layer.eval (translate t L) (Rigid.slide (move N t) U) = Layer.eval L U := by
  have h : Rigid.slide (move N (-t)) (Rigid.slide (move N t) U) = U := by
    funext e
    change U (e.1+move N (-t)+move N t,e.2) = U e
    have y : move N (-t) = -move N t := by
      funext i
      by_cases a : i = 2
      · subst i; simp [move]
      simp [move,a]
    rw [y,add_assoc,neg_add_cancel,add_zero]
  induction L with
  | nil => rfl
  | cons F L ih =>
    change F.fn (Rigid.slide (move N (-t)) (Rigid.slide (move N t) U)) *
      Layer.eval (translate t L) (Rigid.slide (move N t) U) = _
    rw [h,ih]
    rfl

def dates (L : History N) : Finset (Date N) :=
  (L.map fun F => F.atSite 2).toFinset

def collisions (r : ℕ) (L : History N) : Finset (Date N) :=
  (dates L).biUnion fun x => (range (r+1)).image fun j : ℕ => x-(j:Date N)

lemma count_bad (r : ℕ) (L : History N) :
    (collisions r L).card ≤ (dates L).card * (r+1) := by
  refine card_biUnion_le.trans ?_
  have h (x : Date N) : ((range (r+1)).image fun j : ℕ => x-(j:Date N)).card ≤ r+1 :=
    card_image_le.trans_eq (card_range _)
  exact (sum_le_sum (fun x _ => h x)).trans_eq (by simp)

theorem clear {t : Date N} {L : History N} (p : t ∉ collisions r L) :
    behind r (translate t L) := by
  intro F u
  obtain ⟨G,h,rfl⟩ := List.mem_map.mp u
  have q : (earlier t G).atSite 2 = G.atSite 2 - t := by
    simp [earlier,move,sub_eq_add_neg]
  rw [q]
  by_contra! y
  apply p
  refine mem_biUnion.mpr ⟨G.atSite 2,?_,mem_image.mpr
    ⟨(G.atSite 2 - t).val,mem_range.mpr y,?_⟩⟩
  · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨G,h,rfl⟩)
  rw [ZMod.natCast_zmod_val,sub_sub_cancel]

#print axioms arrived
#print axioms count_bad
#print axioms clear

end YMCS.Marked.FiniteLevel.Flow.Strips
