import LatticePaths
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Abel

/-! Equivalence of the unscaled linear tree problem and the prediction
modulo gradients. The sites can be periodic, and corners need only align
with the length-l segments. The output gradient is fitted on the slice. -/
open Finset
namespace YMCS.TreeQuotient
noncomputable section
variable {X Y I J : Type*} [AddCommGroup X] [AddCommGroup Y]

abbrev Field (X I : Type*) := X → I → ℂ
abbrev Word (I : Type*) := List (I × Bool)

def grad (d : I → X) (φ : X → ℂ) : Field X I := fun x i => φ (x + d i) - φ x

def curl (d : I → X) (u : Field X I) :=
  fun x i j => u x i + u (x + d i) j - u (x + d j) i - u x j

theorem gauge (d : I → X) (u : Field X I) (φ : X → ℂ) :
    curl d (u + grad d φ) = curl d u := by
  funext x i j
  simp only [curl,Pi.add_apply,grad,add_right_comm x (d i) (d j)]
  abel

def signed (d : I → X) (a : I × Bool) := if a.2 then -d a.1 else d a.1

def edge (d : I → X) (u : Field X I) (x : X) (a : I × Bool) :=
  if a.2 then -u (x-d a.1) a.1 else u x a.1

def path (d : I → X) (u : Field X I) (x : X) : Word I → ℂ
  | [] => 0
  | a :: p => edge d u x a + path d u (x+signed d a) p

def offset (d : I → X) (p : Word I) := (p.map (signed d)).sum

lemma difference (d : I → X) (φ : X → ℂ) (x : X) (a : I × Bool) :
    edge d (grad d φ) x a = φ (x+signed d a) - φ x := by
  rcases a with ⟨i,b⟩
  cases b <;> simp [grad,signed,edge,← sub_eq_add_neg]

theorem telescope (d : I → X) (u : Field X I) (φ : X → ℂ) (x : X) (p : Word I) :
    path d (u + grad d φ) x p = path d u x p + (φ (x+offset d p) - φ x) := by
  induction p generalizing x with
  | nil => simp [path,offset]
  | cons a p ih =>
    have t : edge d (u + grad d φ) x a = edge d u x a + edge d (grad d φ) x a := by
      rcases a with ⟨i,b⟩
      cases b <;> simp [edge,add_comm]
    rw [path,path,t,difference,ih]
    simp only [offset,List.map_cons,List.sum_cons,add_assoc]
    abel

def rev (p : Word I) := p.reverse.map fun a => (a.1,!a.2)

lemma concat (d : I → X) (u : Field X I) (x : X) (p q : Word I) :
    path d u x (p++q) = path d u x p + path d u (x + offset d p) q := by
  induction p generalizing x with
  | nil => simp [path,offset]
  | cons a p ih => simp [path,offset,ih,add_assoc]

lemma back (d : I → X) (u : Field X I) (x : X) (p : Word I) :
    path d u (x+offset d p) (rev p) = -path d u x p ∧
    offset d p + offset d (rev p) = 0 := by
  induction p generalizing x with
  | nil => simp [rev,offset,path]
  | cons a p ih =>
    have e : rev (a::p) = rev p ++ [(a.1,!a.2)] := by simp [rev]
    obtain ⟨l,r⟩ := ih (x+signed d a)
    have z : offset d (a::p) = signed d a + offset d p := by simp [offset]
    rw [e,z,← add_assoc,concat,l,add_assoc (x+signed d a),r,add_zero,path,path,path]
    rcases a with ⟨i,b⟩
    cases b <;> simp [signed,edge,offset,← sub_eq_add_neg] at r ⊢ <;> abel_nf <;> exact r

def segment (i : I) (l : ℕ) : Word I := List.replicate l (i,false)

lemma length (d : I → X) (i : I) (l : ℕ) : offset d (segment i l) = l • d i := by
  simp [offset,signed,segment]

/-- The family of out-and-back offsets is shared by all directions.
Weights need only sum to one. For the Wilson step choose the four
uniform signed digits and coordinate-ordered paths. -/
structure Grid (X Y I J : Type*) [AddCommGroup X] [AddCommGroup Y] [Fintype J] where
  d : I → X
  D : I → Y
  l : ℕ
  corner : Y → X
  cell : X → Y
  anchor : ∀ y, cell (corner y) = y
  aligned : ∀ y i, corner (y+D i) = corner y + l • d i
  tree : X → Word I
  root : ∀ y, tree (corner y) = []
  reach : ∀ x, corner (cell x) + offset d (tree x) = x
  walks : J → Word I
  w : J → ℂ
  sum : ∑ j, w j = 1

namespace Grid
variable [Fintype J] (G : Grid X Y I J)

def straight (u : Field X I) : Field Y I := fun y i =>
  ∑ j, G.w j * path G.d u (G.corner y + offset G.d (G.walks j)) (segment i G.l)

def full (u : Field X I) : Field Y I := fun y i =>
  ∑ j, G.w j * path G.d u (G.corner y)
    (G.walks j ++ (segment i G.l ++ rev (G.walks j)))

def leg (u : Field X I) : Y → ℂ :=
  fun y => ∑ j, G.w j * path G.d u (G.corner y) (G.walks j)

lemma detour (u : Field X I) :
    G.full u = G.straight u - grad G.D (G.leg u) := by
  funext y i
  simp only [full,straight,Pi.sub_apply,grad,leg,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [concat,concat,length,add_right_comm,← G.aligned,(back _ _ _ _).1]
  ring

lemma shifted (u : Field X I) (φ : X → ℂ) :
    G.full (u+grad G.d φ) = G.full u + grad G.D (φ ∘ G.corner) := by
  funext y i
  have end_eq (p : Word I) :
      G.corner y + offset G.d (p ++ (segment i G.l ++ rev p)) = G.corner (y+G.D i) := by
    have app (a b : Word I) :
        offset G.d (a ++ b) = offset G.d a + offset G.d b := by simp [offset]
    rw [app,app,length,add_left_comm (offset G.d p),(back _ u (G.corner y) p).2,add_zero,
      G.aligned]
  simp only [full,telescope,end_eq,mul_add,sum_add_distrib,← sum_mul,G.sum,one_mul]
  rfl

def slice (u : Field X I) :=
  ∀ x, path G.d u (G.corner (G.cell x)) (G.tree x) = 0

def correct (u : Field X I) (ψ : Y → ℂ) (x : X) : ℂ :=
  ψ (G.cell x) - path G.d u (G.corner (G.cell x)) (G.tree x)

theorem fit (u : Field X I) (ψ : Y → ℂ) :
    ∃ v, G.slice v ∧ curl G.d v = curl G.d u ∧
      G.full v = G.straight u + grad G.D ψ := by
  let φ := G.correct u (ψ+G.leg u)
  have e : φ ∘ G.corner = ψ + G.leg u := by
    funext y
    simp [φ,correct,G.root,G.anchor,path]
  refine ⟨u + grad G.d φ,?_,gauge _ _ _,?_⟩
  · intro x
    rw [telescope,G.reach]
    simp [φ,correct,G.root,G.anchor,path]
  rw [shifted,e,G.detour]
  funext y i
  simp only [Pi.add_apply,Pi.sub_apply,grad]
  abel

theorem realized (c : X → I → I → ℂ) (p : Field Y I) :
    (∃ v, G.slice v ∧ curl G.d v = c ∧ G.full v = p) ↔
    (∃ u ψ, curl G.d u = c ∧ G.straight u + grad G.D ψ = p) := by
  constructor
  · rintro ⟨v,_,h,rfl⟩
    refine ⟨v,-G.leg v,h,?_⟩
    rw [detour]
    funext y i
    simp only [Pi.add_apply,Pi.sub_apply,grad,Pi.neg_apply]
    abel
  · rintro ⟨u,ψ,rfl,rfl⟩
    exact G.fit u ψ

/-- Cost may be the actual curl metric plus the mismatch with a fixed
output. The selected pair of curl and full prediction is the same
for both minimizations, without any penalty for fitting the gradient. -/
theorem minima (cost : (X → I → I → ℂ) → Field Y I → ℝ)
    (c : X → I → I → ℂ) (p : Field Y I) :
    ((∃ v, G.slice v ∧ curl G.d v = c ∧ G.full v = p) ∧
      ∀ v, G.slice v → cost c p ≤ cost (curl G.d v) (G.full v)) ↔
    ((∃ u ψ, curl G.d u = c ∧ G.straight u + grad G.D ψ = p) ∧
      ∀ u ψ, cost c p ≤ cost (curl G.d u) (G.straight u + grad G.D ψ)) := by
  rw [G.realized]
  refine and_congr_right (fun _ => ⟨?_,?_⟩)
  · intro h u ψ
    obtain ⟨v,s,e,a⟩ := G.fit u ψ
    rw [← e,← a]
    exact h v s
  · intro h v s
    obtain ⟨u,ψ,e,a⟩ := (G.realized (curl G.d v) (G.full v)).mp ⟨v,s,rfl,rfl⟩
    rw [← e,← a]
    exact h u ψ

/-- The constant output can be fitted at zero cost even on a one-cell
period. No inverse at momentum zero is used. -/
theorem harmonic (hl : 0 < G.l) (a : I → ℂ) :
    ∃ v, G.slice v ∧ curl G.d v = 0 ∧ G.full v = fun _ => a := by
  let u : Field X I := fun _ i => a i / G.l
  have h (i : I) (x : X) (l : ℕ) :
      path G.d u x (segment i l) = (l:ℂ)*(a i / G.l) := by
    induction l generalizing x with
    | zero => simp [segment,path]
    | succ l ih =>
      rw [show segment i (l+1) = (i,false) :: segment i l by
        simp [segment,List.replicate_succ],path,ih]
      simp [edge,u,add_mul,add_comm]
  apply (G.realized _ _).mpr
  refine ⟨u,0,?_,?_⟩
  · funext x i j
    simp [curl,u]
  funext y i
  have t : (G.l:ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  simp [straight,h,mul_div_cancel₀ _ t,← sum_mul,G.sum,grad]

end Grid
end
end YMCS.TreeQuotient
