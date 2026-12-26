module

public import Std

@[expose] public section
section -- Counts
namespace Dicyclic.Counts
private def total {X : Type} (xs : List X) (f : X → Nat) := (xs.map f).sum
structure Domain (X : Type) where
  items : List X
  distinct : items.Nodup
  complete : ∀ x : X, x ∈ items
namespace Domain
variable {X Y : Type}
def sum (A : Domain X) (f : X → Nat) := (A.items.map f).sum
def count [DecidableEq Y] (A : Domain X) (t : X → Y) (p : X → Bool) (y : Y) := A.sum (fun x => if t x = y ∧ p x = true then 1 else 0)
end Domain
namespace Domain
open Lean.Grind
variable {X Y Z : Type}
def card (A : Domain X) := A.sum fun _ => 1
variable [IntModule X] [IntModule Y] [DecidableEq X] [DecidableEq Y]
end Domain
structure Model (S T : Type) [DecidableEq T] where
  points : Domain S
  shapes : Domain T
  tag : S → T
  rep : T → S
  rep_tag : ∀ t, tag (rep t) = t
  below : S → S → Bool
  top : S
  below_top : ∀ x, below x top = true
  refl : ∀ x, below x x = true
  join : S → S → S
  join_le : ∀ u v x, below (join u v) x = true ↔ below u x = true ∧ below v x = true
  order : T → Nat
  strict : ∀ x y, below x y = true → x ≠ y → order (tag x) < order (tag y)
  homogeneous : ∀ x y, tag x = tag y → ∀ t,
    points.count tag (fun u => below u x) t = points.count tag (fun u => below u y) t
  index : T → Nat
  positive : ∀ t, 0 < index t
  divides : ∀ x y, below x y = true → index (tag y) ∣ index (tag x)
namespace Model
variable {S T : Type} [DecidableEq T] (M : Model S T)
def n (a b : T) := M.points.count M.tag (fun u => M.below u (M.rep a)) b
def wt (u : S) := M.index (M.tag u)
variable [DecidableEq S]
def fiber (f : S → S → Nat) (d : S) := M.points.sum fun u => M.points.sum fun v => if M.join u v = d then f u v else 0
def mass (d : S) := M.fiber (fun u v => M.wt u * M.wt v) d
def F (t : T) := M.mass (M.rep t)
def properSum (t : T) := M.shapes.sum (fun b => M.n t b * (if M.order b < M.order t then M.F b else 0))
def allPairs (t : T) := (M.shapes.sum fun b => M.n t b * M.index b) ^ 2
def above (d : S) := M.points.sum fun e => if M.below d e = true ∧ M.order (M.tag e) = 2 * M.order (M.tag d) then 1 else 0
def chainFactor (t : T) := M.n (M.tag M.top) t + M.shapes.sum (fun b => M.n (M.tag M.top) b * (if M.order b = 2 * M.order t then M.n b t else 0))
def scale (u v : S) := M.wt u * M.wt v / M.wt (M.join u v)
end Model
namespace Model
open Lean.Grind
variable {S T : Type} [DecidableEq T] (M : Model S T) (Q : S → Type)
    [∀ d, IntModule (Q d)] [∀ d, DecidableEq (Q d)]
def doubleZero {X : Type} [IntModule X] [DecidableEq X] (x : X) : Nat := if x + x = 0 then 1 else 0
def invElt {X : Type} [IntModule X] (x : X) : Prop := x + x = 0 ∧ x ≠ 0
def covers (d e : S) : Prop := M.below d e = true ∧ M.order (M.tag e) = 2 * M.order (M.tag d)
instance {X : Type} [IntModule X] [DecidableEq X] (x : X) : Decidable (invElt x) := by
  unfold invElt
  infer_instance
instance (d e : S) : Decidable (M.covers d e) := by
  unfold covers
  infer_instance
structure Quotients where
  space : ∀ d, Domain (Q d)
  cardinality : ∀ d, (space d).card = M.wt d
  project : ∀ u d, M.below u d = true → Q u → Q d
  additive : ∀ u d h x y, project u d h (x + y) = project u d h x + project u d h y
  onto : ∀ u d h t, ∃ x, project u d h x = t
  link : ∀ d, Q d → S → Prop
  link_dec : ∀ d x e, Decidable (link d x e)
  link_range : ∀ d x e, link d x e → invElt x ∧ M.covers d e
  link_up : ∀ d x, invElt x → ∃ e, ∀ f, link d x f ↔ e = f
  link_down : ∀ d e, M.covers d e → ∃ x, ∀ y, link d y e ↔ x = y
variable {M Q} (L : M.Quotients Q)
def Quotients.good (u v : S) : Nat := (L.space u).sum fun x => (L.space v).sum fun y => doubleZero (L.project u (M.join u v) ((M.join_le _ _ _).mp (M.refl _)).1 x - L.project v (M.join u v) ((M.join_le _ _ _).mp (M.refl _)).2 y)
variable [DecidableEq S]
end Model
end Dicyclic.Counts
end
section -- Groups
namespace Dicyclic.Inversion
open Lean.Grind
variable {A : Type} [IntModule A]
def mul (z : A) : A × Bool → A × Bool → A × Bool
  | (a, false), (b, i) => (a + b, i)
  | (a, true), (b, false) => (a - b, true)
  | (a, true), (b, true) => (a - b + z, false)
def inv (z : A) : A × Bool → A × Bool
  | (a, false) => (-a, false)
  | (a, true) => (a + z, true)
variable {z : A}
structure Sub (z : A) (H : A × Bool → Prop) : Prop where
  one : H (0, false)
  mul_mem : ∀ {a b}, H a → H b → H (mul z a b)
  inv_mem : ∀ {a}, H a → H (inv z a)
structure Base (U : A → Prop) : Prop where
  zero : U 0
  plus : ∀ {a b}, U a → U b → U (a + b)
  neg : ∀ {a}, U a → U (-a)
variable {U V : A → Prop} {H K : A × Bool → Prop} {x y : A}
theorem Base.minus (hU : Base U) {a b} (ha : U a) (hb : U b) : U (a - b) := by sorry
def trace (H : A × Bool → Prop) (a : A) : Prop := H (a, false)
def inner (U : A → Prop) : A × Bool → Prop
  | (a, false) => U a
  | (_, true) => False
def outer (U : A → Prop) (x : A) : A × Bool → Prop
  | (a, false) => U a
  | (a, true) => U (a - x)
theorem inner_sub (z : A) (hU : Base U) : Sub z (inner U) := by sorry
def SetProd (z : A) (H K : A × Bool → Prop) (g : A × Bool) : Prop := ∃ a b, H a ∧ K b ∧ mul z a b = g
def Permutes (z : A) (H K : A × Bool → Prop) : Prop := ∀ g, SetProd z H K g ↔ SetProd z K H g
def SumMem (U V : A → Prop) (d : A) : Prop := ∃ u v, U u ∧ V v ∧ u + v = d
def generated (z : A) (g w : A × Bool) : Prop := ∀ L, Sub z L → L g → L w
def Cyclic (z : A) (H : A × Bool → Prop) : Prop := ∃ g, H = generated z g
def squareSpan (z a : A) : Prop := a = 0 ∨ a = z
theorem squareSpan_base (hz : z + z = 0) : Base (squareSpan z) := by sorry
structure Projection (z : A) (B : Type) [IntModule B] where
  map : A → B
  surj : ∀ b, ∃ a, map a = b
  plus : ∀ a a', map (a + a') = map a + map a'
  kernel : ∀ a, map a = 0 ↔ squareSpan z a
namespace Projection
variable {B : Type} [IntModule B] (p : Projection z B)
variable {S T : B → Prop}
theorem map_zero : p.map 0 = 0 := by sorry
theorem map_neg (a : A) : p.map (-a) = -p.map a := by sorry
def pre (S : B → Prop) (a : A) : Prop := S (p.map a)
def image (U : A → Prop) (b : B) : Prop := ∃ a, U a ∧ p.map a = b
theorem pre_base (hS : Base S) : Base (p.pre S) := by sorry
theorem image_base (hU : Base U) : Base (p.image U) := by sorry
def label (S : B → Prop) (b : B) : A × Bool → Prop
  | (a, false) => S (p.map a)
  | (a, true) => S (p.map a - b)
theorem label_eq_iff (hS : Base S) (b c : B) : p.label S b = p.label T c ↔ S = T ∧ S (b - c) := by sorry
def point (b : B) : A × Bool → Prop := p.label (fun t => t = 0) b
end Projection
namespace Base
theorem int_mem (hU : Base U) (n : Int) (hx : U x) : U (n • x) := by sorry
def congruence (hU : Base U) : Setoid A where
  r a b := U (a - b)
  iseqv := by
    constructor
    · intro a
      rw [AddCommGroup.sub_self]
      exact hU.zero
    · intro a b hab
      rw [← AddCommGroup.neg_sub]
      exact hU.neg hab
    · intro a b c hab hbc
      rw [show a - c = (a - b) + (b - c) by grind -abstractProof]
      exact hU.plus hab hbc
def Factor (hU : Base U) := Quotient hU.congruence
def coset (hU : Base U) (a : A) : hU.Factor := Quotient.mk hU.congruence a
def scale (hU : Base U) (n : Int) : hU.Factor → hU.Factor :=
  Quotient.lift (s := hU.congruence) (fun a => hU.coset (n • a)) (by
    intro a b h
    apply Quotient.sound (s := hU.congruence)
    change U (n • a - n • b)
    rw [← IntModule.zsmul_sub]
    exact hU.int_mem n h)
instance factorModule (hU : Base U) : IntModule hU.Factor where
  zero := hU.coset 0
  add := Quotient.lift₂ (s₁ := hU.congruence) (s₂ := hU.congruence)
    (fun a b => hU.coset (a + b)) (by
      intro a b a' b' ha hb
      apply Quotient.sound (s := hU.congruence)
      change U (a + b - (a' + b'))
      rw [show a + b - (a' + b') = (a - a') + (b - b') by grind -abstractProof]
      exact hU.plus ha hb)
  neg := Quotient.lift (s := hU.congruence) (fun a => hU.coset (-a)) (by
    intro a b h
    apply Quotient.sound (s := hU.congruence)
    change U (-a - -b)
    rw [show -a - -b = -(a - b) by grind -abstractProof]
    exact hU.neg h)
  sub := Quotient.lift₂ (s₁ := hU.congruence) (s₂ := hU.congruence)
    (fun a b => hU.coset (a - b)) (by
      intro a b a' b' ha hb
      apply Quotient.sound (s := hU.congruence)
      change U (a - b - (a' - b'))
      rw [show a - b - (a' - b') = (a - a') - (b - b') by grind -abstractProof]
      exact hU.minus ha hb)
  zsmul := ⟨hU.scale⟩
  nsmul := ⟨fun n => hU.scale n⟩
  add_zero a := Quotient.inductionOn a (fun x => congrArg hU.coset (AddCommMonoid.add_zero x))
  add_comm a b := Quotient.inductionOn₂ a b
    (fun x y => congrArg hU.coset (AddCommMonoid.add_comm x y))
  add_assoc a b c := Quotient.inductionOn₃ a b c
    (fun x y t => congrArg hU.coset (AddCommMonoid.add_assoc x y t))
  neg_add_cancel a := Quotient.inductionOn a
    (fun x => congrArg hU.coset (AddCommGroup.neg_add_cancel x))
  sub_eq_add_neg a b := Quotient.inductionOn₂ a b
    (fun x y => congrArg hU.coset (AddCommGroup.sub_eq_add_neg x y))
  zero_zsmul a := Quotient.inductionOn a (fun x => congrArg hU.coset (IntModule.zero_zsmul x))
  one_zsmul a := Quotient.inductionOn a (fun x => congrArg hU.coset (IntModule.one_zsmul x))
  add_zsmul n m a := Quotient.inductionOn a
    (fun x => congrArg hU.coset (IntModule.add_zsmul n m x))
  zsmul_natCast_eq_nsmul _ _ := rfl
theorem coset_eq_iff (hU : Base U) (a b : A) : hU.coset a = hU.coset b ↔ U (a - b) := by sorry
end Base
def canonical (hz : z + z = 0) : Projection z (squareSpan_base hz).Factor where
  map := (squareSpan_base hz).coset
  surj b := Quotient.inductionOn b (fun a => ⟨a, rfl⟩)
  plus _ _ := rfl
  kernel a := by
    change (squareSpan_base hz).coset a = (squareSpan_base hz).coset 0 ↔ squareSpan z a
    rw [Base.coset_eq_iff, show a - 0 = a by grind -abstractProof]
namespace Base
theorem join (hU : Base U) (hV : Base V) : Base (SumMem U V) := by sorry
theorem left_in (hV : Base V) (a : A) (ha : U a) : SumMem U V a := by sorry
theorem right_in (hU : Base U) (a : A) (ha : V a) : SumMem U V a := by sorry
theorem join_le_iff {D : A → Prop} (hU : Base U) (hV : Base V) (hD : Base D) : (∀ a, SumMem U V a → D a) ↔ (∀ a, U a → D a) ∧ (∀ a, V a → D a) := by sorry
def project (hU : Base U) (hV : Base V) (le : ∀ a, U a → V a) : hU.Factor → hV.Factor := Quotient.lift (s := hU.congruence) hV.coset (fun a b h => (hV.coset_eq_iff a b).mpr (le _ h))
theorem project_add (hU : Base U) (hV : Base V) (le : ∀ a, U a → V a) (q r : hU.Factor) : hU.project hV le (q + r) = hU.project hV le q + hU.project hV le r := by sorry
theorem project_onto (hU : Base U) (hV : Base V) (le : ∀ a, U a → V a) (t : hV.Factor) : ∃ q, hU.project hV le q = t := by sorry
end Base
namespace Projection
variable {B : Type} [IntModule B] (p : Projection z B)
variable {S T : B → Prop}
def extLabel (hS : Base S) : hS.Factor → (A × Bool → Prop) := Quotient.lift (s := hS.congruence) (p.label S) (fun b c h => (p.label_eq_iff hS b c).mpr ⟨rfl, h⟩)
theorem extLabel_injective (hS : Base S) (q r : hS.Factor) : p.extLabel hS q = p.extLabel hS r ↔ q = r := by sorry
theorem extLabel_permutes_iff (hS : Base S) (hT : Base T) (q : hS.Factor) (r : hT.Factor) :
    Permutes z (p.extLabel hS q) (p.extLabel hT r) ↔
      let hD := hS.join hT
      let d := hS.project hD hT.left_in q - hT.project hD hS.right_in r
      d + d = 0 := by sorry
end Projection
namespace Lattice
open Dicyclic.Counts
open scoped Classical
variable {B T : Type} [IntModule B] [DecidableEq T]
abbrev Point (B : Type) [IntModule B] := {S : B → Prop // Base S}
abbrev Space (s : Point B) := s.property.Factor
noncomputable def ind (S : B → Prop) (a : B) := if S a then 1 else 0
def two (s : Point B) (q : Space s) (a : B) : Prop := squareSpan q (s.property.coset a)
structure Presentation (M : Model (Point B) T) where
  carrier : Domain B
  spaces : ∀ s : Point B, Domain (Space s)
  below : ∀ s t, M.below s t = true ↔ ∀ a, s.val a → t.val a
  order : ∀ s, M.order (M.tag s) = carrier.sum (ind s.val)
  index : ∀ s, (spaces s).card = M.wt s
def related (s : Point B) (q : Space s) (t : Point B) : Prop := Model.invElt q ∧ t.val = two s q
theorem up (s : Point B) (q : Space s) (hq : Model.invElt q) : ∃ t, ∀ f, related s q f ↔ t = f := by sorry
namespace Presentation
variable {M : Model (Point B) T} (D : Presentation M)
include D
theorem related_range (s : Point B) (q : Space s) (t : Point B) (h : related s q t) : Model.invElt q ∧ M.covers s t := by sorry
theorem down (s t : Point B) (ht : M.covers s t) : ∃ q, ∀ r, related s r t ↔ q = r := by sorry
noncomputable def quotients : M.Quotients Space where
  space := D.spaces
  cardinality := D.index
  project s t h := s.property.project t.property ((D.below _ _).mp h)
  additive s t h := s.property.project_add t.property ((D.below _ _).mp h)
  onto s t h := s.property.project_onto t.property ((D.below _ _).mp h)
  link := related
  link_dec _ _ _ := inferInstance
  link_range := D.related_range
  link_up := up
  link_down := D.down
variable (p : Projection z B)
end Presentation
abbrev Family (A : Type) := ((A × Bool → Prop) → Nat) → Nat
noncomputable def indicator (z : A) (H K : A × Bool → Prop) := if Permutes z H K then 1 else 0
noncomputable def pairs (z : A) (F : Family A) := F (fun H => F (indicator z H))
def combined (I O : Family A) : Family A := fun f => I f + O f
def inside {select : Point A → Prop} (I : Domain {s : Point A // select s}) : Family A := fun f => I.sum fun u => f (inner u.val.val)
structure Linear (O : Family A) (e : Nat) : Prop where
  plus : ∀ f g, O (fun K => f K + g K) = O f + O g
  const : ∀ n, O (fun _ => n) = e * n
variable {select : Point A → Prop} (I : Domain {s : Point A // select s})
variable (p : Projection z B)
def cyclicExt (L : Domain B) : Family A := fun f => L.sum (fun b => f (p.point b))
abbrev CyclicPoint (z : A) := {s : Point A // Cyclic z (inner s.val)}
namespace Presentation
variable {M : Model (Point B) T} (D : Presentation M)
def outside : Family A := fun f => M.points.sum fun s => (D.spaces s).sum fun q => f (p.extLabel s.property q)
def E (m : Model (Point B) T) := m.shapes.sum fun t => m.n (m.tag m.top) t * m.index t
end Presentation
def span (a t : A) : Prop := ∀ U, Base U → U a → U t
theorem inner_cyclic_iff (z : A) : Cyclic z (inner U) ↔ ∃ a, U = span a := by sorry
abbrev AllLabels (A B : Type) [IntModule A] [IntModule B] := Sum {_s : Point A // True} (Sigma (Space (B := B)))
abbrev CyclicLabels (z : A) (B : Type) := Sum (CyclicPoint z) B
def allGroup : AllLabels A B → (A × Bool → Prop)
  | .inl u => inner u.val.val
  | .inr ⟨s, q⟩ => p.extLabel s.property q
def cyclicGroup : CyclicLabels z B → (A × Bool → Prop)
  | .inl u => inner u.val.val
  | .inr b => p.point b
end Lattice
end Dicyclic.Inversion
end
section -- GroupTypes
namespace Dicyclic.Types
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open scoped Classical
variable {X Y : Type}
theorem prune (l : List X) : ∃ r : List X, r.Nodup ∧ ∀ x, x ∈ r ↔ x ∈ l := by sorry
noncomputable def enumerate (l : List X) (all : ∀ x, x ∈ l) : Domain X := ⟨Classical.choose (prune l), (Classical.choose_spec (prune l)).1, fun x => ((Classical.choose_spec (prune l)).2 x).mpr (all x)⟩
noncomputable def ontoDomain (d : Domain X) (f : X → Y) (hf : Function.Surjective f) :
    Domain Y :=
  enumerate (d.items.map f) (by
    intro y
    obtain ⟨x, rfl⟩ := hf y
    exact List.mem_map.mpr ⟨x, d.complete x, rfl⟩)
noncomputable def restrict (d : Domain X) (p : X → Prop) : Domain {x // p x} :=
  enumerate (d.items.filterMap (fun x => if h : p x then some ⟨x, h⟩ else none)) (by
    rintro ⟨x, hx⟩
    exact List.mem_filterMap.mpr ⟨x, d.complete x, by simp [hx]⟩)
def masks : List X → List (X → Prop)
  | [] => [fun _ => False]
  | x :: l => masks l ++ (masks l).map (fun p y => y = x ∨ p y)
theorem masks_cover (p : X → Prop) (l : List X) : ∃ q ∈ masks l, ∀ x, q x ↔ p x ∧ x ∈ l := by sorry
noncomputable def predicates (d : Domain X) : Domain (X → Prop) :=
  enumerate (masks d.items) (by
    intro p
    obtain ⟨q, hq, he⟩ := masks_cover p d.items
    have e : q = p := funext fun x => propext ((he x).trans (and_iff_left (d.complete x)))
    rwa [← e])
noncomputable def quotientDomain (d : Domain X) (s : Setoid X) : Domain (Quotient s) := ontoDomain d (Quotient.mk s) Quotient.exists_rep
theorem positive (d : Domain X) (x : X) : 0 < d.card := by sorry
variable {B : Type} [IntModule B] {s t u : Point B}
structure Hom (s t : Point B) where
  map : B → B
  mem : ∀ a, s.val a → t.val (map a)
  plus : ∀ a b, s.val a → s.val b → map (a+b) = map a + map b
structure Iso (s t : Point B) where
  f : Hom s t
  g : Hom t s
  left : ∀ a, s.val a → g.map (f.map a) = a
  right : ∀ a, t.val a → f.map (g.map a) = a
namespace Hom
def identity (s : Point B) : Hom s s := ⟨id, fun _ h => h, fun _ _ _ _ => rfl⟩
def thenMap (f : Hom s t) (g : Hom t u) : Hom s u where
  map := g.map ∘ f.map
  mem a ha := g.mem _ (f.mem a ha)
  plus a b ha hb := by
    simp only [Function.comp_apply, f.plus a b ha hb, g.plus _ _ (f.mem a ha) (f.mem b hb)]
theorem zero (f : Hom s t) : f.map 0 = 0 := by sorry
theorem neg (f : Hom s t) (a : B) (ha : s.val a) : f.map (-a) = -f.map a := by sorry
def image (f : Hom s t) (u : Point B) (le : ∀ a, u.val a → s.val a) : Point B :=
  ⟨fun b => ∃ a, u.val a ∧ f.map a = b, by
    constructor
    · exact ⟨0, u.property.zero, f.zero⟩
    · rintro x y ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨a+b, u.property.plus ha hb, f.plus _ _ (le _ ha) (le _ hb)⟩
    · rintro x ⟨a, ha, rfl⟩
      exact ⟨-a, u.property.neg ha, f.neg a (le _ ha)⟩⟩
theorem image_le (f : Hom s t) (u : Point B) (le : ∀ a, u.val a → s.val a) : ∀ a, (f.image u le).val a → t.val a := by sorry
end Hom
namespace Iso
def identity (s : Point B) : Iso s s := ⟨.identity s, .identity s, fun _ _ => rfl, fun _ _ => rfl⟩
def symm (e : Iso s t) : Iso t s := ⟨e.g, e.f, e.right, e.left⟩
def trans (e : Iso s t) (r : Iso t u) : Iso s u where
  f := e.f.thenMap r.f
  g := r.g.thenMap e.g
  left a ha := by
    change e.g.map (r.g.map (r.f.map (e.f.map a))) = a
    rw [r.left _ (e.f.mem a ha), e.left a ha]
  right a ha := by
    change r.f.map (e.f.map (e.g.map (r.g.map a))) = a
    rw [e.right _ (r.g.mem a ha), r.right a ha]
def restrict (e : Iso s t) (u : Point B) (le : ∀ a, u.val a → s.val a) :
    Iso u (e.f.image u le) where
  f := ⟨e.f.map, fun a ha => ⟨a, ha, rfl⟩, fun a b ha hb => e.f.plus a b (le _ ha) (le _ hb)⟩
  g := ⟨e.g.map, by
    rintro _ ⟨a, ha, rfl⟩
    rwa [e.left _ (le _ ha)],
    fun a b ha hb => e.g.plus a b (e.f.image_le u le _ ha) (e.f.image_le u le _ hb)⟩
  left a ha := e.left _ (le _ ha)
  right a ha := e.right _ (e.f.image_le u le _ ha)
theorem order_eq (e : Iso s t) (d : Domain B) : d.sum (ind s.val) = d.sum (ind t.val) := by sorry
end Iso
noncomputable def points (d : Domain B) : Domain (Point B) := restrict (predicates d) Base
noncomputable def spaces (d : Domain B) (s : Point B) : Domain (Space s) := quotientDomain d s.property.congruence
theorem order_strict (d : Domain B) (s t : Point B) (le : ∀ a, s.val a → t.val a) (ne : s ≠ t) : d.sum (ind s.val) < d.sum (ind t.val) := by sorry
def isomorphism (B : Type) [IntModule B] : Setoid (Point B) where
  r s t := Nonempty (Iso s t)
  iseqv :=
    ⟨fun s => ⟨Iso.identity s⟩, fun ⟨e⟩ => ⟨e.symm⟩,
      fun ⟨e⟩ ⟨r⟩ => ⟨e.trans r⟩⟩
abbrev Shape (B : Type) [IntModule B] := Quotient (isomorphism B)
def tag (s : Point B) : Shape B := Quotient.mk _ s
noncomputable def rep (r : Shape B) : Point B := Classical.choose (Quotient.exists_rep r)
theorem rep_tag (r : Shape B) : tag (rep r) = r := by sorry
noncomputable def order (d : Domain B) : Shape B → Nat := Quotient.lift (s := isomorphism B) (fun s => d.sum (ind s.val)) (fun _ _ ⟨e⟩ => e.order_eq d)
theorem order_tag (d : Domain B) (s : Point B) : order d (tag s) = d.sum (ind s.val) := by sorry
noncomputable def index (d : Domain B) (r : Shape B) := d.card / order d r
theorem index_tag (d : Domain B) (s : Point B) : index d (tag s) = (spaces d s).card := by sorry
noncomputable def below (s t : Point B) : Bool := decide (∀ a, s.val a → t.val a)
theorem below_iff (s t : Point B) : below s t = true ↔ ∀ a, s.val a → t.val a := by sorry
theorem index_divides (d : Domain B) (s t : Point B) (le : below s t = true) : index d (tag t) ∣ index d (tag s) := by sorry
def mapsTo (e : Iso s t) (r : Shape B) (u v : Point B) : Prop := tag u = r ∧ ∃ h : ∀ a, u.val a → s.val a, e.f.image u h = v
theorem homogeneous (ps : Domain (Point B)) (s t : Point B) (ht : tag s = tag t) (r : Shape B) : ps.count tag (fun u => below u s) r = ps.count tag (fun u => below u t) r := by sorry
def top (B : Type) [IntModule B] : Point B := ⟨fun _ => True, ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩⟩
def join (s t : Point B) : Point B := ⟨SumMem s.val t.val, s.property.join t.property⟩
noncomputable def model (d : Domain B) : Model (Point B) (Shape B) where
  points := points d
  shapes := quotientDomain (points d) (isomorphism B)
  tag := tag
  rep := rep
  rep_tag := rep_tag
  below := below
  top := top B
  below_top s := (below_iff _ _).mpr fun _ _ => trivial
  refl s := (below_iff _ _).mpr fun _ h => h
  join := join
  join_le s t u := by
    rw [below_iff, below_iff, below_iff]
    exact s.property.join_le_iff t.property u.property
  order := order d
  strict s t h := order_strict d s t ((below_iff _ _).mp h)
  homogeneous := homogeneous (points d)
  index := index d
  positive := by
    intro r
    obtain ⟨s, rfl⟩ := Quotient.exists_rep r
    exact (index_tag d s).symm ▸ positive (spaces d s) 0
  divides := index_divides d
noncomputable def presentation (d : Domain B) : Presentation (model d) where
  carrier := d
  spaces := spaces d
  below := below_iff
  order := order_tag d
  index s := (index_tag d s).symm
variable {A : Type} [IntModule A] {z : A}
noncomputable def allInternal (d : Domain A) := restrict (points d) (fun _ => True)
noncomputable def cyclicInternal (d : Domain A) (z : A) := restrict (points d) (fun s => Cyclic z (inner s.val))
noncomputable def baseQuotient (d : Domain A) (hz : z + z = 0) : Domain (squareSpan_base hz).Factor := quotientDomain d (squareSpan_base hz).congruence
instance prodModule [IntModule X] [IntModule Y] : IntModule (X × Y) where
  zero := (0, 0)
  add a b := (a.1 + b.1, a.2 + b.2)
  neg a := (-a.1, -a.2)
  sub a b := (a.1 - b.1, a.2 - b.2)
  nsmul := ⟨fun n a => (n • a.1, n • a.2)⟩
  zsmul := ⟨fun n a => (n • a.1, n • a.2)⟩
  add_zero _ := Prod.ext (AddCommMonoid.add_zero _) (AddCommMonoid.add_zero _)
  add_comm _ _ := Prod.ext (AddCommMonoid.add_comm _ _) (AddCommMonoid.add_comm _ _)
  add_assoc _ _ _ := Prod.ext (AddCommMonoid.add_assoc _ _ _) (AddCommMonoid.add_assoc _ _ _)
  neg_add_cancel _ := Prod.ext (AddCommGroup.neg_add_cancel _) (AddCommGroup.neg_add_cancel _)
  sub_eq_add_neg _ _ := Prod.ext (AddCommGroup.sub_eq_add_neg _ _) (AddCommGroup.sub_eq_add_neg _ _)
  zero_zsmul _ := Prod.ext (IntModule.zero_zsmul _) (IntModule.zero_zsmul _)
  one_zsmul _ := Prod.ext (IntModule.one_zsmul _) (IntModule.one_zsmul _)
  add_zsmul _ _ _ := Prod.ext (IntModule.add_zsmul _ _ _) (IntModule.add_zsmul _ _ _)
  zsmul_natCast_eq_nsmul _ _ := Prod.ext (IntModule.zsmul_natCast_eq_nsmul _ _)
    (IntModule.zsmul_natCast_eq_nsmul _ _)
instance piModule {ι : Type} {W : ι → Type} [∀ i, IntModule (W i)] :
    IntModule (∀ i, W i) where
  zero _ := 0
  add a b i := a i + b i
  neg a i := -a i
  sub a b i := a i - b i
  nsmul := ⟨fun n a i => n • a i⟩
  zsmul := ⟨fun n a i => n • a i⟩
  add_zero _ := funext fun _ => AddCommMonoid.add_zero _
  add_comm _ _ := funext fun _ => AddCommMonoid.add_comm _ _
  add_assoc _ _ _ := funext fun _ => AddCommMonoid.add_assoc _ _ _
  neg_add_cancel _ := funext fun _ => AddCommGroup.neg_add_cancel _
  sub_eq_add_neg _ _ := funext fun _ => AddCommGroup.sub_eq_add_neg _ _
  zero_zsmul _ := funext fun _ => IntModule.zero_zsmul _
  one_zsmul _ := funext fun _ => IntModule.one_zsmul _
  add_zsmul _ _ _ := funext fun _ => IntModule.add_zsmul _ _ _
  zsmul_natCast_eq_nsmul _ _ := funext fun _ => IntModule.zsmul_natCast_eq_nsmul _ _
def cyclicDomain (n : Nat) : Domain (Fin n) := ⟨List.finRange n, List.nodup_finRange n, List.mem_finRange⟩
noncomputable def prodDomain (d : Domain X) (e : Domain Y) : Domain (X × Y) :=
  enumerate (d.items.flatMap (fun x => e.items.map (fun y => (x,y)))) (by
    rintro ⟨x, y⟩
    exact List.mem_flatMap.mpr ⟨x, d.complete _, List.mem_map.mpr ⟨y, e.complete _, rfl⟩⟩)
theorem finite_add {n : Nat} [NeZero n] {a : A} (h : n • a = 0) (x y : Fin n) : (x+y).val • a = x.val • a + y.val • a := by sorry
variable {k : Nat} [NeZero k]
def half (k : Nat) [NeZero k] : Fin (2*k) := Fin.ofNat (2*k) k
theorem half_val (k : Nat) [NeZero k] : (half k).val = k := by sorry
omit [NeZero k] in
theorem scalar_half {a : A} (h : a+a=0) {b : A} (he : k • b = a) : (2*k) • b = 0 := by sorry
def shear (k : Nat) [NeZero k] (b : A) (x : A × Fin (2*k)) : A × Fin (2*k) := (x.1 - x.2.val • b, x.2)
theorem shear_add {b : A} (h : (2*k) • b = 0) (x y : A × Fin (2*k)) : shear k b (x+y) = shear k b x + shear k b y := by sorry
def halve (a : Fin (2*k)) := Fin.ofNat k a.val
theorem halve_zero (a : Fin (2*k)) : halve a = 0 ↔ a = 0 ∨ a = half k := by sorry
theorem halve_add (a b : Fin (2*k)) : halve (a+b) = halve a + halve b := by sorry
theorem halve_onto (a : Fin k) : ∃ b : Fin (2*k), halve b = a := by sorry
def reduced {a b : A} (h : a+a=0) (he : k • b = a) :
    Projection (a, half k) (A × Fin k) where
  map x := (x.1 - x.2.val • b, halve x.2)
  plus x y := Prod.ext (congrArg (@Prod.fst A (Fin (2*k))) (shear_add (scalar_half h he) x y))
    (halve_add x.2 y.2)
  surj := by
    rintro ⟨x, j⟩
    obtain ⟨i, rfl⟩ := halve_onto j
    exact ⟨(x + i.val • b, i), Prod.ext AddCommGroup.add_sub_cancel rfl⟩
  kernel := by
    rintro ⟨x, j⟩
    change (x - j.val • b, halve j) = (0,0) ↔
      (x, j) = (0,0) ∨ (x, j) = (a, half k)
    simp only [Prod.mk.injEq, halve_zero, AddCommGroup.sub_eq_zero_iff]
    constructor
    · rintro ⟨hx, rfl | rfl⟩
      · exact .inl ⟨by rw [hx, Fin.val_zero, NatModule.zero_nsmul], rfl⟩
      · exact .inr ⟨by rw [hx, half_val, he], rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨by rw [Fin.val_zero, NatModule.zero_nsmul], .inl rfl⟩
      · exact ⟨by rw [half_val, he], .inr rfl⟩
theorem shortest_root {ι : Type} (e : ι → Nat) (j : Nat) (x : ∀ i, Fin (2*2^(e i))) (hx : x+x=0) (hs : ∀ i, x i ≠ 0 → j ≤ e i) : ∃ b, (2^j) • b = x := by sorry
noncomputable def shortest {ι : Type} (e : ι → Nat) (j : Nat) (x : ∀ i, Fin (2*2^(e i))) (hx : x+x=0) (hs : ∀ i, x i ≠ 0 → j ≤ e i) (R : Type) [IntModule R] : Projection (((0 : R), x), half (2^j)) ((R × (∀ i, Fin (2*2^(e i)))) × Fin (2^j)) := reduced (Prod.ext (AddCommMonoid.zero_add _) hx) (b := ((0 : R), Classical.choose (shortest_root e j x hx hs))) (Prod.ext (NatModule.nsmul_zero _) (Classical.choose_spec (shortest_root e j x hx hs)))
namespace TwoFactors
def long (k : Nat) [NeZero k] :
    Projection ((0 : Fin 2), half k) (Fin 2 × Fin k) where
  map x := (x.1, halve x.2)
  surj := by
    rintro ⟨u, v⟩
    obtain ⟨w, hw⟩ := halve_onto v
    exact ⟨(u,w), Prod.ext rfl hw⟩
  plus x y := Prod.ext rfl (halve_add x.2 y.2)
  kernel := by
    rintro ⟨x, j⟩
    change (x, halve j) = (0,0) ↔ (x,j) = (0,0) ∨ (x,j) = (0,half k)
    rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, halve_zero]
    exact and_or_left
theorem bit (u : Fin 2) : u = 0 ∨ u = 1 := by sorry
def short (a : A) (h : a+a=0) : Projection ((1 : Fin 2),a) A where
  map x := x.2 - x.1.val • a
  surj x := ⟨(0,x), by
    change x - (0 : Fin 2).val • a = x
    rw [Fin.val_zero, NatModule.zero_nsmul]
    grind -abstractProof⟩
  plus := by
    rintro ⟨x, u⟩ ⟨y, v⟩
    have hh : 2 • a = 0 := by rw [NatModule.add_one_nsmul, NatModule.one_nsmul, h]
    change u + v - (x+y).val • a = (u - x.val • a) + (v - y.val • a)
    rw [finite_add hh]
    grind -abstractProof
  kernel := by
    rintro ⟨x, u⟩
    change u - x.val • a = 0 ↔ (x,u) = (0,0) ∨ (x,u) = (1,a)
    rcases bit x with rfl | rfl
    · rw [AddCommGroup.sub_eq_zero_iff]; simp [NatModule.zero_nsmul]
    · rw [AddCommGroup.sub_eq_zero_iff]; simp [NatModule.one_nsmul]
def toggle (a : A) (x : Fin 2 × A) : Fin 2 × A := (x.1, x.2 - x.1.val • a)
theorem toggle_iso (a : A) (h : a+a=0) : Function.Injective (toggle a) ∧ Function.Surjective (toggle a) ∧ (∀ x y, toggle a (x+y) = toggle a x + toggle a y) ∧ toggle a (1,a) = (1,0) := by sorry
def ab (k : Nat) [NeZero k] : Fin 2 × Fin (2*k) := (1,1)
def diag (k : Nat) [NeZero k] (i : Nat) : Fin 2 × Fin k := (Fin.ofNat 2 i, Fin.ofNat k i)
end TwoFactors
end Dicyclic.Types
end
section -- PSOS
namespace Dicyclic.PSOS
def rows (n d a : Nat) : Prop := a ∣ 4*n ∧ a ∣ 4*n ∧ n/d*a ∣ 4*n
def allRows (n : Nat) (a : Nat → Nat) : Prop := ∀ d, d ∣ n → rows n d (a d)
def lines (p : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => 1 + p * lines p r
def passes (order : Nat) (count : Nat → Nat) := ∀ q, 0 < count q → count q ∣ order
structure Histogram (n : Nat) (a count : Nat → Nat) : Prop where
  positive : ∀ d, d ∣ n → 0 < a d
  row₁ : ∀ d, d ∣ n → count d = a d
  row₂ : ∀ d, d ∣ n → count (2*d) = a d
  row₄ : ∀ d, d ∣ n → count (4*d) = n/d*a d
  support : ∀ q, 0 < count q → ∃ d, d ∣ n ∧ (q = d ∨ q = 2*d ∨ q = 4*d)
variable {n : Nat} {a count : Nat → Nat}
end Dicyclic.PSOS
end
section -- OrderTypes
namespace Dicyclic.OrderTypes
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.PSOS
open scoped Classical
noncomputable section
variable {X Y : Type}
def sz (d : Domain X) (p : X → Prop) : Nat := d.sum (ind p)
variable {A B : Type} [IntModule A] [IntModule B] {z : A}
def size (D : Domain A) (s : Point A) := sz D s.val
def k (D : Domain A) (q : Nat) := sz (points D) (fun s => size D s = q)
def doubleDom (D : Domain A) : Domain (A × Bool) :=
  enumerate ((D.items.map (fun x => (x, false))) ++ (D.items.map (fun x => (x, true)))) (by
    rintro ⟨x, b⟩
    cases b <;> simp [D.complete x])
def groups (D : Domain A) (z : A) := restrict (predicates (doubleDom D)) (Sub z)
def order (D : Domain A) (H : A × Bool → Prop) := sz D (fun x => H (x,false)) + sz D (fun x => H (x,true))
def counts (D : Domain A) (z : A) (q : Nat) := sz (groups D z) (fun H => order D H.val = q)
def flag (p : Prop) : Nat := if p then 1 else 0
def finDom (n : Nat) : Domain (Fin n) := ⟨List.finRange n, List.nodup_finRange n, List.mem_finRange⟩
def top (A : Type) [IntModule A] : Point A := ⟨fun _ => True, ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩⟩
def bot (A : Type) [IntModule A] : Point A :=
  ⟨fun x => x = 0, ⟨rfl, by rintro a b rfl rfl; grind -abstractProof, by rintro a rfl; grind -abstractProof⟩⟩
def IsOrd (x : A) (m : Nat) := 0 < m ∧ ∀ t : Nat, t • x = 0 ↔ m ∣ t
theorem has_order (D : Domain A) (x : A) : ∃ m : Nat, IsOrd x m := by sorry
variable {x : A} {m : Nat}
def cyc (x y : A) := ∃ i : Nat, i • x = y
theorem IsOrd.cyclic (h : IsOrd x m) : Base (cyc x) := by sorry
def cycPt (D : Domain A) (x : A) : Point A := ⟨cyc x, (has_order D x).elim (fun _ h => h.cyclic)⟩
def pull (s : Point A) (u : Point (Space s)) : Point A := ⟨fun x => u.val (s.property.coset x), ⟨u.property.zero, fun hx hy => u.property.plus hx hy, fun hx => u.property.neg hx⟩⟩
def Prime (p : Nat) := 1 < p ∧ ∀ a, a ∣ p → a = 1 ∨ a = p
def oddPre (E : Domain B) (p : Projection z B) (s : Point B) : Point A :=
  ⟨fun x => s.val (p.map x) ∧ E.card • x = 0, by
    constructor
    · exact ⟨by rw [p.map_zero]; exact s.property.zero,NatModule.nsmul_zero _⟩
    · rintro x y ⟨hx,hx0⟩ ⟨hy,hy0⟩
      rw [p.plus, NatModule.nsmul_add, hx0, hy0, AddCommMonoid.add_zero]
      exact ⟨s.property.plus hx hy,rfl⟩
    · rintro x ⟨hx,hx0⟩
      rw [p.map_neg]
      refine ⟨s.property.neg hx,?_⟩
      have e := NatModule.nsmul_add E.card (-x) x
      rw [AddCommGroup.neg_add_cancel,hx0,AddCommMonoid.add_zero,NatModule.nsmul_zero] at e
      exact e.symm⟩
def img (p : Projection z B) (s : Point A) : Point B := ⟨_,p.image_base s.property⟩
def prept (p : Projection z B) (s : Point B) : Point A := ⟨_,p.pre_base s.property⟩
def torsion (A : Type) [IntModule A] (q : Nat) : Point A :=
  ⟨fun x => q • x = 0, by
    constructor
    · exact NatModule.nsmul_zero _
    · intro x y hx hy
      rw [NatModule.nsmul_add, hx, hy, AddCommMonoid.add_zero]
    · intro x hx
      have e := NatModule.nsmul_add q (-x) x
      rw [AddCommGroup.neg_add_cancel,hx,AddCommMonoid.add_zero,NatModule.nsmul_zero] at e
      exact e.symm⟩
def tor (D : Domain A) (q : Nat) := size D (torsion A q)
def localTest (D : Domain A) := ∀ d, d ∣ D.card → k D d ∣ 4*d
def Maximal (x : A) (m : Nat) : Prop := IsOrd x m ∧ ∀ y : A, m • y = 0
def meet (s t : Point A) : Point A := ⟨fun a => s.val a ∧ t.val a, ⟨⟨s.property.zero,t.property.zero⟩,fun a b => ⟨s.property.plus a.1 b.1, t.property.plus a.2 b.2⟩,fun a => ⟨s.property.neg a.1,t.property.neg a.2⟩⟩⟩
def push (s t : Point A) : Point (Space s) :=
  ⟨fun q => ∃ a, t.val a ∧ s.property.coset a = q, by
    constructor
    · exact ⟨0,t.property.zero,rfl⟩
    · rintro q r ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
      exact ⟨a+b,t.property.plus ha hb,rfl⟩
    · rintro q ⟨a,ha,rfl⟩
      exact ⟨-a,t.property.neg ha,rfl⟩⟩
def cyclicOrIndexThree (D : Domain A) := (∃ x : A, IsOrd x D.card) ∨ ∃ (x : A) (m : Nat), D.card = 3*m ∧ 3 ∣ m ∧ IsOrd x m
def cyclicModel (A : Type) [IntModule A] (n : Nat) : Prop := ∃ f : Fin n → A, Function.Injective f ∧ Function.Surjective f ∧ ∀ x y : Fin n, f (x+y) = f x + f y
def productModel (A : Type) [IntModule A] (n : Nat) : Prop := ∃ f : Fin 3 × Fin n → A, Function.Injective f ∧ Function.Surjective f ∧ ∀ x y : Fin 3 × Fin n, f (x.1+y.1,x.2+y.2) = f x + f y
end
end Dicyclic.OrderTypes
end
section -- Birkhoff
end
section -- Branch
namespace Dicyclic.Branch
def interval (i n : Nat) (f : Nat → Int) : Int := ((List.range' i n).map f).sum
theorem first (i n : Nat) (f : Nat → Int) : interval i (n + 1) f = f i + interval (i + 1) n f := by sorry
theorem last (i n : Nat) (f : Nat → Int) : interval i (n + 1) f = interval i n f + f (i + n) := by sorry
def W (m i : Nat) : Int := if i + 1 < m then 5 * 2^i else if i < m then 3 * 2^i else 0
def S (m i : Nat) : Int := interval i (m-i) (W m)
private def tailValue (m i : Nat) : Int :=
  if i < m then 2^(m+2) - 5 * 2^i else 0
def term (m i : Nat) : Int := (S m i ^ 2 - S m (i+1) ^ 2) / 2^(i-1)
def raw (m : Nat) : Int := interval 0 m (term m)
def correction (m : Nat) : Int := interval 1 (m-2) (fun i => 2^(m+3) - 12 * 2^i)
def success (m : Nat) : Int := raw m - correction m
def degree (internal outside hits : Int) : Rat := 1 - ((outside^2 - hits : Int) : Rat) / (((internal + outside)^2 : Int) : Rat)
end Dicyclic.Branch
end
section -- CyclicGraph
namespace Dicyclic.Graph
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.OrderTypes Dicyclic.Types.TwoFactors
open scoped Classical
noncomputable section
variable {A : Type} [IntModule A] {s t : Point A}
variable {N m n d e : Nat} [NeZero N]
def weight (D : Domain A) (s : Point A) := (spaces D s).card
def good (D : Domain A) (s t : Point A) := (presentation D).quotients.good s t
def ext (D : Domain A) := (points D).sum (weight D)
def success (D : Domain A) := (points D).sum fun s => (points D).sum (good D s)
theorem weight_eq (D : Domain A) (s : Point A) : (model D).wt s = weight D s := by sorry
theorem sum_ext (D : Domain A) : Presentation.E (model D) = ext D := by sorry
theorem sum_success (D : Domain A) : (model D).shapes.sum (fun u => (model D).F u / (model D).index u * (model D).chainFactor u) = success D := by sorry
theorem doubles (D : Domain A) (x : A) (hx : IsOrd x n) (h : ∀ y, cyc x (y+y)) (a : A) (ha : a+a=x) : D.card = D.sum Model.doubleZero * n := by sorry
theorem quotient_success (D : Domain A) (s t : Point A) (x : A) (hx : IsOrd ((Types.join s t).property.coset (x+x)) n) (h : ∀ y, cyc (x+x) (y+y)) : good D s t = weight D s * weight D t / n := by sorry
theorem order_double {a : A} (ha : IsOrd a n) : IsOrd (a+a) (if 2 ∣ n then n/2 else n) := by sorry
theorem full_weight (D : Domain A) (s : Point A) (a : A) (ho : IsOrd (s.property.coset a) d) (hl : ∀ x, cyc (s.property.coset a) x) : weight D s = d := by sorry
theorem gcd_smul {a : A} (hm : s.val (m • a)) (hn : s.val (n • a)) : s.val (Nat.gcd m n • a) := by sorry
def line (N : Nat) [NeZero N] (d : Nat) := cycPt (cyclicDomain N) (Fin.ofNat N d)
theorem gen_order (N : Nat) [NeZero N] : IsOrd (1 : Fin N) N := by sorry
theorem line_test (hd : d ∣ N) (i : Nat) : (line N d).val (Fin.ofNat N i) ↔ d ∣ i := by sorry
theorem line_iff (hd : d ∣ N) (a : Fin N) : (line N d).val a ↔ d ∣ a.val := by sorry
theorem line_class (s : Point (Fin N)) : ∃ d, d ∣ N ∧ s = line N d := by sorry
theorem line_inj (hd : d ∣ N) (he : e ∣ N) (h : line N d = line N e) : d = e := by sorry
theorem line_order (hd : d ∣ N) : IsOrd ((line N d).property.coset 1) d := by sorry
theorem line_weight (D : Domain (Fin N)) (hd : d ∣ N) : weight D (line N d) = d := by sorry
theorem line_join (hd : d ∣ N) (he : e ∣ N) : Types.join (line N d) (line N e) = line N (Nat.gcd d e) := by sorry
def qden (d : Nat) := if 2 ∣ d then d/2 else d
theorem line_good (D : Domain (Fin N)) (hd : d ∣ N) (he : e ∣ N) : good D (line N d) (line N e) = d * e / qden (Nat.gcd d e) := by sorry
abbrev Grid (N : Nat) := Fin 2 × Fin N
def grid (N : Nat) := prodDomain (cyclicDomain 2) (cyclicDomain N)
def axis (N : Nat) [NeZero N] : Grid N := (0,1)
def bitgen (N : Nat) [NeZero N] : Grid N := (1,0)
def full (N : Nat) [NeZero N] (d : Nat) : Point (Grid N) := ⟨fun a => (line N d).val a.2, ⟨(line N d).property.zero, fun ha hb => (line N d).property.plus ha hb, fun ha => (line N d).property.neg ha⟩⟩
def graph (N : Nat) [NeZero N] (d : Nat) (u : Fin 2) : Point (Grid N) := cycPt (grid N) (u, Fin.ofNat N d)
def proj (s : Point (Grid N)) : Point (Fin N) :=
  ⟨fun a => ∃ u, s.val (u,a), by
    constructor
    · exact ⟨0,s.property.zero⟩
    · rintro a b ⟨u,hu⟩ ⟨v,hv⟩
      exact ⟨u+v,s.property.plus hu hv⟩
    · rintro a ⟨u,hu⟩
      exact ⟨-u,s.property.neg hu⟩⟩
theorem proj_full (N : Nat) [NeZero N] (d : Nat) : proj (full N d) = line N d := by sorry
theorem proj_graph (N : Nat) [NeZero N] (d : Nat) (u : Fin 2) : proj (graph N d u) = line N d := by sorry
theorem proj_join (s t : Point (Grid N)) : proj (Types.join s t) = Types.join (proj s) (proj t) := by sorry
theorem bit_all {s : Point (Grid N)} (h : s.val (bitgen N)) (u : Fin 2) : s.val (u,0) := by sorry
theorem no_bit {s : Point (Grid N)} (h : ¬ s.val (bitgen N)) {u v : Fin 2} {a : Fin N} (hu : s.val (u,a)) (hv : s.val (v,a)) : u = v := by sorry
theorem line_gen_ord (hd : d ∣ N) : IsOrd (Fin.ofNat N d) (N/d) := by sorry
theorem graph_ord {u : Fin 2} (hd : d ∣ N) (hk : (N/d) • u = 0) : IsOrd (u, Fin.ofNat N d) (N/d) := by sorry
theorem graph_no_bit {u : Fin 2} (hd : d ∣ N) (hk : (N/d) • u = 0) : ¬ (graph N d u).val (bitgen N) := by sorry
theorem subgroup_cases {s : Point (Grid N)} (hd : d ∣ N) (hp : proj s = line N d) : s = full N d ∨ ∃ u, (N/d) • u = 0 ∧ s = graph N d u := by sorry
theorem axis_smul (N : Nat) [NeZero N] (i : Nat) : i • axis N = (0,Fin.ofNat N i) := by sorry
theorem all_doubles (N : Nat) [NeZero N] (x : Grid N) : cyc (axis N+axis N) (x+x) := by sorry
omit [NeZero N] in
theorem grid_card (D : Domain (Grid N)) : D.card = 2*N := by sorry
theorem full_index (D : Domain (Grid N)) (hd : d ∣ N) : weight D (full N d) = d := by sorry
theorem graph_index (D : Domain (Grid N)) {u : Fin 2} (hd : d ∣ N) (hk : (N/d) • u = 0) : weight D (graph N d u) = 2*d := by sorry
theorem lift_graph {s : Point (Grid N)} {u : Fin 2} (hp : proj s = line N d) (hk : (N/d) • u = 0) (hd : d ∣ N) (le : ∀ a, s.val a → (graph N d u).val a) : s = graph N d u := by sorry
theorem tilted_iff (hd : d ∣ N) : (N/d) • (1 : Fin 2) = 0 ↔ 2*d ∣ N := by sorry
theorem tilted_test (_hd : d ∣ N) (hk : 2*d ∣ N) (i : Nat) : (graph N d 1).val (i • axis N) ↔ (2*d) ∣ i := by sorry
theorem flat_test (hd : d ∣ N) (i : Nat) : (graph N d 0).val (i • axis N) ↔ d ∣ i := by sorry
theorem full_test (hd : d ∣ N) (i : Nat) : (full N d).val (i • axis N) ↔ d ∣ i := by sorry
theorem tilted_missing (hd : d ∣ N) (hk : 2*d ∣ N) : ¬ (graph N d 1).val (d • axis N) := by sorry
theorem grid_success {s t : Point (Grid N)} (D : Domain (Grid N)) (hd : d ∣ N) (hp : proj (Types.join s t) = line N d) : good D s t = weight D s * weight D t / (if 2*d ∣ N ∧ Types.join s t = graph N d 1 then d else qden d) := by sorry
theorem under_tilt {s : Point (Grid N)} (hd : d ∣ N) (hp : proj s = line N d) (g : Nat) (hg : 2*g ∣ N) (hl : g ∣ d) (le : ∀ a, s.val a → (graph N g 1).val a) : s = graph N d (Fin.ofNat 2 (d/g)) := by sorry
theorem child {g : Nat} (hd : d ∣ N) (hg : 2*g ∣ N) (hl : g ∣ d) :
    let u := Fin.ofNat 2 (d/g)
    (N/d) • u = 0 ∧ ∀ a, (graph N d u).val a → (graph N g 1).val a := by sorry
def row (D : Domain (Grid N)) (d : Nat) (f : Point (Grid N) → Nat) := (points D).sum fun s => if proj s = line N d then f s else 0
theorem row_total (D : Domain (Grid N)) (hd : d ∣ N) (f : Point (Grid N) → Nat) : row D d f = f (full N d) + f (graph N d 0) + if 2*d ∣ N then f (graph N d 1) else 0 := by sorry
def W (N d : Nat) := if 2*d ∣ N then 5*d else 3*d
theorem row_weight (D : Domain (Grid N)) (hd : d ∣ N) : row D d (weight D) = W N d := by sorry
theorem row_congr {D : Domain (Grid N)} {f g : Point (Grid N) → Nat} (he : ∀ s, proj s = line N d → f s = g s) : row D d f = row D d g := by sorry
theorem row_scale (D : Domain (Grid N)) (d c : Nat) (f : Point (Grid N) → Nat) : row D d (fun s => f s * c) = row D d f * c := by sorry
theorem row_plus (D : Domain (Grid N)) (d : Nat) (f g : Point (Grid N) → Nat) : row D d (fun s => f s + g s) = row D d f + row D d g := by sorry
theorem row_unique (D : Domain (Grid N)) {u : Point (Grid N)} (hu : proj u = line N d) (k : Nat) : row D d (fun s => if s = u then k else 0) = k := by sorry
def down (N d g : Nat) [NeZero N] := graph N d (Fin.ofNat 2 (d/g))
theorem tilt_pair {s t : Point (Grid N)} (hd : d ∣ N) (he : e ∣ N) (hs : proj s = line N d) (ht : proj t = line N e) (hk : 2*Nat.gcd d e ∣ N) : Types.join s t = graph N (Nat.gcd d e) 1 ↔ s = down N d (Nat.gcd d e) ∧ t = down N e (Nat.gcd d e) := by sorry
def penalty (N d e : Nat) := if 2 ∣ Nat.gcd d e ∧ 2*Nat.gcd d e ∣ N then 2*d*e else 0
theorem pair_term (D : Domain (Grid N)) {s t : Point (Grid N)} (hd : d ∣ N) (he : e ∣ N)
    (hs : proj s = line N d) (ht : proj t = line N e) :
    let g := Nat.gcd d e
    good D s t * qden g +
      (if s = down N d g then (if t = down N e g then penalty N d e else 0) else 0) =
      weight D s * weight D t := by sorry
def F (N d e : Nat) := (W N d * W N e - penalty N d e) / qden (Nat.gcd d e)
theorem row_pair (D : Domain (Grid N)) (hd : d ∣ N) (he : e ∣ N) : row D d (fun s => row D e (good D s)) = F N d e := by sorry
def divisors (N : Nat) : List Nat := (List.range (N+1)).filter (fun i => decide (i ∣ N))
theorem mem_divisors (i : Nat) : i ∈ divisors N ↔ i ∣ N := by sorry
def divsum (N : Nat) (f : Nat → Nat) := ((divisors N).map f).sum
theorem divsum_congr {f g : Nat → Nat} (h : ∀ i, i ∣ N → f i = g i) : divsum N f = divsum N g := by sorry
theorem divisor_sum (D : Domain (Fin N)) (f : Point (Fin N) → Nat) : (points D).sum f = divsum N (fun i => f (line N i)) := by sorry
theorem grid_sum (D : Domain (Grid N)) (f : Point (Grid N) → Nat) : (points D).sum f = divsum N (fun i => row D i f) := by sorry
theorem grid_ext (D : Domain (Grid N)) : ext D = divsum N (W N) := by sorry
theorem grid_success_sum (D : Domain (Grid N)) : success D = divsum N (fun i => divsum N (F N i)) := by sorry
theorem line_ext (D : Domain (Fin N)) : ext D = divsum N id := by sorry
theorem line_success_sum (D : Domain (Fin N)) : success D = divsum N (fun i => divsum N (fun j => i*j / qden (Nat.gcd i j))) := by sorry
theorem restrict_card {X : Type} (D : Domain X) (p : X → Prop) : (restrict D p).card = sz D p := by sorry
theorem graph_cyclic (z : Grid N) (d : Nat) (u : Fin 2) : Cyclic z (inner (graph N d u).val) := by sorry
theorem full_size (D : Domain (Grid N)) (hd : d ∣ N) : size D (full N d) = 2*(N/d) := by sorry
theorem full_cyclic (z : Grid N) (hd : d ∣ N) : Cyclic z (inner (full N d).val) ↔ ¬2*d ∣ N := by sorry
def internal (N : Nat) := divsum N (fun i => if 2*i ∣ N then 3 else 2)
def cycs (N : Nat) := divsum N (fun _ => 2)
theorem grid_internal (D : Domain (Grid N)) : (allInternal D).card = internal N := by sorry
theorem grid_cyclic (D : Domain (Grid N)) (z : Grid N) : (cyclicInternal D z).card = cycs N := by sorry
def twoCount (D : Domain A) := D.sum Model.doubleZero
theorem line_torsion (D : Domain (Fin N)) (h : 2 ∣ N) : twoCount D = 2 := by sorry
theorem grid_torsion (D : Domain (Grid N)) (h : 2 ∣ N) : twoCount D = 4 := by sorry
structure Tally where
  all : Nat
  allPairs : Nat
  cyclic : Nat
  cyclicPairs : Nat
deriving DecidableEq
def Tally.sd (t : Tally) := (t.allPairs : Rat) / (t.all : Rat)^2
def Tally.csd (t : Tally) := (t.cyclicPairs : Rat) / (t.cyclic : Rat)^2
def countsAt (a e p c b t : Nat) : Tally := ⟨a + e, a^2 + 2*a*e + p, c+b, c^2 + 2*c*b + b*t⟩
variable {B : Type} [IntModule B] {z : A}
def actual (D : Domain A) (E : Domain B) (p : Projection z B) : Tally :=
  let f := combined (inside (allInternal D)) ((presentation E).outside p)
  let g := combined (inside (cyclicInternal D z)) (cyclicExt p E)
  ⟨f (fun _ => 1), pairs z f, g (fun _ => 1), pairs z g⟩
theorem actual_eq (D : Domain A) (E : Domain B) (p : Projection z B) (hz : z+z=0) : actual D E p = countsAt (allInternal D).card (ext E) (success E) (cyclicInternal D z).card E.card (twoCount E) := by sorry
def longTally (k : Nat) := countsAt (internal (2*k)) (divsum k (W k)) (divsum k (fun i => divsum k (F k i))) (cycs (2*k)) (2*k) 4
def shortTally (N : Nat) := countsAt (internal N) (divsum N id) (divsum N (fun i => divsum N (fun j => i*j / qden (Nat.gcd i j)))) (cycs N) N 2
variable {k : Nat} [NeZero k]
theorem long_tally (D : Domain (Grid (2*k))) (E : Domain (Grid k)) (h : 2 ∣ k) : actual D E (long k) = longTally k := by sorry
theorem short_tally (D : Domain (Grid N)) (E : Domain (Fin N)) (h : 2 ∣ N) (a : Fin N) (ha : a+a=0) : actual D E (short a ha) = shortTally N := by sorry
def entry (t : Tally) := (t.all,t.cyclic,t.sd,t.csd)
set_option maxRecDepth 8000 in
theorem twelve_long (D : Domain (Grid (2*6))) (E : Domain (Grid 6)) : entry (actual D E (long 6)) = (60,24,479/600,5/6) := by sorry
set_option maxRecDepth 8000 in
theorem twelve_short (D : Domain (Grid 12)) (E : Domain (Fin 12)) (a : Fin 12) (ha : a+a=0) : entry (actual D E (short a ha)) = (44,24,71/88,19/24) := by sorry
set_option maxRecDepth 8000 in
theorem twenty_four_long (D : Domain (Grid (2*12))) (E : Domain (Grid 12)) : entry (actual D E (long 12)) = (130,40,5703/8450,7/10) := by sorry
set_option maxRecDepth 8000 in
theorem twenty_four_short (D : Domain (Grid 24)) (E : Domain (Fin 24)) (a : Fin 24) (ha : a+a=0) : entry (actual D E (short a ha)) = (82,40,2247/3362,67/100) := by sorry
open Dicyclic.Branch (interval first last)
variable {l r i j : Nat}
theorem div_nodup (l : Nat) : (divisors l).Nodup := by sorry
theorem div_odd (hl : ¬ 2 ∣ l) (hd : d ∣ l) : ¬ 2 ∣ d := by sorry
theorem positive_odd (hl : ¬ 2 ∣ l) : 0 < l := by sorry
theorem double_list (hl : ¬ 2 ∣ l) (r : Nat) : (divisors (2^(r+1)*l)).Perm (divisors l ++ (divisors (2^r*l)).map (2*·)) := by sorry
theorem div_double (hl : ¬ 2 ∣ l) (r : Nat) (f : Nat → Nat) : divsum (2^(r+1)*l) f = divsum l f + divsum (2^r*l) (fun i => f (2*i)) := by sorry
def isum (l : Nat) (f : Nat → Int) : Int := ((divisors l).map f).sum
theorem int_sum (l : Nat) (f : Nat → Nat) : (divsum l f : Int) = isum l (fun i => f i) := by sorry
theorem isum_congr (hl : ¬ 2 ∣ l) {f g : Nat → Int} (h : ∀ d, d ∣ l → f d = g d) : isum l f = isum l g := by sorry
theorem isum_add (l : Nat) (f g : Nat → Int) : isum l (fun i => f i + g i) = isum l f + isum l g := by sorry
theorem isum_scale (l : Nat) (a : Int) (f : Nat → Int) : isum l (fun i => a*f i) = a*isum l f := by sorry
theorem interval_congr {f g : Nat → Int} (h : ∀ j, i ≤ j → j < i+n → f j = g j) : interval i n f = interval i n g := by sorry
theorem interval_add (i n : Nat) (f g : Nat → Int) : interval i n (fun j => f j + g j) = interval i n f + interval i n g := by sorry
theorem interval_scale (i n : Nat) (a : Int) (f : Nat → Int) : interval i n (fun j => a*f j) = a*interval i n f := by sorry
theorem interval_right (i n : Nat) (f : Nat → Int) (a : Int) : interval i n (fun j => f j*a) = interval i n f*a := by sorry
theorem isum_interval (l i n : Nat) (f : Nat → Nat → Int) : isum l (fun d => interval i n (f d)) = interval i n (fun j => isum l (fun d => f d j)) := by sorry
theorem div_split_from (hl : ¬ 2 ∣ l) (i r : Nat) (f : Nat → Nat) : (divsum (2^r*l) (fun d => f (2^i*d)) : Int) = interval i (r+1) (fun j => isum l (fun d => f (2^j*d))) := by sorry
theorem div_split (hl : ¬ 2 ∣ l) (r : Nat) (f : Nat → Nat) : (divsum (2^r*l) f : Int) = interval 0 (r+1) (fun i => isum l (fun d => f (2^i*d))) := by sorry
theorem more_two (hl : ¬ 2 ∣ l) (hd : d ∣ l) (hi : i ≤ r) : 2*(2^i*d) ∣ 2^r*l ↔ i < r := by sorry
def multiplicity (r i : Nat) := if i < r then 5 else 3
def rebate (r i : Nat) := if 0 < i ∧ i < r then 2 else 0
def factor (i : Nat) := if i = 0 then 1 else 2
theorem W_split (hl : ¬ 2 ∣ l) (hd : d ∣ l) (hi : i ≤ r) : W (2^r*l) (2^i*d) = multiplicity r i * 2^i * d := by sorry
theorem W_int (hi : i ≤ r) : Branch.W (r+1) i = (multiplicity r i : Int) * 2^i := by sorry
theorem W_factor (hl : ¬ 2 ∣ l) (hd : d ∣ l) (hi : i ≤ r) : (W (2^r*l) (2^i*d) : Int) = Branch.W (r+1) i * d := by sorry
def sigma (l : Nat) := divsum l id
theorem sum_weights (hl : ¬ 2 ∣ l) (r : Nat) : (divsum (2^r*l) (W (2^r*l)) : Int) = Branch.S (r+1) 0 * sigma l := by sorry
theorem gcd_split (hl : ¬ 2 ∣ l) (hd : d ∣ l) (hij : i ≤ j) (e : Nat) : Nat.gcd (2^i*d) (2^j*e) = 2^i*Nat.gcd d e := by sorry
theorem has_two (hl : ¬ 2 ∣ l) (hd : d ∣ l) (i : Nat) : 2 ∣ 2^i*d ↔ 0 < i := by sorry
theorem qden_split (hl : ¬ 2 ∣ l) (hd : d ∣ l) (i : Nat) : qden (2^i*d) = 2^(i-1)*d := by sorry
theorem factor_identity (i : Nat) : 2^i = factor i * 2^(i-1) := by sorry
theorem F_symm (N d e : Nat) : F N d e = F N e d := by sorry
def rowFactor (r i j : Nat) : Int := (factor i : Int) * ((multiplicity r i : Int) * Branch.W (r+1) j - rebate r i * 2^j)
theorem F_ordered (hl : ¬ 2 ∣ l) (hd : d ∣ l) (he : e ∣ l) (hij : i ≤ j) (hj : j ≤ r) : (F (2^r*l) (2^i*d) (2^j*e) : Int) = rowFactor r i j * Nat.lcm d e := by sorry
def level (r i j : Nat) := if i ≤ j then rowFactor r i j else rowFactor r j i
theorem F_factor (hl : ¬ 2 ∣ l) (hd : d ∣ l) (he : e ∣ l) (hi : i ≤ r) (hj : j ≤ r) : (F (2^r*l) (2^i*d) (2^j*e) : Int) = level r i j * Nat.lcm d e := by sorry
def gOdd (l : Nat) := divsum l (fun d => divsum l (Nat.lcm d))
def levelSum (r : Nat) := interval 0 (r+1) (fun i => interval 0 (r+1) (level r i))
theorem odd_pair_sum (hl : ¬ 2 ∣ l) (hi : i ≤ r) (hj : j ≤ r) : isum l (fun d => isum l (fun e => (F (2^r*l) (2^i*d) (2^j*e) : Int))) = level r i j * gOdd l := by sorry
theorem sum_pairs (hl : ¬ 2 ∣ l) (r : Nat) : (divsum (2^r*l) (fun d => divsum (2^r*l) (F (2^r*l) d)) : Int) = levelSum r * gOdd l := by sorry
def levelRow (r i : Nat) := rowFactor r i i + 2 * interval (i+1) (r-i) (rowFactor r i)
theorem by_minimum (h : i+n = r+1) : interval i n (fun u => interval i n (level r u)) = interval i n (levelRow r) := by sorry
theorem level_rows (r : Nat) : levelSum r = interval 0 (r+1) (levelRow r) := by sorry
theorem interval_sub (i n : Nat) (f g : Nat → Int) : interval i n (fun j => f j - g j) = interval i n f - interval i n g := by sorry
theorem power_tail (i n : Nat) : interval i n (fun j => 2^j) = 2^(i+n)-2^i := by sorry
theorem S_step (hi : i ≤ r) : Branch.S (r+1) i = Branch.W (r+1) i + Branch.S (r+1) (i+1) := by sorry
theorem term_base (hi : i ≤ r) : Branch.term (r+1) i = (factor i : Int) * multiplicity r i * (Branch.W (r+1) i + 2*Branch.S (r+1) (i+1)) := by sorry
def lost (r i : Nat) : Int := if 0 < i ∧ i < r then 2^(r+1+3)-12*2^i else 0
theorem loss_formula (r i : Nat) : (factor i : Int) * rebate r i * (2^i + 2*((2:Int)^(r+1) - 2^(i+1))) = lost r i := by sorry
theorem level_row (hi : i ≤ r) : levelRow r i = Branch.term (r+1) i - lost r i := by sorry
theorem lost_sum (hr : 1 ≤ r) : interval 0 (r+1) (lost r) = Branch.correction (r+1) := by sorry
theorem level_sum_closed (hr : 1 ≤ r) : levelSum r = (72 * ((r+1 : Nat) : Int) - 164) * 2^(r+1) + 201 := by sorry
theorem divisor_ratio (a e p : Nat) (h : 0 < a+e) : ((a^2 + 2*a*e + p : Nat) : Rat) / ((a+e : Nat) : Rat)^2 = 1 - ((e:Rat)^2 - p) / ((a:Rat) + e)^2 := by sorry
theorem degrees (D : Domain A) (E : Domain B) (p : Projection z B) (hz : z+z=0) :
    let a := (allInternal D).card
    let c := (cyclicInternal D z).card
    (actual D E p).sd = 1 - ((ext E:Rat)^2 - success E) / ((a:Rat) + ext E)^2 ∧
    (actual D E p).csd = 1 - (E.card:Rat)*(E.card - (twoCount E:Rat)) /
      ((c:Rat) + E.card)^2 := by sorry
theorem inputs (E : Domain (Grid k)) (hm : 2 ≤ m) (hl : ¬ 2 ∣ l) (hk : 2*k = 2^m*l) : E.card = 2*k ∧ twoCount E = 4 ∧ (ext E : Int) = (2^(m+2)-5) * sigma l ∧ (success E : Int) = ((72*(m:Int)-164)*2^m+201) * gOdd l := by sorry
theorem long_branch (D : Domain (Grid (2*k))) (E : Domain (Grid k))
    (hm : 2 ≤ m) (hl : ¬ 2 ∣ l) (hk : 2*k = 2^m*l) :
    let z := ((0 : Fin 2),half k)
    let a := (allInternal D).card
    let c := (cyclicInternal D z).card
    let e : Int := (2^(m+2)-5) * sigma l
    let p : Int := ((72*(m:Int)-164)*2^m+201) * gOdd l
    let b := 2*k
    (actual D E (long k)).sd = 1 - ((e:Rat)^2 - p) / ((a:Rat) + e)^2 ∧
    (actual D E (long k)).csd = 1 - (b:Rat)*((b:Rat)-4) / ((c:Rat) + b)^2 := by sorry
def AddIso (A B : Type) [IntModule A] [IntModule B] := ∃ f : A → B, (∀ x y, f (x+y) = f x+f y) ∧ Function.Injective f ∧ ∀ y, ∃ x, f x = y
theorem add_iso_of_inj (D : Domain A) (E : Domain B) (h : D.card = E.card) (f : A → B) (ha : ∀ x y, f (x+y) = f x+f y) (hi : Function.Injective f) : AddIso A B := by sorry
theorem add_iso_cyc (D : Domain A) (x : A) (h : IsOrd x N) (e : D.card = N) : AddIso (Fin N) A := by sorry
theorem quotient_full [NeZero d] (hd : d ∣ N) : AddIso (Fin d) (Space (full N d)) := by sorry
theorem quotient_tilt [NeZero d] (hd : d ∣ N) (h : 2*d ∣ N) : AddIso (Fin (2*d)) (Space (graph N d 1)) := by sorry
theorem quotient_flat [NeZero d] (hd : d ∣ N) : AddIso (Grid d) (Space (graph N d 0)) := by sorry
theorem twelve_failure : divsum 6 (W 6) = 44 ∧ divsum 6 (fun i => divsum 6 (F 6 i)) = 1210 ∧ 44^2-1210 = (726 : Nat) := by sorry
end
end Dicyclic.Graph
end
