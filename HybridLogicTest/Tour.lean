/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import HybridLogic

/-!
# “You are here”

A map with one-way roads is a good picture of modal logic. You stand somewhere and look along the
roads. `□ p` says that `p` is true at every place one road away. `◇ p` says that `p` is true at
some place one road away.

But modal logic has no place names. It can say “one road from here there is an inn”. It cannot say
“this is the harbour”, or “two roads from here I am back where I started”. Hybrid logic adds two
things for this:

* A **nominal** is a name used as a formula. The nominal `i` is true at exactly one place, the one
  with this name. So `i` says “you are at `i`”.
* `@ᵢ φ` says that `φ` is true at the place named `i`, wherever you are now.
-/

namespace HybridLogicTest.Tour

open HybridLogic HybridLogic.Formula
open ModalLogic (Frame)

/-!
# An island with four places

The roads of the island are one-way. Besides roads and names there is one more fact to talk about:
which places have an inn.

```figure
h (0,0) "harbour"
m (1.1,-0.8) "market" "inn" .accent
c (3.1,-0.1) "chapel"
l (1.9,0.9) "lighthouse" "inn" .accent
h -> m
m -> c
c -> l
l -> h
m -> l
caption: The model `island`. Each arrow is a road. The coloured places have an inn.
```
-/

inductive Place
  | harbour | market | chapel | lighthouse
  deriving DecidableEq, Fintype

open Place

/-- `road x y`: a road leads from `x` to `y`. -/
def road : Place → Place → Bool
  | harbour, market | market, chapel | market, lighthouse => true
  | chapel, lighthouse | lighthouse, harbour => true
  | _, _ => false

/-- A model consists of roads, facts and names. Here every place has its own name. -/
def island : Model Place Unit Place where
  frame := ⟨fun x y => road x y⟩
  val x _ := x = market ∨ x = lighthouse
  nom i := i

instance : DecidableRel island.frame.access :=
  fun x y => inferInstanceAs (Decidable (road x y = true))

instance (x : Place) (a : Unit) : Decidable (island.val x a) :=
  inferInstanceAs (Decidable (x = market ∨ x = lighthouse))

/-- The one ordinary fact: there is an inn here. -/
abbrev inn : Formula Unit Place := .atom ()

/-!
Truth in a finite model can be computed, so `decide` proves the following claims.
-/

/-- Not every road from the market leads to an inn, because the chapel has none. -/
example : ¬ Holds island market (.box inn) := by decide

/-- Three roads from the harbour one can be back at the harbour. Modal logic cannot say this,
because it needs a word for the place. -/
example : Holds island harbour (.diamond (.diamond (.diamond (.nom harbour)))) := by
  decide

/-- With `@` the same sentence is true or false for the whole map, wherever one stands: a road
leads from the chapel to the lighthouse, and there is an inn there. -/
example : ∀ x,
    Holds island x (.sat chapel (.diamond (.conj (.nom lighthouse) inn))) := by decide

/-!
# Two maps that look the same without names

Here are two very small islands. On the first, one road leads from the only place back to itself.
On the second, two places are connected by a road in each direction.

```figure
o (0,0) "o"
a (1.8,0) "a"
b (3.2,0) "b"
o -> o
a -> b
b -> a
caption: Left, `loopFrame` from the library. Right, `thereAndBack`.
```

A traveller who sees only the facts at each place notices no difference. On both islands there is
one road to take, and then again one, and so on. Fold `a` and `b` together onto `o`. Then each road
on the right becomes the road on the left, and the road at `o` comes from a road at `a` and from one
at `b`. Such a folding is called a **bounded morphism**. It never changes the truth of a modal
formula.
-/

/-- Two places, each with a road to the other one only. -/
def thereAndBack : Frame Bool := ⟨fun x y => y = !x⟩

/-- Folding both places onto the loop is a bounded morphism. -/
theorem fold : IsBoundedMorphism thereAndBack loopFrame fun _ => () :=
  ⟨fun _ => trivial, fun {x _} _ => ⟨!x, rfl, rfl⟩⟩

/-- So a modal formula that is valid on the second island is valid on the first. -/
example (φ : ModalLogic.Formula Unit) (h : ModalLogic.Valid thereAndBack φ) :
    ModalLogic.Valid loopFrame φ :=
  valid_of_cover (fun _ => ⟨_, fold, true, rfl⟩) h

/-!
But the islands do differ. On the second one, no road leads back to its own start. This property
of a map is called **irreflexivity**. No modal formula expresses it, and no set of modal formulas
does so either: whatever is valid on the second island is valid on the first.
-/

example : ¬ ModallyDefinable Unit Irreflexive :=
  not_modallyDefinable (F := thereAndBack) (G := loopFrame)
    (fun x (h : x = !x) => by cases x <;> cases h) (fun h => h () trivial)
    fun _ => ⟨_, fold, true, rfl⟩

/-!
With a name it takes one short formula: `i → ¬◇i`, “if this is `i`, then no road leads to `i`”. It
is valid on a map, for every way to give the name `i` to a place, exactly if no road leads back to
its own start.
-/

example (i : Place) (World : Type) (F : Frame World) :
    ValidOn F (.imp (.nom i) (neg (.diamond (.nom i))) : Formula Unit Place) ↔
      Irreflexive F :=
  defines_irreflexive i World F

/-!
# Eight shapes, eight formulas

The formula `i → ¬◇i` contains names and no other facts. Such formulas are called **pure**. The
library proves for each of these properties that the pure formula defines it, and whether modal
logic could have done it too:

| Roads are | which means | Pure formula | Modal logic |
| --- | --- | --- | --- |
| reflexive | each place has a road to itself | `i → ◇i` | yes |
| transitive | two roads can be replaced by one | `◇◇i → ◇i` | yes |
| irreflexive | no place has a road to itself | `i → ¬◇i` | no |
| asymmetric | no road has a road back | `i → ¬◇◇i` | no |
| antisymmetric | only a loop has a road back | `i → □(◇i → i)` | no |
| intransitive | two roads can never be replaced by one | `◇◇i → ¬◇i` | no |
| universal | roads lead from everywhere to everywhere | `◇i` | no |
| trichotomous | two different places are joined by a road | `@ⱼ◇i ∨ @ⱼi ∨ @ᵢ◇j` | no |

On our island no road has a road back. But the way from the market to the lighthouse by the chapel
can be replaced by one road. The formulas find out both. Validity on a finite map, with finitely
many names and facts, is decided by trying all cases.
-/

/-- One name and no other facts are enough for this question. -/
abbrev i : Formula Empty Unit := .nom ()

/-- No road has a road back. -/
example : ValidOn island.frame (.imp i (neg (.diamond (.diamond i)))) := by decide

/-- It is not true that two roads can never be replaced by one. -/
example :
    ¬ ValidOn island.frame (.imp (.diamond (.diamond i)) (neg (.diamond i))) := by
  decide

/-!
# If every place has a name, one map is enough

“Valid” speaks about all facts that could hold and all ways to give names. That is much to check.
For pure formulas there is a shortcut. If every place already has a name, it is enough to look at
the one model at hand, and to put other names into the formula in all possible ways.
-/

example {World : Type} {M : Model World Unit Place} (named : IsNamed M)
    {φ : Formula Unit Place} (pure : IsPure φ)
    (h : ∀ (σ : Place → Place) (x : World), Holds M x (rename σ φ)) :
    ValidOn M.frame φ :=
  pure.validOn_of_isNamed named h

/-!
The word “pure” is needed. On a map where every place has an inn, the formula `inn` is true
everywhere, and there is no name in it to replace. But it is not valid, since the inns could close.

# Proving with a fresh name

How does one prove that something holds at *every* place one road away from `i`? As in ordinary
mathematics: take any such place, give it a new name `j`, and prove it for `j`. This is a rule of
the proof system `Proves`, called BG: from `@ᵢ ◇j → @ⱼ φ` infer `@ᵢ □φ`. The name `j` must be new,
so it must not occur in `φ`. A second rule, Name, says: if `φ` holds at a place with a new name,
then it holds everywhere.

The system is **sound**: what it derives is valid on every map on which the extra axioms `Λ` are
valid. So, with the formulas `i → ¬◇i` as axioms, all theorems are true of all irreflexive maps.
-/

example {Λ : Set (Formula Unit Place)} {φ : Formula Unit Place} (h : Proves Λ φ)
    {World : Type} {F : Frame World} (hF : ∀ ψ ∈ Λ, ValidOn F ψ) : ValidOn F φ :=
  h.sound hF

/-!
Names do not disturb what was there before: `validOn_ofModal` says that a formula without names is
valid on a map in hybrid logic exactly if it is valid there in modal logic. And hybrid logic is
still a part of first-order logic: `translate` turns every formula into one of Mathlib's
first-order formulas, and the library obtains `compactness` from this.
-/

end HybridLogicTest.Tour
