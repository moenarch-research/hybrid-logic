/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ModalLogic.Formula
public import Mathlib.Tactic.Tauto
public import Mathlib.Logic.Function.Basic

/-!
# Hybrid logic with nominals and satisfaction operators

The language `H(@)` extends modal logic by nominals and by the operators `@ᵢ`. A nominal is a
formula that is true at exactly one world, the world that it names. `@ᵢ φ` says that `φ` is true at
the world named by `i`.

A model consists of a frame from `ModalLogic`, a valuation of the atoms, and a function that gives
each nominal its world. That each nominal is true at exactly one world is thus built into the type
of models.

## Main definitions

* `HybridLogic.Formula`, `HybridLogic.Model`, `HybridLogic.Holds`: syntax and truth.
* `HybridLogic.ValidOn`: truth at all worlds of a frame, for all valuations and all ways to name
  worlds.
* `HybridLogic.ofModal`: the inclusion of modal formulas.
* `HybridLogic.OccursNom`, `HybridLogic.rename`: occurrence and renaming of nominals.

## Main statements

* `HybridLogic.validOn_selfDual`, `HybridLogic.validOn_agree`, `HybridLogic.validOn_back`,
  `HybridLogic.validOn_intro`, `HybridLogic.validOn_bridge`: the basic laws of `@`.
* `HybridLogic.holds_congr`: truth depends only on the atoms and nominals that occur.
* `HybridLogic.holds_ofModal`, `HybridLogic.validOn_ofModal`: hybrid logic is conservative over
  modal logic.

## References

* P. Blackburn, M. de Rijke and Y. Venema, *Modal Logic*, 2001, section 7.3
* C. Areces and B. ten Cate, *Hybrid logics*, in *Handbook of Modal Logic*, 2007
-/

@[expose] public section

universe u v w

namespace HybridLogic

open ModalLogic (Frame Valuation)

/-- Formulas of hybrid logic over atoms and nominals. -/
inductive Formula (Atom : Type v) (Nom : Type w) where
  /-- An atomic formula. -/
  | atom : Atom → Formula Atom Nom
  /-- A nominal, true exactly at the world that it names. -/
  | nom : Nom → Formula Atom Nom
  /-- Falsity. -/
  | falsum : Formula Atom Nom
  /-- Implication. -/
  | imp : Formula Atom Nom → Formula Atom Nom → Formula Atom Nom
  /-- Necessity. -/
  | box : Formula Atom Nom → Formula Atom Nom
  /-- Possibility. -/
  | diamond : Formula Atom Nom → Formula Atom Nom
  /-- The satisfaction operator: `sat i φ` is `@ᵢ φ`. -/
  | sat : Nom → Formula Atom Nom → Formula Atom Nom
  deriving Repr, DecidableEq

namespace Formula

variable {Atom : Type v} {Nom : Type w}

/-- Negation: `φ → ⊥`. -/
def neg (φ : Formula Atom Nom) : Formula Atom Nom := .imp φ .falsum

/-- Truth, as `⊥ → ⊥`. -/
def verum : Formula Atom Nom := .imp .falsum .falsum

/-- Conjunction in its classical encoding `¬(φ → ¬ψ)`. -/
def conj (φ ψ : Formula Atom Nom) : Formula Atom Nom := neg (.imp φ (neg ψ))

/-- Disjunction in its classical encoding `¬φ → ψ`. -/
def disj (φ ψ : Formula Atom Nom) : Formula Atom Nom := .imp (neg φ) ψ

/-- Equivalence, as the conjunction of both implications. -/
def iff (φ ψ : Formula Atom Nom) : Formula Atom Nom := conj (.imp φ ψ) (.imp ψ φ)

end Formula

/-- A model of hybrid logic. -/
structure Model (World : Type u) (Atom : Type v) (Nom : Type w) where
  /-- The accessibility relation. -/
  frame : Frame World
  /-- The worlds at which each atom is true. -/
  val : Valuation World Atom
  /-- The world that each nominal names. -/
  nom : Nom → World

variable {World : Type u} {Atom : Type v} {Nom : Type w}

/-- `Holds M w φ`: the formula `φ` is true at the world `w` of `M`. -/
def Holds (M : Model World Atom Nom) (w : World) : Formula Atom Nom → Prop
  | .atom a => M.val w a
  | .nom i => w = M.nom i
  | .falsum => False
  | .imp φ ψ => Holds M w φ → Holds M w ψ
  | .box φ => ∀ v, M.frame.access w v → Holds M v φ
  | .diamond φ => ∃ v, M.frame.access w v ∧ Holds M v φ
  | .sat i φ => Holds M (M.nom i) φ

section Holds

variable (M : Model World Atom Nom) (w : World) (φ ψ : Formula Atom Nom)

@[simp] theorem holds_atom (a : Atom) : Holds M w (.atom a) ↔ M.val w a := Iff.rfl

@[simp] theorem holds_nom (i : Nom) : Holds M w (.nom i) ↔ w = M.nom i := Iff.rfl

@[simp] theorem holds_falsum : Holds M w .falsum ↔ False := Iff.rfl

@[simp] theorem holds_imp : Holds M w (.imp φ ψ) ↔ (Holds M w φ → Holds M w ψ) := Iff.rfl

@[simp] theorem holds_box :
    Holds M w (.box φ) ↔ ∀ v, M.frame.access w v → Holds M v φ := Iff.rfl

@[simp] theorem holds_diamond :
    Holds M w (.diamond φ) ↔ ∃ v, M.frame.access w v ∧ Holds M v φ := Iff.rfl

@[simp] theorem holds_sat (i : Nom) : Holds M w (.sat i φ) ↔ Holds M (M.nom i) φ := Iff.rfl

@[simp] theorem holds_neg : Holds M w φ.neg ↔ ¬ Holds M w φ := Iff.rfl

@[simp] theorem holds_verum : Holds M w .verum := id

@[simp] theorem holds_conj : Holds M w (φ.conj ψ) ↔ Holds M w φ ∧ Holds M w ψ := by
  simp [Formula.conj]

@[simp] theorem holds_disj : Holds M w (φ.disj ψ) ↔ Holds M w φ ∨ Holds M w ψ := by
  simp [Formula.disj, or_iff_not_imp_left]

@[simp] theorem holds_iff : Holds M w (φ.iff ψ) ↔ (Holds M w φ ↔ Holds M w ψ) := by
  simp [Formula.iff, iff_iff_implies_and_implies]

end Holds

/-- `ValidOn F φ`: the formula `φ` is true at every world of `F`, for every valuation of the atoms
and every way to name worlds by nominals. -/
def ValidOn (F : Frame World) (φ : Formula Atom Nom) : Prop :=
  ∀ (V : Valuation World Atom) (g : Nom → World) (w : World), Holds ⟨F, V, g⟩ w φ

/-! ### Laws of the satisfaction operator -/

section Laws

variable (F : Frame World) (i j k : Nom) (φ ψ : Formula Atom Nom)

/-- `@ᵢ` distributes over implication. -/
theorem validOn_satK : ValidOn F (.imp (.sat i (.imp φ ψ)) (.imp (.sat i φ) (.sat i ψ))) :=
  fun _ _ _ h => h

/-- `@ᵢ` is its own dual: `@ᵢ φ ↔ ¬@ᵢ ¬φ`. -/
theorem validOn_selfDual : ValidOn F (.iff (.sat i φ) (.neg (.sat i φ.neg))) := by
  intro V g w
  simp

/-- `@ᵢ i`. -/
theorem validOn_ref : ValidOn F (.sat i (.nom i) : Formula Atom Nom) :=
  fun _ _ _ => rfl

/-- Agreement: `@ᵢ @ⱼ φ ↔ @ⱼ φ`. Only the innermost operator matters. -/
theorem validOn_agree : ValidOn F (.iff (.sat i (.sat j φ)) (.sat j φ)) := by
  intro V g w
  simp

/-- Introduction: `i → (φ ↔ @ᵢ φ)`. -/
theorem validOn_intro : ValidOn F (.imp (.nom i) (.iff φ (.sat i φ))) := by
  intro V g w (hw : w = g i)
  simp [hw]

/-- Back: `◇@ᵢ φ → @ᵢ φ`. -/
theorem validOn_back : ValidOn F (.imp (.diamond (.sat i φ)) (.sat i φ)) :=
  fun _ _ _ ⟨_, _, h⟩ => h

/-- `@ᵢ j → @ⱼ i`. -/
theorem validOn_symm : ValidOn F (.imp (.sat i (.nom j)) (.sat j (.nom i)) : Formula Atom Nom) :=
  fun _ _ _ h => Eq.symm h

/-- Worlds with two names: `@ᵢ j → (@ᵢ φ → @ⱼ φ)`. -/
theorem validOn_nom : ValidOn F (.imp (.sat i (.nom j)) (.imp (.sat i φ) (.sat j φ))) := by
  intro V g w (h : g i = g j)
  simp [h]

/-- Bridge: `◇i ∧ @ᵢ φ → ◇φ`. -/
theorem validOn_bridge :
    ValidOn F (.imp (.conj (.diamond (.nom i)) (.sat i φ)) (.diamond φ)) := by
  intro V g w
  simp only [holds_imp, holds_conj, holds_diamond, holds_nom, holds_sat]
  rintro ⟨⟨v, hwv, rfl⟩, h⟩
  exact ⟨g i, hwv, h⟩

end Laws

/-! ### Occurrence and renaming -/

/-- The nominal `i` occurs in the formula, by itself or as the index of `@ᵢ`. -/
def OccursNom (i : Nom) : Formula Atom Nom → Prop
  | .atom _ => False
  | .nom j => i = j
  | .falsum => False
  | .imp φ ψ => OccursNom i φ ∨ OccursNom i ψ
  | .box φ => OccursNom i φ
  | .diamond φ => OccursNom i φ
  | .sat j φ => i = j ∨ OccursNom i φ

/-- The atom `a` occurs in the formula. -/
def OccursAtom (a : Atom) : Formula Atom Nom → Prop
  | .atom b => a = b
  | .nom _ => False
  | .falsum => False
  | .imp φ ψ => OccursAtom a φ ∨ OccursAtom a ψ
  | .box φ => OccursAtom a φ
  | .diamond φ => OccursAtom a φ
  | .sat _ φ => OccursAtom a φ

/-- **Coincidence.** The truth of a formula depends only on the atoms and nominals that occur
in it. -/
theorem holds_congr {F : Frame World} {V V' : Valuation World Atom} {g g' : Nom → World}
    {φ : Formula Atom Nom} (hV : ∀ a, OccursAtom a φ → ∀ w, V w a ↔ V' w a)
    (hg : ∀ i, OccursNom i φ → g i = g' i) (w : World) :
    Holds ⟨F, V, g⟩ w φ ↔ Holds ⟨F, V', g'⟩ w φ := by
  induction φ generalizing w with
  | atom a => exact hV a rfl w
  | nom i => simp [hg i rfl]
  | falsum => rfl
  | imp φ ψ ih₁ ih₂ =>
    exact imp_congr (ih₁ (fun a h => hV a (.inl h)) (fun i h => hg i (.inl h)) w)
      (ih₂ (fun a h => hV a (.inr h)) (fun i h => hg i (.inr h)) w)
  | box φ ih => exact forall₂_congr fun v _ => ih hV hg v
  | diamond φ ih => exact exists_congr fun v => and_congr_right fun _ => ih hV hg v
  | sat i φ ih =>
    change Holds _ (g i) φ ↔ Holds _ (g' i) φ
    rw [hg i (.inl rfl)]
    exact ih hV (fun j h => hg j (.inr h)) _

/-- Giving a new name to a world does not change the truth of formulas without that nominal. -/
theorem holds_update_iff [DecidableEq Nom] {F : Frame World} {V : Valuation World Atom}
    {g : Nom → World} {i : Nom} {φ : Formula Atom Nom} (hi : ¬ OccursNom i φ) (v w : World) :
    Holds ⟨F, V, Function.update g i v⟩ w φ ↔ Holds ⟨F, V, g⟩ w φ :=
  holds_congr (fun _ _ _ => Iff.rfl)
    (fun j hj => Function.update_of_ne (fun h : j = i => hi (h ▸ hj)) _ _) w

/-- Replace each nominal `i` by `σ i`. -/
def rename {Nom' : Type*} (σ : Nom → Nom') : Formula Atom Nom → Formula Atom Nom'
  | .atom a => .atom a
  | .nom i => .nom (σ i)
  | .falsum => .falsum
  | .imp φ ψ => .imp (rename σ φ) (rename σ ψ)
  | .box φ => .box (rename σ φ)
  | .diamond φ => .diamond (rename σ φ)
  | .sat i φ => .sat (σ i) (rename σ φ)

/-- Renaming the nominals amounts to renaming the worlds. -/
theorem holds_rename {Nom' : Type*} (σ : Nom → Nom') (F : Frame World) (V : Valuation World Atom)
    (g : Nom' → World) (w : World) (φ : Formula Atom Nom) :
    Holds ⟨F, V, g⟩ w (rename σ φ) ↔ Holds ⟨F, V, g ∘ σ⟩ w φ := by
  induction φ generalizing w with
  | atom a => rfl
  | nom i => rfl
  | falsum => rfl
  | imp φ ψ ih₁ ih₂ => exact imp_congr (ih₁ w) (ih₂ w)
  | box φ ih => exact forall₂_congr fun v _ => ih v
  | diamond φ ih => exact exists_congr fun v => and_congr_right fun _ => ih v
  | sat i φ ih => exact ih _

/-! ### Modal logic inside hybrid logic -/

/-- A modal formula as a hybrid formula without nominals. -/
def ofModal : ModalLogic.Formula Atom → Formula Atom Nom
  | .atom a => .atom a
  | .falsum => .falsum
  | .imp φ ψ => .imp (ofModal φ) (ofModal ψ)
  | .box φ => .box (ofModal φ)
  | .diamond φ => .diamond (ofModal φ)

/-- A modal formula keeps its truth value, whatever the nominals name. -/
theorem holds_ofModal (M : Model World Atom Nom) (w : World) (φ : ModalLogic.Formula Atom) :
    Holds M w (ofModal φ) ↔ ModalLogic.Holds M.frame M.val w φ := by
  induction φ generalizing w with
  | atom a => rfl
  | falsum => rfl
  | imp φ ψ ih₁ ih₂ => exact imp_congr (ih₁ w) (ih₂ w)
  | box φ ih => exact forall₂_congr fun v _ => ih v
  | diamond φ ih => exact exists_congr fun v => and_congr_right fun _ => ih v

/-- **Conservativity.** A modal formula is valid on a frame in the sense of hybrid logic exactly
when it is valid in the sense of modal logic. -/
theorem validOn_ofModal (F : Frame World) (φ : ModalLogic.Formula Atom) :
    ValidOn F (ofModal φ : Formula Atom Nom) ↔ ModalLogic.Valid F φ :=
  ⟨fun h V w => (holds_ofModal ⟨F, V, fun _ => w⟩ w φ).mp (h V _ w),
    fun h V g w => (holds_ofModal ⟨F, V, g⟩ w φ).mpr (h V w)⟩

end HybridLogic
