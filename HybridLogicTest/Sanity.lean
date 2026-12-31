/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import HybridLogic

/-! Each definition holds in one case and fails in another, and the hypotheses of the main
theorems can be satisfied together. -/

namespace HybridLogicTest.Sanity

open HybridLogic HybridLogic.Formula
open ModalLogic (Frame Valuation)

/-! ### Frame conditions -/

example : Irreflexive natFrame ∧ ¬ Irreflexive loopFrame :=
  ⟨fun _ => Nat.lt_irrefl _, fun h => h () trivial⟩

example : Asymmetric natFrame ∧ ¬ Asymmetric fullFrame :=
  ⟨fun _ _ => Nat.lt_asymm, fun h => h true false trivial trivial⟩

/-- Antisymmetry allows loops, and asymmetry does not. -/
example : Antisymmetric twoLoops ∧ ¬ Asymmetric twoLoops ∧ ¬ Antisymmetric fullFrame :=
  ⟨fun _ _ h _ => h, fun h => h true true rfl rfl,
    fun h => Bool.false_ne_true (h false true trivial trivial)⟩

example : Universal fullFrame ∧ ¬ Universal twoLoops ∧ ¬ Universal natFrame :=
  ⟨fun _ _ => trivial, fun h => Bool.false_ne_true (h false true),
    fun h => Nat.lt_irrefl 0 (h 0 0)⟩

example : Trichotomous natFrame ∧ ¬ Trichotomous twoLoops :=
  ⟨Nat.lt_trichotomy, fun h => by simpa [twoLoops] using h false true⟩

example : Intransitive (⟨fun n m => m = n + 1⟩ : Frame ℕ) ∧ ¬ Intransitive natFrame :=
  ⟨fun _ _ _ (h : _ = _) (h' : _ = _) (h'' : _ = _) => by omega,
    fun h => h 0 1 2 (by simp [natFrame]) (by simp [natFrame]) (by simp [natFrame])⟩

/-- With only one nominal the formula for trichotomy says less: the assumption that the nominals
are different is needed. -/
example : ValidOn twoLoops (.disj (.sat () (.diamond (.nom ())))
    (.disj (.sat () (.nom ())) (.sat () (.diamond (.nom ())))) : Formula Unit Unit) ∧
    ¬ Trichotomous twoLoops := by
  refine ⟨fun V g w => ?_, fun h => by simpa [twoLoops] using h false true⟩
  simp

/-! ### Pure formulas -/

example : IsPure (.sat 0 (.box (.nom 1)) : Formula Unit ℕ) ∧
    ¬ IsPure (.imp (.nom 0) (.atom ()) : Formula Unit ℕ) :=
  ⟨trivial, fun h => h.2⟩

/-- A model with one name for its two worlds is not named. -/
example : ¬ IsNamed (⟨fullFrame, fun _ _ => False, fun _ => false⟩ : Model Bool Unit Unit) :=
  fun h => let ⟨_, h⟩ := h true; Bool.false_ne_true h

/-- The theorem on named models needs a pure formula: here the atom is true everywhere in a named
model, but it is not valid on the frame. -/
example : ∃ M : Model Unit Unit Unit, IsNamed M ∧
    (∀ (σ : Unit → Unit) w, Holds M w (rename σ (.atom ()))) ∧
    ¬ ValidOn M.frame (.atom () : Formula Unit Unit) :=
  ⟨⟨loopFrame, fun _ _ => True, fun _ => ()⟩, fun _ => ⟨(), rfl⟩, fun _ _ => trivial,
    fun h => h (fun _ _ => False) (fun _ => ()) ()⟩

/-- It also needs that every world has a name: `◇i` is true everywhere if `i` names a world that all
worlds see, although not every world sees every world. -/
example : ∃ M : Model Bool Unit Unit,
    (∀ (σ : Unit → Unit) w, Holds M w (rename σ (.diamond (.nom ())))) ∧
    ¬ ValidOn M.frame (.diamond (.nom ()) : Formula Unit Unit) :=
  ⟨⟨⟨fun _ v => v = true⟩, fun _ _ => False, fun _ => true⟩, fun _ _ => ⟨true, rfl, rfl⟩,
    fun h => let ⟨_, h, h'⟩ := h (fun _ _ => False) (fun _ => false) true
      Bool.false_ne_true (h'.symm.trans h)⟩

/-- Its hypotheses are satisfiable. -/
example : ValidOn loopFrame (.diamond (.nom ()) : Formula Unit Unit) :=
  IsPure.validOn_of_isNamed (M := ⟨loopFrame, fun _ _ => False, fun _ => ()⟩)
    (fun _ => ⟨(), rfl⟩) trivial fun _ _ => ⟨(), trivial, rfl⟩

/-! ### Definability -/

example : ModallyDefinable Unit fun _ => True :=
  ⟨∅, fun _ _ => by simp⟩

/-- Two worlds that see nothing. -/
def twoDead : Frame Bool := ⟨fun _ _ => False⟩

/-- Preservation under bounded morphisms needs the condition `back`: here the map only preserves
accessibility, and `□⊥` is lost. -/
example : (∀ w v, twoDead.access w v → loopFrame.access () ()) ∧
    ModalLogic.Valid twoDead (.box (.falsum : ModalLogic.Formula Unit)) ∧
    ¬ ModalLogic.Valid loopFrame (.box (.falsum : ModalLogic.Formula Unit)) :=
  ⟨fun _ _ _ => trivial, fun _ _ _ h => h.elim, fun h => h (fun _ _ => True) () () trivial⟩

/-! ### Occurrence -/

/-- The index of `@` counts as an occurrence. -/
example : OccursNom 0 (.sat 0 (.nom 1) : Formula Unit ℕ) ∧
    ¬ OccursNom 2 (.sat 0 (.nom 1) : Formula Unit ℕ) := by
  simp [OccursNom]

/-! ### Bisimulations -/

/-- Equality is a hybrid bisimulation, on every model. -/
example {World Atom Nom : Type} (M : Model World Atom Nom) : Bisimulation M M (· = ·) where
  atom h _ := h ▸ Iff.rfl
  nom h _ := h ▸ Iff.rfl
  named _ := rfl
  forth h hv := ⟨_, h ▸ hv, rfl⟩
  back h hv := ⟨_, h ▸ hv, rfl⟩

/-- Without the condition `named`, invariance fails: the relation below satisfies the other
conditions, but `@ᵢ p` has different truth values. -/
example : ∃ (M N : Model Bool Unit Unit) (Z : Bool → Bool → Prop),
    (∀ w w', Z w w' → (∀ a, M.val w a ↔ N.val w' a) ∧ (∀ i, w = M.nom i ↔ w' = N.nom i) ∧
      (∀ v, ¬ M.frame.access w v) ∧ ∀ v, ¬ N.frame.access w' v) ∧ Z true true ∧
    ¬ (Holds M true (.sat () (.atom ())) ↔ Holds N true (.sat () (.atom ()))) := by
  refine ⟨⟨⟨fun _ _ => False⟩, fun w _ => w = false, fun _ => false⟩,
    ⟨⟨fun _ _ => False⟩, fun _ _ => False, fun _ => false⟩, fun w w' => w = true ∧ w' = true,
    ?_, ⟨rfl, rfl⟩, ?_⟩
  · rintro _ _ ⟨rfl, rfl⟩
    simp
  · simp

/-! ### Derivability -/

/-- The side condition of the rule Name is needed: `@ᵢ i` is a theorem and `i` is not. -/
example : Proves ∅ (.sat 0 (.nom 0) : Formula Unit ℕ) ∧ ¬ Proves ∅ (.nom 0 : Formula Unit ℕ) :=
  ⟨.ref 0, fun h => Bool.false_ne_true
    (h.sound (F := fullFrame) (by simp) (fun _ _ => False) (fun _ => true) false)⟩

/-- The side condition of the rule BG is needed as well: `@ᵢ ◇j → @ⱼ j` is a theorem and `@ᵢ □j` is
not. -/
example : Proves ∅ (.imp (.sat 0 (.diamond (.nom 1))) (.sat 1 (.nom 1)) : Formula Unit ℕ) ∧
    ¬ Proves ∅ (.sat 0 (.box (.nom 1)) : Formula Unit ℕ) :=
  ⟨(Proves.ref 1).of₁ fun _ hv h => (hv.imp_iff _ _).mpr fun _ => h, fun h =>
    Bool.false_ne_true (h.sound (F := fullFrame) (by simp) (fun _ _ => False) (fun _ => true) true
      false trivial)⟩

/-- The two nominals of BG must be different: `@ᵢ ◇i → @ᵢ ◇⊤` is valid and `@ᵢ □◇⊤` is not. -/
example : (∀ (World : Type) (F : Frame World), ValidOn F (.imp (.sat 0 (.diamond (.nom 0)))
      (.sat 0 (.diamond .verum)) : Formula Unit ℕ)) ∧
    ¬ ValidOn (⟨fun w v => w = false ∧ v = true⟩ : Frame Bool)
      (.sat 0 (.box (.diamond .verum)) : Formula Unit ℕ) := by
  constructor
  · rintro World F V g w ⟨v, hv, -⟩
    exact ⟨v, hv, id⟩
  · intro h
    obtain ⟨_, h, _⟩ := h (fun _ _ => False) (fun _ => false) false true ⟨rfl, rfl⟩
    exact Bool.false_ne_true h.1.symm

/-- In the rule for diamonds the nominal `j` must not occur in the side formula:
`@ᵢ ◇j ∧ @ⱼ p → @ᵢ ◇j` is valid, but `@ᵢ ◇p → @ᵢ ◇j` is not. -/
example : (∀ (World : Type) (F : Frame World), ValidOn F (.imp (.conj (.sat 0 (.diamond (.nom 1)))
      (.sat 1 (.atom ()))) (.sat 0 (.diamond (.nom 1))) : Formula Unit ℕ)) ∧
    ¬ ValidOn (⟨fun _ v => v = true⟩ : Frame Bool)
      (.imp (.sat 0 (.diamond (.atom ()))) (.sat 0 (.diamond (.nom 1))) : Formula Unit ℕ) := by
  refine ⟨fun World F V g w h => ((holds_conj ..).mp h).1, fun h => ?_⟩
  obtain ⟨v, hv, hv'⟩ := h (fun _ _ => True) (fun _ => false) false ⟨true, rfl, trivial⟩
  exact Bool.false_ne_true (hv'.symm.trans hv)

/-- The system for irreflexive frames is consistent and proves more than the basic one. -/
example : let Λ : Set (Formula Unit ℕ) := Set.range fun i => .imp (.nom i) (neg (.diamond (.nom i)))
    Proves Λ (.imp (.nom 0) (neg (.diamond (.nom 0)))) ∧ ¬ Proves Λ .falsum ∧
      ¬ Proves ∅ (.imp (.nom 0) (neg (.diamond (.nom 0))) : Formula Unit ℕ) :=
  ⟨.ax ⟨0, rfl⟩, fun h => h.valid_of_irreflexive (F := natFrame) (fun _ => Nat.lt_irrefl _)
    (fun _ _ => False) (fun _ => 0) 0, not_proves_irreflexive 0⟩

end HybridLogicTest.Sanity
