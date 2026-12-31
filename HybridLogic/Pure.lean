/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import HybridLogic.Formula
public import Mathlib.Data.Set.Image
public import Mathlib.Tactic.Choose
public import ModalLogic.Correspondence

/-!
# Pure formulas and frame definability

A pure formula has nominals but no atoms. Some pure formulas define frame conditions that no set of
modal formulas defines: irreflexivity, asymmetry, antisymmetry, intransitivity, universality and
trichotomy. For the negative half, modal validity is preserved when a frame is covered by images of
bounded morphisms, and each of the conditions is lost in this way.

## Main definitions

* `HybridLogic.IsPure`: formulas without atoms.
* `HybridLogic.Defines`, `HybridLogic.ModallyDefinable`: definability of a frame condition by one
  hybrid formula, and by a set of modal formulas.
* `HybridLogic.IsBoundedMorphism`: bounded morphisms between frames.
* `HybridLogic.IsNamed`: every world has a name.

## Main statements

* `HybridLogic.defines_irreflexive`, `HybridLogic.defines_asymmetric`,
  `HybridLogic.defines_antisymmetric`, and others: definitions by pure formulas.
* `HybridLogic.not_modallyDefinable_irreflexive`,
  `HybridLogic.not_modallyDefinable_asymmetric`,
  `HybridLogic.not_modallyDefinable_antisymmetric`, and others: no modal definition.
* `HybridLogic.IsPure.validOn_of_isNamed`: if every world of a model has a name, and all instances
  of a pure formula are true in the model, then the formula is valid on the frame.

## References

* P. Blackburn, M. de Rijke and Y. Venema, *Modal Logic*, 2001, sections 3.3 and 7.3
* R. I. Goldblatt and S. K. Thomason, *Axiomatic classes in propositional modal logic*, 1975
-/

@[expose] public section

universe u v w

namespace HybridLogic

open ModalLogic (Frame Valuation)
open Formula

variable {World : Type u} {World' : Type*} {Atom : Type v} {Nom : Type w}

/-- A pure formula contains no atoms. -/
def IsPure : Formula Atom Nom → Prop
  | .atom _ => False
  | .nom _ => True
  | .falsum => True
  | .imp φ ψ => IsPure φ ∧ IsPure ψ
  | .box φ => IsPure φ
  | .diamond φ => IsPure φ
  | .sat _ φ => IsPure φ

/-- No atom occurs in a pure formula. -/
theorem IsPure.not_occursAtom {φ : Formula Atom Nom} (h : IsPure φ) (a : Atom) :
    ¬ OccursAtom a φ := by
  induction φ with
  | atom b => exact h.elim
  | nom i => exact id
  | falsum => exact id
  | imp φ ψ ih₁ ih₂ => exact fun ho => ho.elim (ih₁ h.1) (ih₂ h.2)
  | box φ ih => exact ih h
  | diamond φ ih => exact ih h
  | sat i φ ih => exact ih h

/-- The truth of a pure formula does not depend on the valuation of the atoms. -/
theorem IsPure.holds_iff {φ : Formula Atom Nom} (h : IsPure φ) (F : Frame World)
    (V V' : Valuation World Atom) (g : Nom → World) (w : World) :
    Holds ⟨F, V, g⟩ w φ ↔ Holds ⟨F, V', g⟩ w φ :=
  holds_congr (fun a ha => (h.not_occursAtom a ha).elim) (fun _ _ => rfl) w

/-- In a named model every world is the world of some nominal. -/
def IsNamed (M : Model World Atom Nom) : Prop :=
  ∀ w, ∃ i, M.nom i = w

/-- **Pure formulas in named models.** If every world has a name, and every formula that results
from the pure formula `φ` by renaming nominals is true throughout the model, then `φ` is valid on
the frame of the model. For formulas with atoms this fails. -/
theorem IsPure.validOn_of_isNamed {M : Model World Atom Nom} (hM : IsNamed M)
    {φ : Formula Atom Nom} (hφ : IsPure φ) (h : ∀ (σ : Nom → Nom) w, Holds M w (rename σ φ)) :
    ValidOn M.frame φ := by
  intro V g w
  choose σ hσ using fun i => hM (g i)
  have := (holds_rename σ M.frame M.val M.nom w φ).mp (h σ w)
  rw [show M.nom ∘ σ = g from funext hσ] at this
  exact (hφ.holds_iff M.frame M.val V g w).mp this

/-! ### Definitions by pure formulas -/

/-- The hybrid formula `φ` is valid on exactly the frames with the property `P`, over all types of
worlds in the universe `u`. -/
def Defines (φ : Formula Atom Nom) (P : ∀ {World : Type u}, Frame World → Prop) : Prop :=
  ∀ (World : Type u) (F : Frame World), ValidOn F φ ↔ P F

/-- No world sees itself. -/
def Irreflexive (F : Frame World) : Prop := ∀ w, ¬ F.access w w

/-- No two worlds see each other, and no world sees itself. -/
def Asymmetric (F : Frame World) : Prop := ∀ w v, F.access w v → ¬ F.access v w

/-- Two worlds that see each other are equal. -/
def Antisymmetric (F : Frame World) : Prop := ∀ w v, F.access w v → F.access v w → w = v

/-- Two steps of accessibility never amount to one. -/
def Intransitive (F : Frame World) : Prop :=
  ∀ w v u, F.access w v → F.access v u → ¬ F.access w u

/-- Every world sees every world. -/
def Universal (F : Frame World) : Prop := ∀ w v, F.access w v

/-- Of two different worlds, one sees the other. -/
def Trichotomous (F : Frame World) : Prop := ∀ w v, F.access w v ∨ w = v ∨ F.access v w

section Definitions

variable (i j : Nom)

/-- `i → ◇i` defines reflexivity. The scheme T does this as well. -/
theorem defines_reflexive :
    Defines.{u} (.imp (.nom i) (.diamond (.nom i)) : Formula Atom Nom) Frame.Reflexive := by
  refine fun World F => ⟨fun h w => ?_, ?_⟩
  · obtain ⟨v, hv, rfl⟩ := h (fun _ _ => False) (fun _ => w) w rfl
    exact hv
  · rintro h V g _ rfl
    exact ⟨g i, h _, rfl⟩

/-- `◇◇i → ◇i` defines transitivity. The scheme 4 does this as well. -/
theorem defines_transitive : Defines.{u}
    (.imp (.diamond (.diamond (.nom i))) (.diamond (.nom i)) : Formula Atom Nom)
    Frame.Transitive := by
  refine fun World F => ⟨fun h w v u hwv hvu => ?_, ?_⟩
  · obtain ⟨_, hx, rfl⟩ := h (fun _ _ => False) (fun _ => u) w ⟨v, hwv, u, hvu, rfl⟩
    exact hx
  · rintro h V g w ⟨v, hwv, _, hvu, rfl⟩
    exact ⟨g i, h _ _ _ hwv hvu, rfl⟩

/-- `i → ¬◇i` defines irreflexivity. -/
theorem defines_irreflexive :
    Defines.{u} (.imp (.nom i) (neg (.diamond (.nom i))) : Formula Atom Nom) Irreflexive := by
  refine fun World F => ⟨fun h w hw => ?_, ?_⟩
  · exact h (fun _ _ => False) (fun _ => w) w rfl ⟨w, hw, rfl⟩
  · rintro h V g _ rfl ⟨_, hv, rfl⟩
    exact h _ hv

/-- `i → ¬◇◇i` defines asymmetry. -/
theorem defines_asymmetric : Defines.{u}
    (.imp (.nom i) (neg (.diamond (.diamond (.nom i)))) : Formula Atom Nom) Asymmetric := by
  refine fun World F => ⟨fun h w v hwv hvw => ?_, ?_⟩
  · exact h (fun _ _ => False) (fun _ => w) w rfl ⟨v, hwv, w, hvw, rfl⟩
  · rintro h V g _ rfl ⟨v, hv, _, hv', rfl⟩
    exact h _ _ hv hv'

/-- `i → □(◇i → i)` defines antisymmetry. -/
theorem defines_antisymmetric : Defines.{u}
    (.imp (.nom i) (.box (.imp (.diamond (.nom i)) (.nom i))) : Formula Atom Nom)
    Antisymmetric := by
  refine fun World F => ⟨fun h w v hwv hvw => ?_, ?_⟩
  · exact (h (fun _ _ => False) (fun _ => w) w rfl v hwv ⟨w, hvw, rfl⟩).symm
  · rintro h V g _ rfl v hv ⟨_, hv', rfl⟩
    exact (h _ _ hv hv').symm

/-- `◇◇i → ¬◇i` defines intransitivity. -/
theorem defines_intransitive : Defines.{u}
    (.imp (.diamond (.diamond (.nom i))) (neg (.diamond (.nom i))) : Formula Atom Nom)
    Intransitive := by
  refine fun World F => ⟨fun h w v u hwv hvu hwu => ?_, ?_⟩
  · exact h (fun _ _ => False) (fun _ => u) w ⟨v, hwv, u, hvu, rfl⟩ ⟨u, hwu, rfl⟩
  · rintro h V g w ⟨v, hwv, _, hvu, rfl⟩ ⟨_, hwu, rfl⟩
    exact h _ _ _ hwv hvu hwu

/-- `◇i` defines universality. -/
theorem defines_universal :
    Defines.{u} (.diamond (.nom i) : Formula Atom Nom) Universal := by
  refine fun World F => ⟨fun h w v => ?_, fun h V g w => ⟨g i, h _ _, rfl⟩⟩
  obtain ⟨_, hx, rfl⟩ := h (fun _ _ => False) (fun _ => v) w
  exact hx

/-- `@ⱼ ◇i ∨ @ⱼ i ∨ @ᵢ ◇j` defines trichotomy, for two different nominals. -/
theorem defines_trichotomous (hij : i ≠ j) : Defines.{u}
    (.disj (.sat j (.diamond (.nom i))) (.disj (.sat j (.nom i)) (.sat i (.diamond (.nom j)))) :
      Formula Atom Nom) Trichotomous := by
  classical
  refine fun World F => ⟨fun h w v => ?_, fun h V g w => ?_⟩
  · have := h (fun _ _ => False) (fun k => if k = i then v else w) w
    simpa [hij.symm] using this
  · simpa using h (g j) (g i)

end Definitions

/-! ### No modal definition -/

/-- Some set of modal formulas is valid on exactly the frames with the property `P`. Only frames
with worlds in `Type` are considered, which makes the negative results stronger. -/
def ModallyDefinable (Atom : Type v) (P : ∀ {World : Type}, Frame World → Prop) : Prop :=
  ∃ Γ : Set (ModalLogic.Formula Atom), ∀ (World : Type) (F : Frame World),
    (∀ φ ∈ Γ, ModalLogic.Valid F φ) ↔ P F

/-- A bounded morphism preserves accessibility, and every step from an image `f w` lifts to a step
from `w`. -/
structure IsBoundedMorphism (F : Frame World) (G : Frame World') (f : World → World') : Prop where
  /-- Accessibility is preserved. -/
  forth : ∀ {w v}, F.access w v → G.access (f w) (f v)
  /-- Steps from images lift. -/
  back : ∀ {w v'}, G.access (f w) v' → ∃ v, F.access w v ∧ f v = v'

/-- Bounded morphisms preserve and reflect the truth of modal formulas. -/
theorem IsBoundedMorphism.holds_iff {F : Frame World} {G : Frame World'} {f : World → World'}
    (hf : IsBoundedMorphism F G f) (V : Valuation World' Atom) (w : World)
    (φ : ModalLogic.Formula Atom) :
    ModalLogic.Holds G V (f w) φ ↔ ModalLogic.Holds F (fun w => V (f w)) w φ := by
  induction φ generalizing w with
  | atom a => rfl
  | falsum => rfl
  | imp φ ψ ih₁ ih₂ => exact imp_congr (ih₁ w) (ih₂ w)
  | box φ ih =>
    refine ⟨fun h v hv => (ih v).mp (h _ (hf.forth hv)), fun h v' hv' => ?_⟩
    obtain ⟨v, hv, rfl⟩ := hf.back hv'
    exact (ih v).mpr (h v hv)
  | diamond φ ih =>
    constructor
    · rintro ⟨v', hv', h⟩
      obtain ⟨v, hv, rfl⟩ := hf.back hv'
      exact ⟨v, hv, (ih v).mp h⟩
    · exact fun ⟨v, hv, h⟩ => ⟨f v, hf.forth hv, (ih v).mpr h⟩

/-- If every world of `G` lies in the image of a bounded morphism from `F`, then what is valid on
`F` is valid on `G`. This covers surjective bounded morphisms and disjoint unions of copies. -/
theorem valid_of_cover {F : Frame World} {G : Frame World'}
    (h : ∀ w', ∃ f, IsBoundedMorphism F G f ∧ ∃ w, f w = w') {φ : ModalLogic.Formula Atom}
    (hφ : ModalLogic.Valid F φ) : ModalLogic.Valid G φ := by
  intro V w'
  obtain ⟨f, hf, w, rfl⟩ := h w'
  exact (hf.holds_iff V w φ).mpr (hφ _ w)

/-- A property that `F` has and `G` lacks is not modally definable, if `G` is covered by bounded
morphisms from `F`. -/
theorem not_modallyDefinable {P : ∀ {World : Type}, Frame World → Prop} {W W' : Type}
    {F : Frame W} {G : Frame W'} (hF : P F) (hG : ¬ P G)
    (h : ∀ w', ∃ f, IsBoundedMorphism F G f ∧ ∃ w, f w = w') : ¬ ModallyDefinable Atom P :=
  fun ⟨_, hΓ⟩ => hG ((hΓ W' G).mp fun φ hφ => valid_of_cover h ((hΓ W F).mpr hF φ hφ))

/-- The natural numbers, each of which sees the larger ones. -/
def natFrame : Frame ℕ := ⟨fun n m => n < m⟩

/-- A single world that sees itself. -/
def loopFrame : Frame Unit := ⟨fun _ _ => True⟩

/-- Two worlds that see themselves and each other. -/
def fullFrame : Frame Bool := ⟨fun _ _ => True⟩

/-- Two worlds that see only themselves. -/
def twoLoops : Frame Bool := ⟨fun w v => w = v⟩

/-- The natural numbers with their strict order are mapped onto the single reflexive world by a
bounded morphism. -/
theorem isBoundedMorphism_natFrame_loop : IsBoundedMorphism natFrame loopFrame fun _ => () :=
  ⟨fun _ => trivial, fun {w _} _ => ⟨w + 1, Nat.lt_succ_self w, rfl⟩⟩

/-- **Irreflexivity is not modally definable.** The natural numbers with `<` are irreflexive, and
mapping all of them to one reflexive point is a bounded morphism. -/
theorem not_modallyDefinable_irreflexive : ¬ ModallyDefinable Atom Irreflexive :=
  not_modallyDefinable (F := natFrame) (G := loopFrame) (fun _ => Nat.lt_irrefl _)
    (fun h => h () trivial) fun _ => ⟨_, isBoundedMorphism_natFrame_loop, 0, rfl⟩

/-- Asymmetry is not modally definable. -/
theorem not_modallyDefinable_asymmetric : ¬ ModallyDefinable Atom Asymmetric :=
  not_modallyDefinable (F := natFrame) (G := loopFrame) (fun _ _ => Nat.lt_asymm)
    (fun h => h () () trivial trivial) fun _ => ⟨_, isBoundedMorphism_natFrame_loop, 0, rfl⟩

/-- Antisymmetry is not modally definable. The natural numbers map onto two worlds that see each
other, by parity. -/
theorem not_modallyDefinable_antisymmetric : ¬ ModallyDefinable Atom Antisymmetric := by
  refine not_modallyDefinable (F := natFrame) (G := fullFrame)
    (fun _ _ h h' => (Nat.lt_asymm h h').elim)
    (fun h => Bool.false_ne_true (h false true trivial trivial))
    fun b => ⟨fun n => decide (n % 2 = 1),
      ⟨fun _ => trivial, fun {w b} _ => ⟨2 * (w + 1) + b.toNat, ?_, ?_⟩⟩, b.toNat, ?_⟩
  · change w < 2 * (w + 1) + b.toNat
    omega
  · cases b <;> simp [Nat.add_mod]
  · cases b <;> rfl

/-- Intransitivity is not modally definable. The natural numbers with the successor relation map to
one reflexive point. -/
theorem not_modallyDefinable_intransitive : ¬ ModallyDefinable Atom Intransitive :=
  not_modallyDefinable (F := (⟨fun n m => m = n + 1⟩ : Frame ℕ)) (G := loopFrame)
    (fun w v u (h : v = w + 1) (h' : u = v + 1) (h'' : u = w + 1) => by omega)
    (fun h => h () () () trivial trivial trivial)
    fun _ => ⟨fun _ => (), ⟨fun _ => trivial, fun {w _} _ => ⟨w + 1, rfl, rfl⟩⟩, 0, rfl⟩

/-- The single reflexive world is mapped onto each part of two separate loops by a bounded morphism.
-/
theorem isBoundedMorphism_twoLoops (b : Bool) :
    IsBoundedMorphism loopFrame twoLoops fun _ => b :=
  ⟨fun _ => rfl, fun h => ⟨(), trivial, h⟩⟩

/-- Universality is not modally definable: two reflexive points side by side validate what one
reflexive point validates. -/
theorem not_modallyDefinable_universal : ¬ ModallyDefinable Atom Universal :=
  not_modallyDefinable (F := loopFrame) (G := twoLoops) (fun _ _ => trivial)
    (fun h => Bool.false_ne_true (h false true))
    fun b => ⟨_, isBoundedMorphism_twoLoops b, (), rfl⟩

/-- Trichotomy is not modally definable. -/
theorem not_modallyDefinable_trichotomous : ¬ ModallyDefinable Atom Trichotomous :=
  not_modallyDefinable (F := loopFrame) (G := twoLoops) (fun _ _ => .inl trivial)
    (fun h => by simpa [twoLoops] using h false true)
    fun b => ⟨_, isBoundedMorphism_twoLoops b, (), rfl⟩

end HybridLogic
