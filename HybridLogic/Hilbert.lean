/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import HybridLogic.Pure

/-!
# A Hilbert system for hybrid logic

The system has the propositional tautologies, the scheme K for the box and for each `@ᵢ`, and the
axioms self-dual, reference, agreement, introduction and back. The rules are modus ponens,
necessitation for the box and for `@ᵢ`, and the two rules Name and BG of Blackburn and ten Cate,
which concern a nominal that does not occur in the conclusion. Axioms are given as schemes, so
there is no rule of substitution. Diamonds are primitive here, and `◇φ ↔ ¬□¬φ` is an axiom as well.

`Proves Λ φ` allows the formulas in `Λ` as additional axioms. Soundness then is about the frames on
which `Λ` is valid. If `Λ` consists of pure formulas, these are the frames that they define.

Blackburn and ten Cate prove that the system is complete, and stays complete for the defined class
of frames when pure formulas are added with all their substitution instances. This is not proved
here. In their setting there are infinitely many nominals, so that a new one is always at hand. The
definition here allows any type of nominals.

Some authors state BG with a diamond and a side formula: from `@ᵢ ◇j ∧ @ⱼ φ → ψ` infer
`@ᵢ ◇φ → ψ`, if `j` differs from `i` and occurs in neither `φ` nor `ψ`. `Proves.bgDiamond` derives
this form from the rule used here.

## Main definitions

* `HybridLogic.Tautology`, `HybridLogic.Proves`: tautologies and derivability.

## Main statements

* `HybridLogic.Proves.sound`: **soundness**.
* `HybridLogic.Proves.satIff`, `HybridLogic.Proves.satSymm`, `HybridLogic.Proves.boxSat`,
  `HybridLogic.Proves.bridge`: derived laws.
* `HybridLogic.Proves.bgDiamond`: the rule BG for diamonds.
* `HybridLogic.not_proves_irreflexive`: the pure formula for irreflexivity is not a theorem of the
  basic system.

## References

* P. Blackburn and B. ten Cate, *Pure extensions, proof rules, and hybrid axiomatics*, Studia
  Logica 84, 2006
* B. ten Cate, *Model theory for extended modal languages*, PhD thesis, University of Amsterdam,
  2005, section 5.1
* C. Areces and B. ten Cate, *Hybrid logics*, in *Handbook of Modal Logic*, 2007
-/

@[expose] public section

universe u v w

namespace HybridLogic

open ModalLogic (Frame Valuation)
open Formula

variable {World : Type u} {Atom : Type v} {Nom : Type w}

/-- An assignment of truth values to hybrid formulas that respects falsity and implication. Atoms,
nominals, boxes, diamonds and formulas `@ᵢ φ` may have any values. -/
structure IsBoolean (v : Formula Atom Nom → Prop) : Prop where
  /-- Falsity is false. -/
  not_falsum : ¬ v .falsum
  /-- An implication is true when truth passes from the antecedent to the consequent. -/
  imp_iff (φ ψ : Formula Atom Nom) : v (.imp φ ψ) ↔ (v φ → v ψ)

/-- Instances of propositional tautologies in the hybrid language. -/
def Tautology (φ : Formula Atom Nom) : Prop :=
  ∀ v, IsBoolean v → v φ

namespace IsBoolean

variable {v : Formula Atom Nom → Prop} (hv : IsBoolean v) (φ ψ : Formula Atom Nom)
include hv

theorem falsum_iff : v .falsum ↔ False := iff_false_intro hv.not_falsum

theorem neg_iff : v φ.neg ↔ ¬ v φ := by
  rw [neg, hv.imp_iff, hv.falsum_iff]

theorem conj_iff : v (φ.conj ψ) ↔ v φ ∧ v ψ := by
  rw [conj, hv.neg_iff, hv.imp_iff, hv.neg_iff]
  tauto

theorem iff_iff : v (φ.iff ψ) ↔ (v φ ↔ v ψ) := by
  rw [Formula.iff, hv.conj_iff, hv.imp_iff, hv.imp_iff]
  tauto

end IsBoolean

/-- Truth at a world is a truth-value assignment. -/
theorem isBoolean_holds (M : Model World Atom Nom) (w : World) : IsBoolean (Holds M w) :=
  ⟨id, fun _ _ => Iff.rfl⟩

/-- Derivability from the additional axioms `Λ`. -/
inductive Proves (Λ : Set (Formula Atom Nom)) : Formula Atom Nom → Prop
  /-- The additional axioms. -/
  | ax {φ : Formula Atom Nom} : φ ∈ Λ → Proves Λ φ
  /-- Propositional tautologies. -/
  | taut {φ : Formula Atom Nom} : Tautology φ → Proves Λ φ
  /-- `□(φ → ψ) → (□φ → □ψ)`. -/
  | boxK (φ ψ : Formula Atom Nom) : Proves Λ (.imp (.box (.imp φ ψ)) (.imp (.box φ) (.box ψ)))
  /-- `◇φ ↔ ¬□¬φ`. -/
  | dual (φ : Formula Atom Nom) : Proves Λ (.iff (.diamond φ) (.neg (.box φ.neg)))
  /-- `@ᵢ (φ → ψ) → (@ᵢ φ → @ᵢ ψ)`. -/
  | satK (i : Nom) (φ ψ : Formula Atom Nom) :
    Proves Λ (.imp (.sat i (.imp φ ψ)) (.imp (.sat i φ) (.sat i ψ)))
  /-- `@ᵢ φ ↔ ¬@ᵢ ¬φ`. -/
  | selfDual (i : Nom) (φ : Formula Atom Nom) :
    Proves Λ (.iff (.sat i φ) (.neg (.sat i φ.neg)))
  /-- `@ᵢ i`. -/
  | ref (i : Nom) : Proves Λ (.sat i (.nom i))
  /-- `@ᵢ @ⱼ φ ↔ @ⱼ φ`. -/
  | agree (i j : Nom) (φ : Formula Atom Nom) : Proves Λ (.iff (.sat i (.sat j φ)) (.sat j φ))
  /-- `i → (φ ↔ @ᵢ φ)`. -/
  | intro (i : Nom) (φ : Formula Atom Nom) : Proves Λ (.imp (.nom i) (.iff φ (.sat i φ)))
  /-- `◇@ᵢ φ → @ᵢ φ`. -/
  | back (i : Nom) (φ : Formula Atom Nom) : Proves Λ (.imp (.diamond (.sat i φ)) (.sat i φ))
  /-- Modus ponens. -/
  | mp {φ ψ : Formula Atom Nom} : Proves Λ (.imp φ ψ) → Proves Λ φ → Proves Λ ψ
  /-- Necessitation for the box. -/
  | nec {φ : Formula Atom Nom} : Proves Λ φ → Proves Λ (.box φ)
  /-- Necessitation for `@ᵢ`. -/
  | satNec (i : Nom) {φ : Formula Atom Nom} : Proves Λ φ → Proves Λ (.sat i φ)
  /-- Name: from `@ᵢ φ` infer `φ`, if `i` does not occur in `φ`. -/
  | name {i : Nom} {φ : Formula Atom Nom} :
    ¬ OccursNom i φ → Proves Λ (.sat i φ) → Proves Λ φ
  /-- BG: from `@ᵢ ◇j → @ⱼ φ` infer `@ᵢ □φ`, if `j` differs from `i` and does not occur in `φ`. -/
  | bg {i j : Nom} {φ : Formula Atom Nom} : j ≠ i → ¬ OccursNom j φ →
    Proves Λ (.imp (.sat i (.diamond (.nom j))) (.sat j φ)) → Proves Λ (.sat i (.box φ))

/-- **Soundness.** What is derivable from `Λ` is valid on every frame on which `Λ` is valid. -/
theorem Proves.sound {Λ : Set (Formula Atom Nom)} {φ : Formula Atom Nom} (h : Proves Λ φ)
    {F : Frame World} (hF : ∀ ψ ∈ Λ, ValidOn F ψ) : ValidOn F φ := by
  classical
  induction h with
  | ax h => exact hF _ h
  | taut h => exact fun V g w => h _ (isBoolean_holds _ w)
  | boxK φ ψ => exact fun _ _ _ h h' v hv => h v hv (h' v hv)
  | dual φ =>
    intro V g w
    simp
  | satK i φ ψ => exact validOn_satK F i φ ψ
  | selfDual i φ => exact validOn_selfDual F i φ
  | ref i => exact validOn_ref F i
  | agree i j φ => exact validOn_agree F i j φ
  | intro i φ => exact validOn_intro F i φ
  | back i φ => exact validOn_back F i φ
  | mp _ _ ih₁ ih₂ => exact fun V g w => ih₁ V g w (ih₂ V g w)
  | nec _ ih => exact fun V g w v _ => ih V g v
  | satNec i _ ih => exact fun V g w => ih V g _
  | @name i φ hi _ ih =>
    -- Let `i` name the world in question.
    intro V g w
    have := ih V (Function.update g i w) w
    rw [holds_sat] at this
    simpa using (holds_update_iff hi w _).mp this
  | @bg i j φ hij hj _ ih =>
    -- Let `j` name the successor in question.
    intro V g w v hv
    have := ih V (Function.update g j v) w
    simp only [holds_imp, holds_sat, holds_diamond, holds_nom, Function.update_self,
      Function.update_of_ne hij.symm] at this
    exact (holds_update_iff hj v v).mp (this ⟨v, hv, rfl⟩)

namespace Proves

variable {Λ : Set (Formula Atom Nom)} {φ ψ χ θ : Formula Atom Nom}

/-- What follows propositionally from a theorem is a theorem. -/
theorem of₁ (h₁ : Proves Λ φ) (h : ∀ v, IsBoolean v → v φ → v ψ) : Proves Λ ψ :=
  .mp (.taut fun v hv => (hv.imp_iff _ _).mpr (h v hv)) h₁

/-- What follows propositionally from two theorems is a theorem. -/
theorem of₂ (h₁ : Proves Λ φ) (h₂ : Proves Λ ψ) (h : ∀ v, IsBoolean v → v φ → v ψ → v χ) :
    Proves Λ χ :=
  .mp (h₁.of₁ fun v hv hφ => (hv.imp_iff _ _).mpr (h v hv hφ)) h₂

/-- What follows propositionally from three theorems is a theorem. -/
theorem of₃ (h₁ : Proves Λ φ) (h₂ : Proves Λ ψ) (h₃ : Proves Λ χ)
    (h : ∀ v, IsBoolean v → v φ → v ψ → v χ → v θ) : Proves Λ θ :=
  .mp (h₁.of₂ h₂ fun v hv hφ hψ => (hv.imp_iff _ _).mpr (h v hv hφ hψ)) h₃

/-- A larger set of axioms proves more. -/
theorem mono {Λ' : Set (Formula Atom Nom)} (hΛ : Λ ⊆ Λ') (h : Proves Λ φ) : Proves Λ' φ := by
  induction h with
  | ax h => exact .ax (hΛ h)
  | taut h => exact .taut h
  | boxK φ ψ => exact .boxK φ ψ
  | dual φ => exact .dual φ
  | satK i φ ψ => exact .satK i φ ψ
  | selfDual i φ => exact .selfDual i φ
  | ref i => exact .ref i
  | agree i j φ => exact .agree i j φ
  | intro i φ => exact .intro i φ
  | back i φ => exact .back i φ
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | nec _ ih => exact .nec ih
  | satNec i _ ih => exact .satNec i ih
  | name hi _ ih => exact .name hi ih
  | bg hij hj _ ih => exact .bg hij hj ih

/-- Boxes are monotone. -/
theorem box_mono (h : Proves Λ (.imp φ ψ)) : Proves Λ (.imp (.box φ) (.box ψ)) :=
  .mp (.boxK φ ψ) h.nec

/-- The operators `@ᵢ` are monotone. -/
theorem sat_mono (i : Nom) (h : Proves Λ (.imp φ ψ)) : Proves Λ (.imp (.sat i φ) (.sat i ψ)) :=
  .mp (.satK i φ ψ) (h.satNec i)

/-- `@ᵢ j → (@ᵢ φ ↔ @ⱼ φ)`: what holds at a world does not depend on its name. -/
theorem satIff (i j : Nom) (φ : Formula Atom Nom) :
    Proves Λ (.imp (.sat i (.nom j)) (.iff (.sat i φ) (.sat j φ))) := by
  -- Put the axiom `j → (φ ↔ @ⱼ φ)` under `@ᵢ`, in two halves, and use agreement.
  have h₁ : Proves Λ (.imp (.sat i (.nom j)) (.imp (.sat i φ) (.sat i (.sat j φ)))) :=
    (sat_mono i ((intro j φ).of₁ (ψ := .imp (.nom j) (.imp φ (.sat j φ))) fun v hv => by
      simp only [hv.imp_iff, hv.iff_iff]; tauto)).of₂ (.satK i φ (.sat j φ)) fun v hv => by
        simp only [hv.imp_iff]; tauto
  have h₂ : Proves Λ (.imp (.sat i (.nom j)) (.imp (.sat i (.sat j φ)) (.sat i φ))) :=
    (sat_mono i ((intro j φ).of₁ (ψ := .imp (.nom j) (.imp (.sat j φ) φ)) fun v hv => by
      simp only [hv.imp_iff, hv.iff_iff]; tauto)).of₂ (.satK i (.sat j φ) φ) fun v hv => by
        simp only [hv.imp_iff]; tauto
  refine h₁.of₃ h₂ (.agree i j φ) fun v hv => ?_
  simp only [hv.imp_iff, hv.iff_iff]
  tauto

/-- `@ᵢ j → @ⱼ i`. -/
theorem satSymm (i j : Nom) : Proves Λ (.imp (.sat i (.nom j)) (.sat j (.nom i))) :=
  (satIff i j (.nom i)).of₂ (.ref i) fun v hv => by
    simp only [hv.imp_iff, hv.iff_iff]
    tauto

/-- `@ᵢ φ → □@ᵢ φ`, the form of the axiom Back for the box. -/
theorem boxSat (i : Nom) (φ : Formula Atom Nom) :
    Proves Λ (.imp (.sat i φ) (.box (.sat i φ))) := by
  have h₁ : Proves Λ (.imp (.box (neg (.sat i φ.neg))) (.box (.sat i φ))) :=
    box_mono ((selfDual i φ).of₁ fun v hv => by
      simp only [hv.imp_iff, hv.iff_iff]; tauto)
  have h₂ : Proves Λ (.imp (.sat i φ) (.box (neg (.sat i φ.neg)))) :=
    (back i φ.neg).of₃ (dual (.sat i φ.neg)) (selfDual i φ) fun v hv => by
      simp only [hv.imp_iff, hv.iff_iff, hv.neg_iff]; tauto
  exact h₂.of₂ h₁ fun v hv => by simp only [hv.imp_iff]; tauto

/-- Bridge: `◇i ∧ @ᵢ φ → ◇φ`. -/
theorem bridge (i : Nom) (φ : Formula Atom Nom) :
    Proves Λ (.imp (.conj (.diamond (.nom i)) (.sat i φ)) (.diamond φ)) := by
  -- `@ᵢ φ → (¬φ → ¬i)`, and so `□@ᵢ φ → (□¬φ → □¬i)`.
  have h₁ : Proves Λ (.imp (.sat i φ) (.imp φ.neg (neg (.nom i)))) :=
    (intro i φ).of₁ fun v hv => by
      simp only [hv.imp_iff, hv.iff_iff, hv.neg_iff]; tauto
  have h₂ := h₁.box_mono.of₂ (.boxK φ.neg (neg (.nom i)))
    (χ := .imp (.box (.sat i φ)) (.imp (.box φ.neg) (.box (neg (.nom i))))) fun v hv => by
      simp only [hv.imp_iff]; tauto
  have h₃ := h₂.of₂ (boxSat i φ)
    (χ := .imp (.sat i φ) (.imp (.box φ.neg) (.box (neg (.nom i))))) fun v hv => by
      simp only [hv.imp_iff]; tauto
  refine h₃.of₃ (dual φ) (dual (.nom i)) fun v hv => ?_
  simp only [hv.imp_iff, hv.iff_iff, hv.neg_iff, hv.conj_iff]
  tauto

/-- **The rule BG for diamonds**: from `@ᵢ ◇j ∧ @ⱼ φ → ψ` infer `@ᵢ ◇φ → ψ`, if `j` differs from `i`
and occurs in neither `φ` nor `ψ`. The derivation needs one more nominal `k` that does not occur, as
a name for the world at which `ψ` is evaluated. -/
theorem bgDiamond {i j k : Nom} (hij : j ≠ i) (hφ : ¬ OccursNom j φ) (hψ : ¬ OccursNom j ψ)
    (hkj : k ≠ j) (hki : k ≠ i) (hkφ : ¬ OccursNom k φ) (hkψ : ¬ OccursNom k ψ)
    (h : Proves Λ (.imp (.conj (.sat i (.diamond (.nom j))) (.sat j φ)) ψ)) :
    Proves Λ (.imp (.sat i (.diamond φ)) ψ) := by
  -- Put the premise under `@ₖ`, and move `@ₖ ψ` under `@ⱼ`.
  have h₁ : Proves Λ (.imp (.sat i (.diamond (.nom j))) (.imp (.sat j φ) (.sat k ψ))) := by
    have h' : Proves Λ (.imp (.sat i (.diamond (.nom j))) (.imp (.sat j φ) ψ)) :=
      h.of₁ fun v hv => by simp only [hv.imp_iff, hv.conj_iff]; tauto
    have h₂ := (sat_mono k h').of₂ (.satK k (.sat j φ) ψ)
      (χ := .imp (.sat k (.sat i (.diamond (.nom j)))) (.imp (.sat k (.sat j φ)) (.sat k ψ)))
      fun v hv => by simp only [hv.imp_iff]; tauto
    exact h₂.of₃ (.agree k i (.diamond (.nom j))) (.agree k j φ) fun v hv => by
      simp only [hv.imp_iff, hv.iff_iff]; tauto
  have h₂ : Proves Λ (.imp (.imp (.sat j φ) (.sat k ψ)) (.sat j (.imp φ (.sat k ψ)))) := by
    have hn : Proves Λ (.imp (.sat j (neg (.imp φ (.sat k ψ)))) (.sat j φ)) :=
      sat_mono j (.taut fun v hv => by simp only [hv.imp_iff, hv.neg_iff]; tauto)
    have hc : Proves Λ (.imp (.sat j (.sat k ψ)) (.sat j (.imp φ (.sat k ψ)))) :=
      sat_mono j (.taut fun v hv => by simp only [hv.imp_iff]; tauto)
    refine (hn.of₂ hc (χ := .conj (.imp (.sat j (neg (.imp φ (.sat k ψ)))) (.sat j φ))
      (.imp (.sat j (.sat k ψ)) (.sat j (.imp φ (.sat k ψ))))) fun v hv => by
        simp only [hv.conj_iff]; tauto).of₃ (.selfDual j (.imp φ (.sat k ψ))) (.agree j k ψ)
      fun v hv => ?_
    simp only [hv.imp_iff, hv.iff_iff, hv.neg_iff, hv.conj_iff]
    tauto
  have h₃ : Proves Λ (.sat i (.box (.imp φ (.sat k ψ)))) :=
    .bg hij (by simp [OccursNom, hφ, hψ, hkj.symm]) (h₁.of₂ h₂ fun v hv => by
      simp only [hv.imp_iff]; tauto)
  -- `□(φ → @ₖ ψ) → (◇φ → @ₖ ψ)`, by the axiom Back.
  have h₄ : Proves Λ (.imp (.box (.imp φ (.sat k ψ))) (.imp (.diamond φ) (.sat k ψ))) := by
    have hbox : Proves Λ (.imp (.box (.imp φ (.sat k ψ)))
        (.imp (.box (neg (.sat k ψ))) (.box φ.neg))) :=
      (box_mono (.taut (φ := .imp (.imp φ (.sat k ψ)) (.imp (neg (.sat k ψ)) φ.neg))
        fun v hv => by simp only [hv.imp_iff, hv.neg_iff]; tauto)).of₂
          (.boxK (neg (.sat k ψ)) φ.neg)
          fun v hv => by simp only [hv.imp_iff]; tauto
    refine (hbox.of₂ (.back k ψ) (χ := .conj (.imp (.box (.imp φ (.sat k ψ)))
      (.imp (.box (neg (.sat k ψ))) (.box φ.neg))) (.imp (.diamond (.sat k ψ)) (.sat k ψ)))
        fun v hv => by simp only [hv.conj_iff]; tauto).of₃ (dual φ) (dual (.sat k ψ)) fun v hv => ?_
    simp only [hv.imp_iff, hv.iff_iff, hv.neg_iff, hv.conj_iff]
    tauto
  have h₅ : Proves Λ (.imp (.sat i (.diamond φ)) (.sat i (.sat k ψ))) :=
    .mp (.satK i (.diamond φ) (.sat k ψ)) (.mp (sat_mono i h₄) h₃)
  -- So `@ᵢ ◇φ → @ₖ ψ`. Under the name `k` this gives the claim.
  refine .name (i := k) (by simp [OccursNom, hkφ, hkψ, hki]) ?_
  have h₆ : Proves Λ (.imp (.nom k) (.imp (.sat i (.diamond φ)) ψ)) :=
    h₅.of₃ (.agree i k ψ) (.intro k ψ) fun v hv => by
      simp only [hv.imp_iff, hv.iff_iff]; tauto
  exact .mp (sat_mono k h₆) (.ref k)

end Proves

/-! ### What the system does not prove -/

/-- The basic system is consistent. -/
theorem not_proves_falsum : ¬ Proves ∅ (.falsum : Formula Atom Nom) :=
  fun h => h.sound (F := loopFrame) (by simp) (fun _ _ => False) (fun _ => ()) ()

/-- The pure formula `i → ¬◇i`, which defines irreflexivity, is not a theorem of the basic
system. -/
theorem not_proves_irreflexive (i : Nom) :
    ¬ Proves ∅ (.imp (.nom i) (neg (.diamond (.nom i))) : Formula Atom Nom) := fun h =>
  ((defines_irreflexive i _ loopFrame).mp (h.sound (by simp))) () trivial

/-- With all instances of `i → ¬◇i` as axioms, everything derivable is valid on irreflexive
frames. -/
theorem Proves.valid_of_irreflexive {φ : Formula Atom Nom}
    (h : Proves (Set.range fun i => .imp (.nom i) (neg (.diamond (.nom i)))) φ)
    {F : Frame World} (hF : Irreflexive F) : ValidOn F φ :=
  h.sound (by rintro _ ⟨i, rfl⟩; exact (defines_irreflexive i _ F).mpr hF)

end HybridLogic
