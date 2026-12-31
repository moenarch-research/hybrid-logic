/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import HybridLogic

/-! Worked examples: a small named model, what nominals add to modal logic, and derivations. -/

namespace HybridLogicTest

open HybridLogic HybridLogic.Formula
open ModalLogic (Frame Valuation)

/-! ### A named model -/

/-- The nominals of the example. -/
inductive Place
  /-- The start. -/
  | home
  /-- The middle. -/
  | bridge
  /-- The end. -/
  | sea
  deriving DecidableEq, Fintype

/-- A path of three worlds, each with a name. The only atom is true at the last one. -/
def path : Model (Fin 3) Unit Place where
  frame := ⟨fun w v => w.val + 1 = v.val⟩
  val w _ := w = 2
  nom | .home => 0 | .bridge => 1 | .sea => 2

instance : DecidableRel path.frame.access :=
  fun w v => inferInstanceAs (Decidable (w.val + 1 = v.val))

instance (w : Fin 3) (a : Unit) : Decidable (path.val w a) := inferInstanceAs (Decidable (w = 2))

/-- The atom. -/
abbrev p : Formula Unit Place := .atom ()

example : Holds path 0 (.nom .home) ∧ ¬ Holds path 1 (.nom .home) := by decide

/-- `@` moves the evaluation to the named world, from everywhere. -/
example : ∀ w, Holds path w (.sat .bridge (.diamond (.conj (.nom .sea) p))) := by decide

/-- A nominal used twice speaks about the same world: the world seen from the bridge is the
sea. -/
example : Holds path 0 (.box (.box (.conj (.nom .sea) p))) := by decide

/-- `@ᵢ ◇j` states accessibility between named worlds. -/
example : Holds path 2 (.conj (.sat .home (.diamond (.nom .bridge)))
    (neg (.sat .home (.diamond (.nom .sea))))) := by decide

example : IsNamed path := by
  intro w
  match w with
  | 0 => exact ⟨.home, rfl⟩
  | 1 => exact ⟨.bridge, rfl⟩
  | 2 => exact ⟨.sea, rfl⟩

/-! ### Frame conditions -/

/-- The path is irreflexive and intransitive, by the pure formulas, evaluated by computation. -/
example : ValidOn path.frame (.imp (.nom ()) (neg (.diamond (.nom ()))) : Formula Unit Unit) ∧
    ValidOn path.frame (.imp (.diamond (.diamond (.nom ()))) (neg (.diamond (.nom ()))) :
      Formula Unit Unit) := by
  constructor <;> decide

/-- The conditions of a strict linear order, each defined by a pure formula. -/
example {World : Type} (F : Frame World) :
    (Irreflexive F ∧ F.Transitive ∧ Trichotomous F) ↔
      ValidOn F (.imp (.nom 0) (neg (.diamond (.nom 0))) : Formula Unit (Fin 2)) ∧
      ValidOn F (.imp (.diamond (.diamond (.nom 0))) (.diamond (.nom 0)) : Formula Unit (Fin 2)) ∧
      ValidOn F (.disj (.sat 1 (.diamond (.nom 0)))
        (.disj (.sat 1 (.nom 0)) (.sat 0 (.diamond (.nom 1)))) : Formula Unit (Fin 2)) :=
  and_congr (defines_irreflexive _ World F).symm (and_congr (defines_transitive _ World F).symm
    (defines_trichotomous 0 1 (by decide) World F).symm)

/-- No set of modal formulas defines the strict partial orders among all frames. -/
example : ¬ ModallyDefinable ℕ fun F => Irreflexive F ∧ F.Transitive :=
  not_modallyDefinable (F := natFrame) (G := loopFrame)
    ⟨fun _ => Nat.lt_irrefl _, fun _ _ _ => Nat.lt_trans⟩ (fun h => h.1 () trivial)
    fun _ => ⟨_, isBoundedMorphism_natFrame_loop, 0, rfl⟩

/-- Reflexivity is definable both ways. -/
example : ModallyDefinable Unit Frame.Reflexive :=
  ⟨{.imp (.box (.atom ())) (.atom ())}, fun _ F => by
    simpa using (F.reflexive_iff_valid_axiomT).symm⟩

/-! ### Bisimulation -/

/-- One world that sees itself and is named by the only nominal. There are no atoms. -/
def single : Model Unit Empty Unit := ⟨loopFrame, fun _ a => a.elim, fun _ => ()⟩

/-- Two worlds that see themselves and each other. The nominal names one of them. -/
def double : Model Bool Empty Unit := ⟨fullFrame, fun _ a => a.elim, fun _ => false⟩

/-- The two models satisfy the same modal formulas everywhere... -/
example (b : Bool) (φ : ModalLogic.Formula Empty) :
    ModalLogic.Holds single.frame single.val () φ ↔
      ModalLogic.Holds double.frame double.val b φ := by
  have hf : IsBoundedMorphism fullFrame loopFrame fun _ => () :=
    ⟨fun _ => trivial, fun _ => ⟨true, trivial, rfl⟩⟩
  have hval : (fun _ => single.val ()) = double.val := funext fun _ => funext fun a => a.elim
  have := hf.holds_iff single.val b φ
  rwa [hval] at this

/-- ...but a nominal tells them apart: in the second model some world is not the named one. So no
hybrid bisimulation relates any two of their worlds. -/
example (Z : Unit → Bool → Prop) (hZ : Bisimulation single double Z) : ∀ b, ¬ Z () b := by
  intro b h
  have := (hZ.holds_iff h (.box (.nom ()))).mp fun _ _ => rfl
  exact Bool.false_ne_true (this true trivial).symm

/-! ### Derivations -/

/-- Naming is transitive: `@ᵢ j → (@ⱼ k → @ᵢ k)`. -/
example {Nom : Type} {Λ : Set (Formula Unit Nom)} (i j k : Nom) :
    Proves Λ (.imp (.sat i (.nom j)) (.imp (.sat j (.nom k)) (.sat i (.nom k)))) :=
  (Proves.satIff i j (.nom k)).of₁ fun v hv => by
    simp only [hv.imp_iff, hv.iff_iff]
    tauto

/-- An application of the rule Name: `¬⊥` holds at the world `i`, and so everywhere. -/
example {Nom : Type} (i : Nom) : Proves ∅ (neg .falsum : Formula Unit Nom) :=
  .name (i := i) (by simp [OccursNom, HybridLogic.Formula.neg])
    (.satNec i (.taut fun _ hv => (hv.imp_iff _ _).mpr id))

/-- An application of the rule BG: from `@ᵢ ◇j → @ⱼ ⊤` to `@ᵢ □⊤`. -/
example : Proves ∅ (.sat (0 : Fin 2) (.box .verum) : Formula Unit (Fin 2)) := by
  refine .bg (j := 1) (by decide) (by simp [OccursNom, verum]) ?_
  refine (Proves.satNec 1 (.taut (φ := verum) fun _ hv => (hv.imp_iff _ _).mpr id)).of₁
    fun v hv h => ?_
  exact (hv.imp_iff _ _).mpr fun _ => h

/-- The rule for diamonds: from `@ᵢ ◇j ∧ @ⱼ p → @ᵢ ◇p`, an instance of Bridge under `@ᵢ`, to
`@ᵢ ◇p → @ᵢ ◇p`. -/
example : Proves ∅ (.imp (.sat (0 : Fin 3) (.diamond (.atom ())))
    (.sat 0 (.diamond (.atom ()))) : Formula Unit (Fin 3)) := by
  refine .bgDiamond (j := 1) (k := 2) (by decide) (by simp [OccursNom]) (by simp [OccursNom])
    (by decide) (by decide) (by simp [OccursNom]) (by simp [OccursNom]) ?_
  have h₁ := (Proves.bridge (Λ := ∅) (1 : Fin 3) (.atom () : Formula Unit (Fin 3))).of₁
    (ψ := .imp (.diamond (.nom 1)) (.imp (.sat 1 (.atom ())) (.diamond (.atom ())))) fun v hv => by
      simp only [hv.imp_iff, hv.conj_iff]; tauto
  have h₂ := (h₁.sat_mono 0).of₂ (.satK 0 (.sat 1 (.atom ())) (.diamond (.atom ())))
    (χ := .imp (.sat 0 (.diamond (.nom 1))) (.imp (.sat 0 (.sat 1 (.atom ())))
      (.sat 0 (.diamond (.atom ()))))) fun v hv => by simp only [hv.imp_iff]; tauto
  exact h₂.of₂ (.agree 0 1 (.atom ())) fun v hv => by
    simp only [hv.imp_iff, hv.iff_iff, hv.conj_iff]; tauto

/-! ### Compactness -/

/-- A world without a name. With one nominal for each number, every finite part of the description
"I am not named by `n`" is true somewhere in a named model. So the whole is satisfiable, but not in
a named model. -/
example : (∃ (World : Type) (M : Model World Unit ℕ) (w : World), ∀ n, Holds M w (neg (.nom n))) ∧
    ∀ (World : Type) (M : Model World Unit ℕ) (w : World), IsNamed M →
      ¬ ∀ n, Holds M w (neg (.nom n)) := by
  refine ⟨?_, fun World M w hM h => let ⟨n, hn⟩ := hM w; h n hn.symm⟩
  let f : ℕ → Formula Unit ℕ := fun n => neg (.nom n)
  have hf : f.Injective := fun n m h => by simpa [f, HybridLogic.Formula.neg] using h
  obtain ⟨W, M, w, h⟩ := compactness.{0} (Set.range f) fun Δ _ hfin => by
    obtain ⟨n, hn⟩ := (hfin.preimage hf.injOn).exists_notMem
    refine ⟨ℕ, ⟨⟨fun _ _ => False⟩, fun _ _ => False, id⟩, n, fun φ hφ => ?_⟩
    obtain ⟨m, rfl⟩ := ‹Δ ⊆ Set.range f› hφ
    rintro rfl
    exact hn hφ
  exact ⟨W, M, w, fun n => h _ ⟨n, rfl⟩⟩

end HybridLogicTest
