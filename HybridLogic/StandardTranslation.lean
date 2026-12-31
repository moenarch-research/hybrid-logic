/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import HybridLogic.Formula
public import Mathlib.ModelTheory.Satisfiability

/-!
# The standard translation into first-order logic

Hybrid formulas translate into first-order formulas over one binary relation for accessibility, one
unary relation for each atom, and one constant for each nominal. The translation is stated with
the first-order syntax and semantics of Mathlib. Compactness of hybrid logic follows from
compactness of first-order logic.

## Main definitions

* `HybridLogic.language`: the first-order language of hybrid models.
* `HybridLogic.Model.structure`, `HybridLogic.Model.ofStructure`: hybrid models as first-order
  structures and back.
* `HybridLogic.translate`: the standard translation, for a term that stands for the current world.

## Main statements

* `HybridLogic.realize_translate`: the translation is correct.
* `HybridLogic.compactness`: a set of hybrid formulas is satisfiable if every finite part of it is.

## References

* P. Blackburn, M. de Rijke and Y. Venema, *Modal Logic*, 2001, sections 2.4 and 7.3
* C. Areces and B. ten Cate, *Hybrid logics*, in *Handbook of Modal Logic*, 2007
-/

@[expose] public section

universe u v w

namespace HybridLogic

open FirstOrder FirstOrder.Language

/-- The function symbols of the first-order language: a constant for each nominal. -/
inductive FuncSymbol (Nom : Type w) : ℕ → Type w
  /-- The constant for a nominal. -/
  | const : Nom → FuncSymbol Nom 0

/-- The relation symbols of the first-order language. -/
inductive RelSymbol (Atom : Type v) : ℕ → Type v
  /-- A unary relation for each atom. -/
  | atom : Atom → RelSymbol Atom 1
  /-- The binary accessibility relation. -/
  | access : RelSymbol Atom 2

/-- The first-order language of hybrid models. -/
def language (Atom : Type v) (Nom : Type w) : Language.{w, v} :=
  ⟨FuncSymbol Nom, RelSymbol Atom⟩

variable {World : Type u} {Atom : Type v} {Nom : Type w}

/-- A hybrid model as a first-order structure. -/
@[implicit_reducible]
def Model.structure (M : Model World Atom Nom) : (language Atom Nom).Structure World where
  funMap | .const i => fun _ => M.nom i
  RelMap
    | .atom a => fun x => M.val (x 0) a
    | .access => fun x => M.frame.access (x 0) (x 1)

/-- The hybrid model given by a first-order structure. -/
def Model.ofStructure (World : Type u) [(language Atom Nom).Structure World] :
    Model World Atom Nom where
  frame := ⟨fun w v => Structure.RelMap (L := language Atom Nom) RelSymbol.access ![w, v]⟩
  val w a := Structure.RelMap (L := language Atom Nom) (RelSymbol.atom a) ![w]
  nom i := Structure.funMap (L := language Atom Nom) (FuncSymbol.const i) ![]

/-- A model is recovered from its first-order structure. -/
theorem Model.ofStructure_structure (M : Model World Atom Nom) :
    letI := M.structure
    (Model.ofStructure World : Model World Atom Nom) = M := rfl

/-- The constant for a nominal, as a symbol of the language. -/
def nomSymbol (i : Nom) : (language Atom Nom).Constants := FuncSymbol.const i

/-- The constant for a nominal, as a term. -/
def constant (i : Nom) {α : Type*} : (language Atom Nom).Term α := (nomSymbol i).term

/-- The constant for a nominal denotes the world that the nominal names. -/
theorem realize_constant [(language Atom Nom).Structure World] (i : Nom) {α : Type*}
    (e : α → World) :
    (constant i : (language Atom Nom).Term α).realize e =
      (Model.ofStructure World : Model World Atom Nom).nom i :=
  Term.realize_constants.trans (congrArg
    (Structure.funMap (L := language Atom Nom) (M := World) (FuncSymbol.const i))
    (Subsingleton.elim _ _))

/-- The standard translation. The term `t` stands for the world at which the formula is
evaluated. -/
def translate : Formula Atom Nom → {n : ℕ} → (language Atom Nom).Term (Empty ⊕ Fin n) →
    (language Atom Nom).BoundedFormula Empty n
  | .atom a, _, t => Relations.boundedFormula₁ (L := language Atom Nom) (RelSymbol.atom a) t
  | .nom i, _, t => t.bdEqual (constant i)
  | .falsum, _, _ => ⊥
  | .imp φ ψ, _, t => (translate φ t).imp (translate ψ t)
  | .box φ, n, t =>
    ((Relations.boundedFormula₂ (L := language Atom Nom) RelSymbol.access
      (t.relabel (Sum.map id Fin.castSucc)) (Term.var (.inr (Fin.last n)))).imp
        (translate φ (Term.var (.inr (Fin.last n))))).all
  | .diamond φ, n, t =>
    ((Relations.boundedFormula₂ (L := language Atom Nom) RelSymbol.access
      (t.relabel (Sum.map id Fin.castSucc)) (Term.var (.inr (Fin.last n)))) ⊓
        (translate φ (Term.var (.inr (Fin.last n))))).ex
  | .sat i φ, _, _ => translate φ (constant i)

/-- **The standard translation is correct.** The translation of `φ` for the term `t` is true in a
structure exactly when `φ` is true in the hybrid model at the world denoted by `t`. -/
theorem realize_translate [(language Atom Nom).Structure World] (φ : Formula Atom Nom) {n : ℕ}
    (t : (language Atom Nom).Term (Empty ⊕ Fin n)) (e : Empty → World) (xs : Fin n → World) :
    (translate φ t).Realize e xs ↔
      Holds (Model.ofStructure World) (t.realize (Sum.elim e xs)) φ := by
  induction φ generalizing n with
  | atom a => exact BoundedFormula.realize_rel₁
  | nom i =>
    refine (BoundedFormula.realize_bdEqual _ _).trans ?_
    rw [realize_constant]
    rfl
  | falsum => rfl
  | imp φ ψ ih₁ ih₂ => exact imp_congr (ih₁ t xs) (ih₂ t xs)
  | box φ ih =>
    refine forall_congr' fun v => imp_congr ?_ ?_
    · refine BoundedFormula.realize_rel₂.trans ?_
      rw [Term.realize_relabel, Sum.elim_comp_map]
      simp [Model.ofStructure, Fin.snoc_comp_castSucc]
    · refine (ih _ _).trans ?_
      simp
  | diamond φ ih =>
    refine BoundedFormula.realize_ex.trans (exists_congr fun v =>
      BoundedFormula.realize_inf.trans (and_congr ?_ ?_))
    · refine BoundedFormula.realize_rel₂.trans ?_
      rw [Term.realize_relabel, Sum.elim_comp_map]
      simp [Model.ofStructure, Fin.snoc_comp_castSucc]
    · refine (ih _ _).trans ?_
      simp
  | sat i φ ih =>
    refine (ih _ _).trans ?_
    rw [realize_constant]
    rfl

/-- The sentence that says that `φ` is true at the world with the additional name `none`. -/
def namedSentence (φ : Formula Atom Nom) : (language Atom (Option Nom)).Sentence :=
  translate (rename some φ) (constant none)

/-- The sentence for `φ` is true in a structure if and only if `φ` is true at the world named `none`
in the corresponding model. -/
theorem realize_namedSentence [(language Atom (Option Nom)).Structure World]
    (φ : Formula Atom Nom) :
    World ⊨ namedSentence φ ↔
      let M : Model World Atom (Option Nom) := .ofStructure World
      Holds ⟨M.frame, M.val, M.nom ∘ some⟩ (M.nom none) φ := by
  refine (realize_translate _ _ _ _).trans ?_
  rw [realize_constant]
  exact holds_rename some _ _ _ _ φ

/-- **Compactness.** If every finite part of a set of hybrid formulas is true at some world of some
model, then so is the whole set. The hypothesis may use models in any universe. -/
theorem compactness (Γ : Set (Formula Atom Nom))
    (h : ∀ Δ ⊆ Γ, Δ.Finite → ∃ (World : Type u) (M : Model World Atom Nom) (w : World),
      ∀ φ ∈ Δ, Holds M w φ) :
    ∃ (World : Type (max v w)) (M : Model World Atom Nom) (w : World), ∀ φ ∈ Γ, Holds M w φ := by
  classical
  have hsat : Theory.IsSatisfiable (namedSentence '' Γ) := by
    refine Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr fun T hT => ?_
    obtain ⟨Δ, hΔ, rfl⟩ := Finset.subset_set_image_iff.mp hT
    obtain ⟨World, M, w, hw⟩ := h Δ hΔ Δ.finite_toSet
    let N : Model World Atom (Option Nom) := ⟨M.frame, M.val, fun i => i.elim w M.nom⟩
    let := N.structure
    have : Nonempty World := ⟨w⟩
    have : World ⊨ ((Δ.image namedSentence : Finset _) : (language Atom (Option Nom)).Theory) := by
      refine (Theory.model_iff _).mpr fun σ hσ => ?_
      obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hσ)
      exact (realize_namedSentence φ).mpr (hw φ hφ)
    exact Theory.Model.isSatisfiable World
  obtain ⟨N⟩ := hsat
  exact ⟨N, _, _, fun φ hφ => (realize_namedSentence φ).mp
    (Theory.realize_sentence_of_mem _ (Set.mem_image_of_mem _ hφ))⟩

end HybridLogic
