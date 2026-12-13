/-
Copyright (c) 2026 EconCSLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconCSLib contributors
-/
module

public import EconCSLib.Math.Probability.FiniteLaw.Product
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Conditioning finite executable laws

Conditioning is deliberately partial.  A positive-mass Boolean event produces
the exact rationally normalized restriction; a zero-mass event produces
`none`.  In particular, this layer never invents an off-path posterior through
classical choice.

## Main definitions

* `FiniteLaw.condition?` and `FiniteLaw.conditionOnFiber`.
* `FiniteLaw.expectRat_condition?` and `FiniteLaw.expectRat_conditionOnFiber`.
* `FiniteLaw.bind_conditionOnFiber` for disintegration and continuation.
* `FiniteLaw.fintypePi_conditionOnFiber` for observations of a single coordinate.
-/

@[expose] public section

namespace FiniteLaw

universe uα uβ

/-- Keep event atoms at their old weight and zero every other occurrence. -/
def restrictAtoms (law : FiniteLaw α) (event : α → Bool) :
    List (α × ℚ≥0) :=
  law.atoms.map fun atom =>
    (atom.1, if event atom.1 then atom.2 else 0)

private theorem totalWeight_restrictAtoms
    (law : FiniteLaw α) (event : α → Bool) :
    totalWeight (restrictAtoms law event) = law.eventMass event := by
  simp [restrictAtoms, totalWeight, eventMass, List.map_map,
    Function.comp_def]

private theorem restrictedMass [DecidableEq α]
    (law : FiniteLaw α) (event : α → Bool) (outcome : α) :
    ((restrictAtoms law event).map fun atom =>
      if atom.1 = outcome then atom.2 else 0).sum =
      if event outcome then law.mass outcome else 0 := by
  unfold restrictAtoms mass eventMass
  simp only [List.map_map, Function.comp_def]
  by_cases hevent : event outcome
  · rw [ite_eq_left hevent]
    apply congrArg List.sum
    apply List.map_congr_left
    intro atom _
    by_cases heq : atom.1 = outcome
    · subst outcome
      simp [hevent]
    · simp [heq]
  · rw [ite_eq_right hevent]
    apply List.sum_eq_zero
    intro term hterm
    rw [List.mem_map] at hterm
    obtain ⟨atom, _, rfl⟩ := hterm
    by_cases heq : atom.1 = outcome
    · subst outcome
      simp [hevent]
    · simp [heq]

/-- Conditional law on an executable event.

Returns `none` exactly when the event has zero mass. -/
def condition? (law : FiniteLaw α) (event : α → Bool) :
    Option (FiniteLaw α) :=
  normalize? (restrictAtoms law event)

@[simp]
theorem condition?_eq_none_iff
    (law : FiniteLaw α) (event : α → Bool) :
    law.condition? event = none ↔ law.eventMass event = 0 := by
  rw [condition?, normalize?_eq_none_iff,
    totalWeight_restrictAtoms]

/-- The observed fiber has positive exact mass. -/
def FiberPossible [DecidableEq β]
    (law : FiniteLaw α) (observe : α → β) (value : β) : Prop :=
  law.eventMass (fun sample => decide (observe sample = value)) ≠ 0

/-- An observation is possible exactly when it occurs with positive weight
in the pushforward. No equality test on the source is required. -/
theorem fiberPossible_iff_hasPositiveAtom [DecidableEq β] (law : FiniteLaw α)
    (observe : α → β) (value : β) :
    law.FiberPossible observe value ↔ (law.map observe).HasPositiveAtom value := by
  rw [← mass_ne_zero_iff_hasPositiveAtom, mass, eventMass_map]
  rfl

/-- Posterior law after observing one fiber.

An impossible fiber returns `none`; no off-path law is manufactured. -/
def conditionOnFiber [DecidableEq β]
    (law : FiniteLaw α) (observe : α → β) (value : β) :
    Option (FiniteLaw α) :=
  law.condition?
    (fun sample => decide (observe sample = value))

/-- A fiber posterior is absent exactly when the observed fiber has zero
mass. -/
@[simp]
theorem conditionOnFiber_eq_none_iff [DecidableEq β]
    (law : FiniteLaw α) (observe : α → β) (value : β) :
    law.conditionOnFiber observe value = none ↔
      law.eventMass
        (fun sample => decide (observe sample = value)) = 0 := by
  exact condition?_eq_none_iff law _

/-- A zero-mass fiber has no posterior. -/
theorem conditionOnFiber_of_impossible [DecidableEq β]
    (law : FiniteLaw α) (observe : α → β) (value : β)
    (himpossible : ¬ law.FiberPossible observe value) :
    law.conditionOnFiber observe value = none := by
  unfold FiberPossible at himpossible
  have hzero :
      law.eventMass
        (fun sample => decide (observe sample = value)) = 0 :=
    not_ne_iff.mp himpossible
  exact (conditionOnFiber_eq_none_iff law observe value).mpr hzero

/-- Point mass of a successfully computed fiber posterior. -/
theorem mass_conditionOnFiber [DecidableEq α] [DecidableEq β]
    (law : FiniteLaw α) (observe : α → β) (value : β)
    (conditioned : FiniteLaw α)
    (hconditioned :
      law.conditionOnFiber observe value = some conditioned)
    (outcome : α) :
    conditioned.mass outcome =
      if observe outcome = value then
        law.mass outcome /
          law.eventMass
            (fun sample => decide (observe sample = value))
      else 0 := by
  have hnonzero :
      law.eventMass
        (fun sample => decide (observe sample = value)) ≠ 0 := by
    intro hzero
    have hnone :=
      (conditionOnFiber_eq_none_iff law observe value).mpr hzero
    rw [hconditioned] at hnone
    exact Option.some_ne_none _ hnone
  have htotal :
      totalWeight
          (restrictAtoms law
            (fun sample => decide (observe sample = value))) ≠ 0 := by
    rw [totalWeight_restrictAtoms]
    exact hnonzero
  have hcondition :
      conditioned =
        normalize
          (restrictAtoms law
            (fun sample => decide (observe sample = value)))
          htotal := by
    unfold conditionOnFiber condition? normalize? at hconditioned
    simp [htotal] at hconditioned
    exact hconditioned.symm
  rw [hcondition, mass_normalize,
    totalWeight_restrictAtoms, restrictedMass]
  by_cases heq : observe outcome = value
  · simp [heq]
  · simp [heq]

/-- A successful posterior computes the normalized expectation restricted
to the event. The observable can be signed and the carrier need not have
decidable equality. -/
theorem expectRat_condition? (law : FiniteLaw α) (event : α → Bool)
    {posterior : FiniteLaw α} (h : law.condition? event = some posterior)
    (value : α → ℚ) :
    posterior.expectRat value =
      law.expectRat (fun x => if event x then value x else 0) / (law.eventMass event : ℚ) := by
  unfold condition? normalize? at h
  dsimp only at h
  split at h
  · contradiction
  · rename_i hn
    have hp : normalize (restrictAtoms law event) hn = posterior := Option.some.inj h
    rw [← hp]
    change (((restrictAtoms law event).map fun a =>
      (a.1, a.2 / totalWeight (restrictAtoms law event))).map
        fun a => (a.2 : ℚ) * value a.1).sum = _
    rw [totalWeight_restrictAtoms]
    simp only [restrictAtoms, expectRat, List.map_map, Function.comp_def]
    generalize law.eventMass event = m
    induction law.atoms with
    | nil => simp
    | cons atom atoms ih =>
      simp only [List.map_cons, List.sum_cons, ih, add_div]
      by_cases he : event atom.1 <;> simp [he, div_mul_eq_mul_div]

/-- Bayes' formula for any observation with decidable equality. -/
theorem expectRat_conditionOnFiber [DecidableEq β] (law : FiniteLaw α)
    (observe : α → β) (observed : β) {posterior : FiniteLaw α}
    (h : law.conditionOnFiber observe observed = some posterior) (value : α → ℚ) :
    posterior.expectRat value =
      law.expectRat (fun x => if observe x = observed then value x else 0) /
        (law.eventMass (fun x => decide (observe x = observed)) : ℚ) := by
  simpa only [decide_eq_true_eq] using
    law.expectRat_condition? (fun x => decide (observe x = observed)) h value

/-- Conditioning semantically equal laws on the same event preserves both
the failure case and the expectations of every posterior observable. -/
theorem Equivalent.condition? {left right : FiniteLaw α} (h : left.Equivalent right)
    (event : α → Bool) :
    Option.Rel Equivalent (left.condition? event) (right.condition? event) := by
  have he := h.eventMass event
  cases hl : left.condition? event with
  | none =>
    rw [(condition?_eq_none_iff right event).mpr
      (he.symm.trans ((condition?_eq_none_iff left event).mp hl))]
    exact Option.Rel.none
  | some l =>
    have hr : right.condition? event ≠ none := by
      rw [Ne, condition?_eq_none_iff, ← he, ← condition?_eq_none_iff, hl]
      exact Option.some_ne_none _
    obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp hr
    rw [hr]
    apply Option.Rel.some
    apply equivalent_iff_expectRat.mpr
    intro value
    rw [left.expectRat_condition? event hl, right.expectRat_condition? event hr,
      he, equivalent_iff_expectRat.mp h]

/-- Only observations need decidable equality to transport a posterior
across equivalent sparse presentations. -/
theorem Equivalent.conditionOnFiber [DecidableEq β] {left right : FiniteLaw α}
    (h : left.Equivalent right) (observe : α → β) (value : β) :
    Option.Rel Equivalent
      (left.conditionOnFiber observe value)
      (right.conditionOnFiber observe value) :=
  h.condition? (fun x => decide (observe x = value))

/-- A zero-mass event contributes zero even for a signed observable. -/
private theorem masked_expectRat_zero (law : FiniteLaw α) (event : α → Bool)
    (hz : law.eventMass event = 0) (value : α → ℚ) :
    law.expectRat (fun x => if event x then value x else 0) = 0 := by
  rw [eventMass, List.sum_eq_zero_iff] at hz
  unfold expectRat
  apply List.sum_eq_zero
  intro term hterm
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hterm
  have hw := hz _ (List.mem_map_of_mem ha)
  by_cases he : event a.1
  · simp [he] at hw
    simp [hw]
  · simp [he]

/-- Weighting a posterior by its observation probability cancels conditioning.
The supplied fallback contributes nothing on an impossible observation. -/
private theorem mass_mul_posterior [DecidableEq β] (law : FiniteLaw α)
    (observe : α → β) (y : β) (fallback : FiniteLaw α) (value : α → ℚ) :
    ((law.map observe).mass y : ℚ) *
      ((law.conditionOnFiber observe y).getD fallback).expectRat value =
        law.expectRat (fun x => if observe x = y then value x else 0) := by
  rw [mass, eventMass_map]
  let event := fun x => decide (observe x = y)
  cases h : law.conditionOnFiber observe y with
  | none =>
    have hz : law.eventMass event = 0 := (conditionOnFiber_eq_none_iff ..).mp h
    change (law.eventMass event : ℚ) * _ = _
    rw [hz, NNRat.cast_zero, zero_mul]
    simpa only [event, decide_eq_true_eq] using (masked_expectRat_zero law event hz value).symm
  | some posterior =>
    have hn : (law.eventMass event : ℚ) ≠ 0 := by
      intro hz
      have hnone := (conditionOnFiber_eq_none_iff law observe y).mpr (NNRat.coe_eq_zero.mp hz)
      rw [h] at hnone
      contradiction
    simp only [Option.getD_some, law.expectRat_conditionOnFiber observe y h]
    exact mul_div_cancel₀ _ hn

/-- Disintegrate a finite law along an observation, then run a continuation
depending on both observation and sample. The original law is recovered up to
semantic equivalence for every fallback on impossible fibers. Neither the
sample type nor the result type needs decidable equality or an enumeration. -/
theorem bind_conditionOnFiber [DecidableEq β] (law : FiniteLaw α)
    (observe : α → β) (fallback : β → FiniteLaw α)
    (next : β → α → FiniteLaw γ) :
    ((law.map observe).bind fun y =>
      ((law.conditionOnFiber observe y).getD (fallback y)).bind (next y)).Equivalent
    (law.bind fun x => next (observe x) x) := by
  apply equivalent_iff_expectRat.mpr
  intro value
  let ys := ((law.map observe).atoms.map Prod.fst).toFinset
  have cover : ∀ atom ∈ (law.map observe).atoms, atom.1 ∈ ys :=
    fun atom ha => List.mem_toFinset.mpr (List.mem_map_of_mem ha)
  simp only [expectRat_bind]
  rw [(law.map observe).expectRat_eq_sum_mass_of_mem ys cover]
  simp_rw [mass_mul_posterior]
  have distribute (f : β → α → ℚ) :
      ∑ y ∈ ys, law.expectRat (f y) = law.expectRat (fun x => ∑ y ∈ ys, f y x) := by
    unfold expectRat
    induction law.atoms with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib,
        ih, Finset.mul_sum]
  rw [distribute (fun y x => if observe x = y then (next y x).expectRat value else 0)]
  apply expectRat_congr_positive
  intro x hx
  obtain ⟨w, hw, _⟩ := hx
  have hmem : observe x ∈ ys := by
    apply cover (observe x, w)
    rw [map_atoms]
    exact List.mem_map_of_mem hw
  rw [Finset.sum_ite_eq, ite_eq_left hmem]

/-- Fiber conditioning is independent of the particular equality decision
procedure supplied for the observed value type. -/
theorem conditionOnFiber_decidableEq_irrel
    (first second : DecidableEq β)
    (law : FiniteLaw α) (observe : α → β) (value : β) :
    (@conditionOnFiber (α := α) (β := β)
      first law observe value) =
      (@conditionOnFiber (α := α) (β := β)
        second law observe value) := by
  have hinstance : first = second := Subsingleton.elim _ _
  subst second
  rfl

/-- Conditioning on any observation of one coordinate of an independent finite table preserves
independence and updates exactly that coordinate, up to sparse-presentation
equivalence. -/
theorem fintypePi_conditionOnFiber
    {I : Type*} [Fintype I] [LinearOrder I]
    {X : I → Type uα}
    [DecidableEq β]
    (laws : (i : I) → FiniteLaw (X i))
    (selected : I) (observe : X selected → β) (value : β) :
    Option.Rel Equivalent
      ((fintypePi laws).conditionOnFiber
        (fun tuple => observe (tuple selected)) value)
      ((laws selected).conditionOnFiber observe value |>.map
        (fun selectedLaw =>
          fintypePi
            (Function.update laws selected selectedLaw))) := by
  classical
  let selectedEvent : X selected → Bool :=
    fun outcome => decide (observe outcome = value)
  have heventMass :
      (fintypePi laws).eventMass
          (fun tuple => decide (observe (tuple selected) = value)) =
        (laws selected).eventMass selectedEvent := by
    have hmarginal :=
      (fintypePi_map_apply laws selected).eventMass selectedEvent
    rw [eventMass_map] at hmarginal
    simpa [selectedEvent, Function.comp_def] using hmarginal
  cases hselected : (laws selected).conditionOnFiber observe value with
  | none =>
      have hselectedZero :
          (laws selected).eventMass selectedEvent = 0 := by
        exact (conditionOnFiber_eq_none_iff
          (laws selected) observe value).1 hselected
      have hproductZero :
          (fintypePi laws).eventMass
            (fun tuple => decide (observe (tuple selected) = value)) = 0 := by
        rw [heventMass, hselectedZero]
      have hproduct :
          (fintypePi laws).conditionOnFiber
              (fun tuple => observe (tuple selected)) value = none :=
        (conditionOnFiber_eq_none_iff
          (fintypePi laws) (fun tuple => observe (tuple selected)) value).2
          hproductZero
      rw [hproduct]
      simp only [Option.map]
      exact Option.Rel.none
  | some selectedLaw =>
      have hselectedNonzero :
          (laws selected).eventMass selectedEvent ≠ 0 := by
        intro hzero
        have hnone := (conditionOnFiber_eq_none_iff
          (laws selected) observe value).2 hzero
        rw [hselected] at hnone
        exact Option.some_ne_none _ hnone
      have hproductNonzero :
          (fintypePi laws).eventMass
              (fun tuple => decide (observe (tuple selected) = value)) ≠ 0 := by
        rw [heventMass]
        exact hselectedNonzero
      have hproductSome :
          (fintypePi laws).conditionOnFiber
              (fun tuple => observe (tuple selected)) value ≠ none := by
        intro hnone
        exact hproductNonzero
          ((conditionOnFiber_eq_none_iff
            (fintypePi laws) (fun tuple => observe (tuple selected)) value).1
            hnone)
      obtain ⟨productLaw, hproduct⟩ :=
        Option.ne_none_iff_exists'.mp hproductSome
      rw [hproduct]
      simp only [Option.map]
      apply Option.Rel.some
      apply Equivalent.of_mass_eq
      intro tuple
      rw [mass_conditionOnFiber
          (fintypePi laws) (fun tuple => observe (tuple selected)) value
          productLaw hproduct tuple,
        fintypePi_mass, heventMass,
        Fintype.prod_eq_mul_prod_subtype_ne _ selected]
      have hrest :
          (∏ i : {i : I // i ≠ selected},
            (Function.update laws selected
              selectedLaw i.1).mass
                (tuple i.1)) =
            ∏ i : {i : I // i ≠ selected},
              (laws i.1).mass (tuple i.1) := by
        apply Finset.prod_congr rfl
        intro i _
        unfold Function.update
        split
        · rename_i heq
          exact (i.2 heq).elim
        · rfl
      have hupdatedProduct :
          (∏ i : I,
            (Function.update laws selected
              selectedLaw i).mass
                (tuple i)) =
            selectedLaw.mass (tuple selected) *
              ∏ i : {i : I // i ≠ selected},
                (laws i.1).mass (tuple i.1) := by
        rw [Fintype.prod_eq_mul_prod_subtype_ne _ selected]
        rw [show
          Function.update laws selected
              selectedLaw selected = selectedLaw by
              simp [Function.update], hrest]
      rw [fintypePi_mass
          (Function.update laws selected selectedLaw) tuple,
        hupdatedProduct,
        mass_conditionOnFiber (laws selected) observe value
          selectedLaw hselected]
      change
        (if observe (tuple selected) = value then
            ((laws selected).mass (tuple selected) *
              ∏ i : {i : I // i ≠ selected},
                (laws i.1).mass (tuple i.1)) /
                  (laws selected).eventMass selectedEvent
          else 0) =
          (if observe (tuple selected) = value then
              (laws selected).mass (tuple selected) /
                (laws selected).eventMass selectedEvent
            else 0) *
              ∏ i : {i : I // i ≠ selected},
                (laws i.1).mass (tuple i.1)
      by_cases heq : observe (tuple selected) = value
      · simp [selectedEvent, heq, div_mul_eq_mul_div]
      · simp [heq]

/-- Conditioning one coordinate of an independent finite table preserves
independence and updates exactly that coordinate, up to sparse-presentation
equivalence. -/
theorem fintypePi_conditionOnFiber_apply
    {I : Type*} [Fintype I] [LinearOrder I]
    {X : I → Type uα}
    [∀ i, DecidableEq (X i)]
    (laws : (i : I) → FiniteLaw (X i))
    (selected : I) (value : X selected) :
    Option.Rel Equivalent
      ((fintypePi laws).conditionOnFiber
        (fun tuple => tuple selected) value)
      ((laws selected).conditionOnFiber id value |>.map
        (fun selectedLaw =>
          fintypePi
            (Function.update laws selected selectedLaw))) := by
  classical
  exact fintypePi_conditionOnFiber laws selected id value

end FiniteLaw
