import AlejandroPlayground.Bounds
import AlejandroPlayground.LinearClause
import AlejandroPlayground.PrimeFieldLinear
import AlejandroPlayground.EquivalenceInference

namespace Explanations

/-! ## Certificates -/

/-- The constructors encode rule names and the identifiers of their premises. -/
inductive Cert (pc : pConfig) where
  | eqZero (i : Nat)
  | distrib (i : Nat)
  | distribEqZero (i : Nat)
  | lightweightConflict (i j : Nat)
  | domainPropagation (i : Nat) (b : ZMod pc.p)
  | monomialZero (i j : Nat)
  | monomialValue (definition : Nat) (values : List Nat)
  | equivalence (equalities : List Nat) (definition1 definition2 : Nat)
  | binary (i : Nat)
  | constant (i : Nat)
  | mergeRoots (i j : Nat)
  | exp (i : Nat) (k : Nat)
  | mult (i j : Nat)
  | sum (i j : Nat)
  | knownRoots (i j : Nat)
  | updateSignalBounds (i j : Nat)

/-- A step contains only the rule, its parameters and premise indices. -/
abbrev Step (pc : pConfig) := Cert pc

/-! ## Safe lookup of atomic premises -/

/-- Reject missing indices and disjunctive facts when an atomic premise is needed. -/
def getAtom {pc : pConfig} (Γ : Ctx pc) (i : Nat) : Option (Cstr pc) :=
  match Γ[i]? with
  | some (.cstr g) => some g
  | _ => none

private theorem getAtom_sound {pc : pConfig} {ρ : Nat → ZMod pc.p}
    {Γ : Ctx pc} (hΓ : Γ.holds ρ) {i : Nat} {g : Cstr pc}
    (hg : getAtom Γ i = some g) : g.holds ρ := by
  unfold getAtom at hg
  cases hi : Γ[i]? with
  | none => simp [hi] at hg
  | some f =>
    cases f with
    | or _ _ => simp [hi] at hg
    | cstr d =>
      have hd : d = g := by simpa [hi] using hg
      subst g
      exact hΓ (.cstr d) (List.mem_of_getElem? hi)

/-- Fetch an arbitrarily long, ordered list of atomic premises. -/
def getAtoms {pc : pConfig} (Γ : Ctx pc) : List Nat → Option (List (Cstr pc))
  | [] => some []
  | i :: is => do
      let g ← getAtom Γ i
      let gs ← getAtoms Γ is
      return g :: gs

private theorem getAtoms_sound {pc : pConfig} {ρ : Nat → ZMod pc.p}
    {Γ : Ctx pc} (hΓ : Γ.holds ρ) :
    ∀ (is : List Nat) (gs : List (Cstr pc)),
      getAtoms Γ is = some gs → ∀ g ∈ gs, g.holds ρ := by
  intro is
  induction is with
  | nil =>
      intro gs h
      simp [getAtoms] at h
      subst gs
      simp
  | cons i is ih =>
      intro gs h
      cases hi : getAtom Γ i with
      | none => simp [getAtoms, hi] at h
      | some g =>
        cases his : getAtoms Γ is with
        | none => simp [getAtoms, hi, his] at h
        | some rest =>
          have hgs : g :: rest = gs := by
            simpa [getAtoms, hi, his] using h
          subst gs
          intro d hd
          rcases List.mem_cons.mp hd with hd | hd
          · subst d
            exact getAtom_sound hΓ hi
          · exact ih rest his d hd

/-! ## Special adapters for rules whose original checkers operate on `Cstr` -/

/-- A canonical false clause, used to record a detected contradiction. -/
def falseClause {pc : pConfig} : Clause pc :=
  .cstr (.nez (.const 0))

def checkConflict {pc : pConfig} (Γ : Ctx pc) (i j : Nat)
    (c : Clause pc) : Bool :=
  match getAtom Γ i, getAtom Γ j with
  | some g1, some g2 =>
      ruleLightweightConflict g1 g2 && decide (c = falseClause)
  | _, _ => false

private theorem checkConflict_sound {pc : pConfig} {ρ : Nat → ZMod pc.p}
    {Γ : Ctx pc} (hΓ : Γ.holds ρ) (i j : Nat) (c : Clause pc)
    (hc : checkConflict Γ i j c = true) : c.holds ρ := by
  cases hi : getAtom Γ i with
  | none => simp [checkConflict, hi] at hc
  | some g1 =>
    cases hj : getAtom Γ j with
    | none => simp [checkConflict, hi, hj] at hc
    | some g2 =>
      have hcheck : ruleLightweightConflict g1 g2 = true := by
        have hpair : ruleLightweightConflict g1 g2 &&
            decide (c = falseClause) = true := by
          simpa [checkConflict, hi, hj] using hc
        exact (Bool.and_eq_true_iff.mp hpair).1
      exact False.elim <| ruleLightweightConflictSound g1 g2 ρ hcheck
        (getAtom_sound hΓ hi) (getAtom_sound hΓ hj)

def checkDomain {pc : pConfig} (Γ : Ctx pc) (i : Nat)
    (b : ZMod pc.p) (c : Clause pc) : Bool :=
  match getAtom Γ i, c with
  | some g, .cstr d =>
      decide (ruleDomainPropagationParametric g b = some d)
  | _, _ => false

private theorem checkDomain_sound {pc : pConfig} {ρ : Nat → ZMod pc.p}
    {Γ : Ctx pc} (hΓ : Γ.holds ρ) (i : Nat)
    (b : ZMod pc.p) (c : Clause pc)
    (hc : checkDomain Γ i b c = true) : c.holds ρ := by
  cases hi : getAtom Γ i with
  | none => simp [checkDomain, hi] at hc
  | some g =>
    cases c with
    | or _ _ => simp [checkDomain, hi] at hc
    | cstr d =>
      have hr : ruleDomainPropagationParametric g b = some d := by
        simpa only [checkDomain, hi, decide_eq_true_eq] using hc
      exact ruleDomainPropagationParametricSound ρ g d b
        (getAtom_sound hΓ hi) hr

/-- Lift a two-premise atomic checker to a context of clauses. -/
private def checkAtomicBinary {pc : pConfig}
    (rule : Cstr pc → Cstr pc → Cstr pc → Bool)
    (Γ : Ctx pc) (i j : Nat) (c : Clause pc) : Bool :=
  match getAtom Γ i, getAtom Γ j, c with
  | some g1, some g2, .cstr d => rule g1 g2 d
  | _, _, _ => false

private theorem checkAtomicBinary_sound {pc : pConfig} {ρ : Nat → ZMod pc.p}
    {Γ : Ctx pc} (hΓ : Γ.holds ρ) (i j : Nat) (c : Clause pc)
    (rule : Cstr pc → Cstr pc → Cstr pc → Bool)
    (hs : ∀ g1 g2 d, g1.holds ρ → g2.holds ρ →
      rule g1 g2 d = true → d.holds ρ)
    (hc : checkAtomicBinary rule Γ i j c = true) : c.holds ρ := by
  cases hi : getAtom Γ i with
  | none => simp [checkAtomicBinary, hi] at hc
  | some g1 =>
    cases hj : getAtom Γ j with
    | none => simp [checkAtomicBinary, hi, hj] at hc
    | some g2 =>
      cases c with
      | or _ _ => simp [checkAtomicBinary, hi, hj] at hc
      | cstr d =>
        have hr : rule g1 g2 d = true := by
          simpa only [checkAtomicBinary, hi, hj] using hc
        exact hs g1 g2 d (getAtom_sound hΓ hi) (getAtom_sound hΓ hj) hr

def checkMonomialValue {pc : pConfig} (Γ : Ctx pc)
    (i : Nat) (is : List Nat) (c : Clause pc) : Bool :=
  match getAtom Γ i, getAtoms Γ is, c with
  | some d, some gs, .cstr goal => ruleMonomialValue d gs goal
  | _, _, _ => false

private theorem checkMonomialValue_sound {pc : pConfig} {ρ : Nat → ZMod pc.p}
    {Γ : Ctx pc} (hΓ : Γ.holds ρ) (i : Nat) (is : List Nat)
    (c : Clause pc) (hc : checkMonomialValue Γ i is c = true) :
    c.holds ρ := by
  cases hi : getAtom Γ i with
  | none => simp [checkMonomialValue, hi] at hc
  | some d =>
    cases his : getAtoms Γ is with
    | none => simp [checkMonomialValue, hi, his] at hc
    | some gs =>
      cases c with
      | or _ _ => simp [checkMonomialValue, hi, his] at hc
      | cstr goal =>
        have hr : ruleMonomialValue d gs goal = true := by
          simpa [checkMonomialValue, hi, his] using hc
        exact ruleMonomialValueSound d gs goal ρ hr
          (getAtom_sound hΓ hi) (getAtoms_sound hΓ is gs his)

def checkEquivalence {pc : pConfig} (Γ : Ctx pc)
    (is : List Nat) (i j : Nat) (c : Clause pc) : Bool :=
  match getAtoms Γ is, getAtom Γ i, getAtom Γ j, c with
  | some eqs, some g1, some g2, .cstr goal => ruleEquivalence eqs g1 g2 goal
  | _, _, _, _ => false

private theorem checkEquivalence_sound {pc : pConfig} {ρ : Nat → ZMod pc.p}
    {Γ : Ctx pc} (hΓ : Γ.holds ρ) (is : List Nat) (i j : Nat)
    (c : Clause pc) (hc : checkEquivalence Γ is i j c = true) :
    c.holds ρ := by
  cases his : getAtoms Γ is with
  | none => simp [checkEquivalence, his] at hc
  | some eqs =>
    cases hi : getAtom Γ i with
    | none => simp [checkEquivalence, his, hi] at hc
    | some g1 =>
      cases hj : getAtom Γ j with
      | none => simp [checkEquivalence, his, hi, hj] at hc
      | some g2 =>
        cases c with
        | or _ _ => simp [checkEquivalence, his, hi, hj] at hc
        | cstr goal =>
          have hr : ruleEquivalence eqs g1 g2 goal = true := by
            simpa [checkEquivalence, his, hi, hj] using hc
          exact ruleEquivalenceSound eqs g1 g2 goal
            (getAtoms_sound hΓ is eqs his)
            (getAtom_sound hΓ hi) (getAtom_sound hΓ hj) hr

/-! ## Lift the existing Boolean checkers from premises to context indices -/

private theorem unarySound {pc : pConfig} {ρ : Nat → ZMod pc.p}
    (Γ : Ctx pc) (c : Clause pc) (i : Nat)
    (rule : Clause pc → Clause pc → Bool)
    (hs : ∀ g, g ∈ Γ → rule g c = true → c.holds ρ)
    (h : (match Γ[i]? with | some g => rule g c | none => false) = true) :
    c.holds ρ := by
  cases hi : Γ[i]? with
  | none => simp [hi] at h
  | some g =>
    have hr : rule g c = true := by simpa [hi] using h
    exact hs g (List.mem_of_getElem? hi) hr

private theorem binarySound {pc : pConfig} {ρ : Nat → ZMod pc.p}
    (Γ : Ctx pc) (c : Clause pc) (i j : Nat)
    (rule : Clause pc → Clause pc → Clause pc → Bool)
    (hs : ∀ g1 g2, g1 ∈ Γ → g2 ∈ Γ →
      rule g1 g2 c = true → c.holds ρ)
    (h : (match Γ[i]?, Γ[j]? with
      | some g1, some g2 => rule g1 g2 c
      | _, _ => false) = true) : c.holds ρ := by
  cases hi : Γ[i]? with
  | none => simp [hi] at h
  | some g1 =>
    cases hj : Γ[j]? with
    | none => simp [hi, hj] at h
    | some g2 =>
      have hr : rule g1 g2 c = true := by simpa [hi, hj] using h
      exact hs g1 g2 (List.mem_of_getElem? hi)
        (List.mem_of_getElem? hj) hr

/-- Validate an internally generated candidate using the existing sound rules. -/
private def checkCert {pc : pConfig} (Γ : Ctx pc) (c : Clause pc) : Cert pc → Bool
  | .eqZero i =>
      match Γ[i]? with
      | some g => ruleEqZero g c
      | none => false
  | .distrib i =>
      match Γ[i]? with
      | some g => ruleDistrib g c
      | none => false
  | .distribEqZero i =>
      match Γ[i]? with
      | some g => ruleDistribEqZero g c
      | none => false
  | .lightweightConflict i j => checkConflict Γ i j c
  | .domainPropagation i b => checkDomain Γ i b c
  | .monomialZero i j => checkAtomicBinary ruleMonomialZero Γ i j c
  | .monomialValue i is => checkMonomialValue Γ i is c
  | .equivalence is i j => checkEquivalence Γ is i j c
  | .binary i =>
      match Γ[i]? with
      | some g => ruleBinary g c
      | none => false
  | .constant i =>
      match Γ[i]? with
      | some g => ruleConstant g c
      | none => false
  | .mergeRoots i j =>
      match Γ[i]?, Γ[j]? with
      | some g1, some g2 => ruleMergeRoots g1 g2 c
      | _, _ => false
  | .exp i k =>
      match Γ[i]? with
      | some g => decide (ruleExpParametric g k = some c)
      | none => false
  | .mult i j => checkAtomicBinary ruleMult Γ i j c
  | .sum i j => checkAtomicBinary ruleSum Γ i j c
  | .knownRoots i j => checkAtomicBinary ruleKnownRoots Γ i j c
  | .updateSignalBounds i j => checkAtomicBinary ruleUpdateSignalBounds Γ i j c

/-- Soundness of one accepted step, by delegation to existing rule soundness lemmas. -/
private theorem checkCert_sound {pc : pConfig} {ρ : Nat → ZMod pc.p}
    {Γ : Ctx pc} {c : Clause pc}
    (w : Cert pc) (hΓ : Γ.holds ρ)
    (hc : checkCert Γ c w = true) : c.holds ρ := by
  cases w with
  | eqZero i =>
      exact unarySound Γ c i ruleEqZero
        (fun g hg hr => ruleEqZeroSound (Γ := Γ) (ρ := ρ) hΓ hg hr) hc
  | distrib i =>
      exact unarySound Γ c i ruleDistrib
        (fun g hg hr => ruleDistribSound (Γ := Γ) (ρ := ρ) hΓ hg hr) hc
  | distribEqZero i =>
      exact unarySound Γ c i ruleDistribEqZero
        (fun g hg hr => ruleDistribEqZeroSound (Γ := Γ) (ρ := ρ) hΓ hg hr) hc
  | lightweightConflict i j =>
      exact checkConflict_sound hΓ i j c hc
  | domainPropagation i b =>
      exact checkDomain_sound hΓ i b c hc
  | monomialZero i j =>
      exact checkAtomicBinary_sound hΓ i j c ruleMonomialZero
        (fun g1 g2 d h1 h2 hr =>
          ruleMonomialZeroSound g1 g2 d ρ hr h1 h2) hc
  | monomialValue i is =>
      exact checkMonomialValue_sound hΓ i is c hc
  | equivalence is i j =>
      exact checkEquivalence_sound hΓ is i j c hc
  | binary i =>
      exact unarySound Γ c i ruleBinary
        (fun g hg hr => ruleBinarySound ρ g c hr (hΓ g hg)) hc
  | constant i =>
      exact unarySound Γ c i ruleConstant
        (fun g hg hr => ruleConstantSound ρ g c hr (hΓ g hg)) hc
  | mergeRoots i j =>
      exact binarySound Γ c i j ruleMergeRoots
        (fun g1 g2 hg1 hg2 hr =>
          ruleMergeRootsSound ρ g1 g2 c (hΓ g1 hg1) (hΓ g2 hg2) hr) hc
  | exp i k =>
      exact unarySound Γ c i
        (fun g d => decide (ruleExpParametric g k = some d))
        (fun g hg hr => ruleExpParametricSound ρ g c k (hΓ g hg)
          (of_decide_eq_true hr)) hc
  | mult i j =>
      exact checkAtomicBinary_sound hΓ i j c ruleMult
        (fun g1 g2 d h1 h2 hr => ruleMultSound ρ g1 g2 d h1 h2 hr) hc
  | sum i j =>
      exact checkAtomicBinary_sound hΓ i j c ruleSum
        (fun g1 g2 d h1 h2 hr => ruleSumSound ρ g1 g2 d h1 h2 hr) hc
  | knownRoots i j =>
      exact checkAtomicBinary_sound hΓ i j c ruleKnownRoots
        (fun g1 g2 d h1 h2 hr => ruleKnownRootsSound ρ g1 g2 d h1 h2 hr) hc
  | updateSignalBounds i j =>
      exact checkAtomicBinary_sound hΓ i j c ruleUpdateSignalBounds
        (fun g1 g2 d h1 h2 hr => ruleUpdateSignalBoundsSound ρ g1 g2 d h1 h2 hr) hc


/-! ## Conclusion synthesis

The candidate generator is not trusted: every result is checked by `checkCert`.
Only R5 and R12 receive additional parameters. The other rules reconstruct
a candidate from the referenced premises.
-/

/-- Local equivalent of the private lookup in PrimeFieldLinear.lean.
    The existing checker still independently verifies the proposed value. -/
private def lookupFixedValue {pc : pConfig}
    (x : Nat) : List (Cstr pc) → Option (ZMod pc.p)
  | [] => none
  | .eq (.var y) (.const a) :: gs =>
      if x = y then some a else lookupFixedValue x gs
  | _ :: gs => lookupFixedValue x gs

private def proposeMonomialValue {pc : pConfig}
    (gs : List (Cstr pc)) : Expr pc → Option (ZMod pc.p)
  | .var x => lookupFixedValue x gs
  | .const a => some a
  | .mul a b => do
      let va ← proposeMonomialValue gs a
      let vb ← proposeMonomialValue gs b
      return va * vb
  | .neg a => do
      let va ← proposeMonomialValue gs a
      return -va
  | .add _ _ => none

/-- Reconstruct a candidate conclusion using only the explanation and context. -/
private def propose {pc : pConfig} (Γ : Ctx pc) :
    Cert pc → Option (Clause pc)
  | .eqZero i =>
      match Γ[i]? with
      | some (.cstr (.eqz (.mul a b))) =>
          some (.or (.cstr (.eqz a)) (.cstr (.eqz b)))
      | _ => none
  | .distrib i =>
      match Γ[i]? with
      | some (.cstr (.eqz (.add (.mul a b) (.mul _ d)))) =>
          some (.cstr (.eqz (.mul a (.add b d))))
      | _ => none
  | .distribEqZero i =>
      match Γ[i]? with
      | some (.cstr (.eqz (.add (.mul a b) (.mul _ d)))) =>
          some (.or (.cstr (.eqz a)) (.cstr (.eqz (.add b d))))
      | _ => none
  | .lightweightConflict _ _ => some falseClause
  | .domainPropagation i b => do
      let g ← getAtom Γ i
      let d ← ruleDomainPropagationParametric g b
      return .cstr d
  | .monomialZero i _ =>
      match getAtom Γ i with
      | some (.eq (.var v) _) =>
          some (.cstr (.eq (.var v) (.const 0)))
      | _ => none
  | .monomialValue i is => do
      let d ← getAtom Γ i
      let gs ← getAtoms Γ is
      match d with
      | .eq (.var v) m =>
          let a ← proposeMonomialValue gs m
          return .cstr (.eq (.var v) (.const a))
      | _ => none
  | .equivalence _ i j =>
      match getAtom Γ i, getAtom Γ j with
      | some (.eq (.var y) _), some (.eq (.var y') _) =>
          some (.cstr (.eq (.var y) (.var y')))
      | _, _ => none
  | .binary i =>
      match Γ[i]? with
      | some (.cstr (.eqz (.add (.mul (.var x) (.var _))
          (.neg (.var _))))) =>
          some (.cstr (.range (.var x) 0 1))
      | _ => none
  | .constant i =>
      match Γ[i]? with
      | some (.cstr (.eq (.var x) (.const v))) =>
          let a := toSigned v
          some (.cstr (.range (.var x) a a))
      | _ => none
  | .mergeRoots i j =>
      match getAtom Γ i, getAtom Γ j with
      | some (.range (.var x) l1 u1), some (.range (.var _) l2 u2) =>
          some (.cstr (.range (.var x) (max l1 l2) (min u1 u2)))
      | _, _ => none
  | .exp i k => do
      let g ← Γ[i]?
      ruleExpParametric g k
  | .mult i j =>
      match getAtom Γ i, getAtom Γ j with
      | some (.range e1 l1 u1), some (.range e2 l2 u2) =>
          let l := min (min (l1*l2) (l1*u2)) (min (u1*l2) (u1*u2))
          let u := max (max (l1*l2) (l1*u2)) (max (u1*l2) (u1*u2))
          some (.cstr (.range (.mul e1 e2) l u))
      | _, _ => none
  | .sum i j =>
      match getAtom Γ i, getAtom Γ j with
      | some (.range e1 l1 u1), some (.range e2 l2 u2) =>
          some (.cstr (.range (.add e1 e2) (l1+l2) (u1+u2)))
      | _, _ => none
  | .knownRoots _ j =>
      match getAtom Γ j with
      | some (.eqz (.add _ (.neg f))) =>
          match getRoots f with
          | some (x, v :: vs) =>
              let a := toSigned v
              let ss := vs.map toSigned
              some (.cstr (.range (.var x)
                (ss.foldl min a) (ss.foldl max a)))
          | _ => none
      | _ => none
  | .updateSignalBounds i j =>
      match getAtom Γ i, getAtom Γ j with
      | some (.eq (.var x) _), some (.range _ l u) =>
          some (.cstr (.range (.var x) l u))
      | _, _ => none

/-- The public interface: infer and verify one conclusion. -/
def inferStep {pc : pConfig} (Γ : Ctx pc)
    (w : Step pc) : Option (Clause pc) :=
  match propose Γ w with
  | some c => if checkCert Γ c w then some c else none
  | none => none

theorem inferStep_sound {pc : pConfig} {ρ : Nat → ZMod pc.p}
    {Γ : Ctx pc} {w : Step pc} {c : Clause pc}
    (hΓ : Γ.holds ρ) (h : inferStep Γ w = some c) :
    c.holds ρ := by
  cases hp : propose Γ w with
  | none => simp [inferStep, hp] at h
  | some d =>
      by_cases hc : checkCert Γ d w = true
      · have he : d = c := by simpa [inferStep, hp, hc] using h
        subst c
        exact checkCert_sound w hΓ hc
      · simp [inferStep, hp, hc] at h

/-! ## Derivations -/

/-- Append each verified conclusion; original fact indices remain stable. -/
def checkAll {pc : pConfig} : Ctx pc → List (Step pc) → Option (Ctx pc)
  | Γ, [] => some Γ
  | Γ, w :: rest =>
      match inferStep Γ w with
      | some c => checkAll (Γ ++ [c]) rest
      | none => none

/-- All facts in a successfully extended context follow from the initial context. -/
theorem checkAll_sound {pc : pConfig} {ρ : Nat → ZMod pc.p} :
    ∀ (steps : List (Step pc)) (Γ Γ' : Ctx pc),
      Γ.holds ρ → checkAll Γ steps = some Γ' → Γ'.holds ρ := by
  intro steps
  induction steps with
  | nil =>
      intro Γ Γ' hΓ he
      simp only [checkAll, Option.some.injEq] at he
      subst Γ'
      exact hΓ
  | cons w rest ih =>
      intro Γ Γ' hΓ he
      cases hc : inferStep Γ w with
      | none => simp [checkAll, hc] at he
      | some c =>
          have hnew : (Γ ++ [c]).holds ρ := by
            intro d hd
            rcases List.mem_append.mp hd with hold | hlast
            · exact hΓ d hold
            · have hd' : d = c := by
                simpa only [List.mem_singleton] using hlast
              subst d
              exact inferStep_sound hΓ hc
          have he' : checkAll (Γ ++ [c]) rest = some Γ' := by
            simpa only [checkAll, hc] using he
          exact ih (Γ ++ [c]) Γ' hnew he'

/-- The last inferred fact must be exactly the requested conclusion.
    An empty explanation list is rejected. -/
def checkFinal {pc : pConfig} (Γ : Ctx pc) (φ : Clause pc)
    (steps : List (Step pc)) : Bool :=
  match checkAll Γ steps with
  | none => false
  | some Γ' =>
      !steps.isEmpty && decide (Γ'[Γ'.length - 1]? = some φ)

theorem checkFinal_sound {pc : pConfig} (Γ : Ctx pc) (φ : Clause pc)
    (steps : List (Step pc))
    (hc : checkFinal Γ φ steps = true) :
    ∀ ρ : Nat → ZMod pc.p, Γ.holds ρ → φ.holds ρ := by
  intro ρ hΓ
  cases he : checkAll Γ steps with
  | none => simp [checkFinal, he] at hc
  | some Γ' =>
      have hlast : Γ'[Γ'.length - 1]? = some φ := by
        have hp : (!steps.isEmpty &&
            decide (Γ'[Γ'.length - 1]? = some φ)) = true := by
          simpa only [checkFinal, he] using hc
        exact of_decide_eq_true (Bool.and_eq_true_iff.mp hp).2
      exact checkAll_sound steps Γ Γ' hΓ he φ (List.mem_of_getElem? hlast)

/-! ## Example: known roots, parametrized powers, and propagation of bounds

Over F_23, the roots of x² - 3x + 2 are 1 and 2.
If y = x³ + x in the field, the integer evaluation lies in [2,10],
which is contained in the signed interval [-11,11].
-/

section Example

private def demoPc : pConfig := { p := 23, p_prime := by decide }
private def x : Expr demoPc := .var 0
private def y : Expr demoPc := .var 1
private def x2 : Expr demoPc := powExpr 0 2
private def x3 : Expr demoPc := .mul x2 x
private def e : Expr demoPc := .add x3 x
private def poly : Expr demoPc :=
  .add (.sub (.mul x x) (.mul (.const 3) x)) (.const 2)
private def factors : Expr demoPc :=
  .mul (.sub x (.const 1)) (.sub x (.const 2))

private def demoCtx : Ctx demoPc :=
  [ .cstr (.eqz poly),                -- F0
    .cstr (.eq poly factors),         -- F1
    .cstr (.eq y e) ]                 -- F2

private def demoGoal : Clause demoPc := .cstr (.range y 2 10)

private def demoSteps : List (Step demoPc) :=
  [ .knownRoots 0 1,                   -- F3: 1 <= x <= 2
    .exp 3 2,                         -- F4: 1 <= x*x <= 4
    .mult 4 3,                        -- F5: 1 <= (x*x)*x <= 8
    .sum 5 3,                         -- F6: 2 <= (x*x)*x+x <= 10
    .updateSignalBounds 2 6 ]         -- F7: 2 <= y <= 10

example : checkFinal demoCtx demoGoal demoSteps = true := by decide

theorem demo_sound :
    ∀ ρ : Nat → ZMod demoPc.p,
      demoCtx.holds ρ → demoGoal.holds ρ :=
  checkFinal_sound demoCtx demoGoal demoSteps (by decide)

-- Parameter b is provided, not the conclusion.
private def fixedCtx : Ctx demoPc :=
  [.cstr (.eq (.var 2) (.const 3))]

example : inferStep fixedCtx (.domainPropagation 0 4) =
    some (.cstr (.ne (.var 2) (.const 4))) := by decide

example : inferStep fixedCtx (.domainPropagation 0 3) = none := by decide

-- R12 now handles k = 0.
example : inferStep [.cstr (.range x 1 2)] (.exp 0 0) =
    some (.cstr (.range (.const 1) 1 1)) := by decide

-- A future or missing reference is rejected.
example : inferStep demoCtx (.exp 3 2) = none := by decide

-- Earlier or merely weaker conclusions do not satisfy the final check.
example : checkFinal demoCtx (.cstr (.range x 1 2)) demoSteps = false := by decide
example : checkFinal demoCtx (.cstr (.range y 1 10)) demoSteps = false := by decide
example : checkFinal demoCtx (.cstr (.eqz poly)) [] = false := by decide

-- A disjunction cannot be used as if it were an atomic premise.
example : inferStep
    [.or (.cstr (.range x 1 2)) (.cstr (.range x 3 4))]
    (.exp 0 2) = none := by decide


-- R1–R3: factorization and zero-product inference.
private def distributivePremise : Clause demoPc :=
  .cstr (.eqz (.add (.mul x x) (.mul x (.neg (.const 1)))))
private def distributiveFactored : Clause demoPc :=
  .cstr (.eqz (.mul x (.add x (.neg (.const 1)))))
private def distributiveGoal : Clause demoPc :=
  .or (.cstr (.eqz x)) (.cstr (.eqz (.add x (.neg (.const 1)))))

example : inferStep [distributivePremise] (.distrib 0) =
    some distributiveFactored := by decide
example : inferStep [distributiveFactored] (.eqZero 0) =
    some distributiveGoal := by decide
example : checkFinal [distributivePremise] distributiveGoal
    [.distrib 0, .eqZero 1] = true := by decide
example : checkFinal [distributivePremise] distributiveGoal
    [.distribEqZero 0] = true := by decide

-- R4: both forms of lightweight conflict.
example : inferStep
    (fixedCtx ++ [.cstr (.eq (.var 2) (.const 4))])
    (.lightweightConflict 0 1) = some falseClause := by decide
example : inferStep
    (fixedCtx ++ [.cstr (.ne (.var 2) (.const 3))])
    (.lightweightConflict 0 1) = some falseClause := by decide

-- R6/R7: propagation of a zero or computed monomial value.
private def monoDef : Clause demoPc := .cstr (.eq (.var 2) (.mul x y))

example : inferStep [monoDef, .cstr (.eq x (.const 0))]
    (.monomialZero 0 1) =
    some (.cstr (.eq (.var 2) (.const 0))) := by decide
example : inferStep [monoDef, .cstr (.eq x (.const 2)),
    .cstr (.eq y (.const 3))] (.monomialValue 0 [1, 2]) =
    some (.cstr (.eq (.var 2) (.const 6))) := by decide
example : inferStep [monoDef, .cstr (.eq x (.const 2))]
    (.monomialValue 0 [1]) = none := by decide

-- R8: equality of two signals with equivalent inputs.
example : inferStep
    ([.cstr (.eq x y),
      .cstr (.eq (.var 2) (.mul x x)),
      .cstr (.eq (.var 3) (.mul y y))] : Ctx demoPc)
    (.equivalence [0] 1 2) =
    some (.cstr (.eq (.var 2) (.var 3))) := by decide

-- R9–R11: binary and constant bounds, followed by their intersection.
example : checkFinal
    ([.cstr (.eqz (.sub (.mul x x) x)),
      .cstr (.eq x (.const 1))] : Ctx demoPc)
    (.cstr (.range x 1 1))
    [.binary 0, .constant 1, .mergeRoots 2 3] = true := by decide

-- A candidate constructed from mismatched polynomials is rejected.
example : inferStep
    ([.cstr (.eqz poly), .cstr (.eq (.const 0) factors)] : Ctx demoPc)
    (.knownRoots 0 1) = none := by decide

-- An integer interval outside the signed range cannot be transferred unchanged.
example : inferStep
    ([.cstr (.eq y e), .cstr (.range e 12 15)] : Ctx demoPc)
    (.updateSignalBounds 0 1) = none := by decide

#print axioms demo_sound

end Example

end Explanations
