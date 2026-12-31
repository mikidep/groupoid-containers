-- BEGIN VIBE
-- Adapted 2026-12-31 from 1Lab (the1lab/1lab@a160bd93), for Agda 2.9 and Cubical.
-- SPDX-License-Identifier: AGPL-3.0-only (see LICENSE-1Lab)
module Reflection.Helpers.Copattern where

open import Reflection.Helpers.TC
open import Reflection.Helpers.Subst
open import Reflection.Helpers.Signature

--------------------------------------------------------------------------------
-- Macros for manipulating copattern definitions.

-- Make a top-level copattern binding for an existing record.
-- TODO: check vibe
make-copattern : Bool → Name → Term → Term → TC ⊤
make-copattern declare? def-name tm tp = do
  -- Ensure that codomain is a record type.
  let tele , cod-tp = pi-view tp
  def rec-name params ← pure cod-tp
    where _ → typeError (strErr "make-copattern: codomain of " ∷ termErr tp ∷ strErr " is not a record type." ∷ [])

  let inst-tm = apply-tm* (raise (length tele) tm) (tel→args 0 tele)

  -- Construct copattern clauses for each field.
  ctor , fields ← get-record-type rec-name
  clauses ←
    extend-context* tele $
    for fields λ where (arg field-info field-name) → do
      -- Infer the type of the field with all known arguments instantiated.
      field-tp ← inferType (def field-name (argN inst-tm ∷ []))

      -- Agda will insert implicits when defining copatterns even with
      -- 'withExpandLast false', so we need to do implicit instantiation
      -- by hand. There are also cases where it's better to fully
      -- eta-expand than not (e.g. the 'helper' we're expanding has a
      -- field defined by lazy matching, which does not reduce unless
      -- applied, and would cause duplication of the big input term). So
      -- we fully eta-expand clauses here.  First, we strip off all
      -- leading quantifiers from the field type.
      let
        (field-tele , tp) = pi-view field-tp
        nargs = length field-tele
        clause-tele = tele ++ field-tele

      -- Construct the pattern portion of the clause, making sure to
      -- bind all variables. Note that copattern projections are always
      -- visible.
      let
        pat = tel→pats nargs tele ++
          arg (set-visibility visible field-info) (proj field-name) ∷
          tel→pats 0 field-tele

      -- Construct the body of the clause, making sure to apply all
      -- arguments bound outside the copattern match, and apply the
      -- eta-expanded arguments. We also need to apply all of the
      -- implicit arguments to 'tm'.
      body ←
        extend-context* field-tele $
        reduce (def field-name (raise nargs inst-tm v∷ tel→args 0 field-tele))

      -- Construct the final clause.
      pure $ clause clause-tele pat body

  -- Define a copattern binding, and predeclare its type if required.
  case declare? of λ where
    true  → declareDef (argN def-name) tp <|> pure tt
    false → pure tt

  -- Construct the final copattern.
  defineFun def-name clauses

-- Repack a record type.
-- Will also accept functions into record types like `A → Record`,
-- and will perform a pointwise repacking.
-- TODO: check vibe
repack-record : Term → Term → TC Term
repack-record tm tp = do
  -- Ensure that codomain is a record type.
  tele , cod-tp ← pi-view <$> reduce tp
  def rec-name params ← pure cod-tp
    where _ → typeError (strErr "repack-record: codomain of " ∷ termErr tp ∷ strErr " is not a record type." ∷ [])

  -- Instantiate the term with all telescope arguments to saturate it.
  let inst-tm = apply-tm* (raise (length tele) tm) (tel→args 0 tele)

  -- Construct fields for each projection.
  ctor , fields ← get-record-type rec-name
  args ←
    extend-context* tele $
    for fields λ where (arg field-info field-name) → arg field-info <$> reduce (def field-name (argN inst-tm ∷ []))

  -- Build a pointwise repacking.
  pure (tel→lam tele (con ctor args))

-- Helper for the 'define' macros; Unifies the given goal with the type
-- of the given function, if it has been defined. If the function has
-- not been defined, and the first argument is 'false', then an error is
-- raised.
-- TODO: check vibe
type-for : String → Bool → Name → Term → TC ⊤
type-for tac decl? fun goal with decl?
... | true  = (unify goal =<< getType fun) <|> pure tt
... | false = (unify goal =<< getType fun) <|> typeError (strErr "define-" ∷ strErr tac ∷ strErr ": the function " ∷ nameErr fun ∷ strErr " should already have been declared." ∷ [])

--------------------------------------------------------------------------------
-- Usage

{-
Write the following in a module:
>  unquoteDecl copat = declare-copattern copat thing-to-be-expanded

If you wish to give the binding a type annotation, you can also use

>  copat : Your-type
>  unquoteDecl copat = declare-copattern copat thing-to-be-expanded

Note that, in this case, the thing-to-be-expanded must have exactly the
same type as the binding `copat`. All features of non-recursive records
are supported, including instance fields and fields with implicit
arguments.

These macros also allow you to lift functions 'A → some-record-type'
into copattern definitions. Note that Agda will insert metas for
implicit arguments before performing quotation, so we need to explicitly
bind all implicits using a lambda before quotation!
-}

-- TODO: check vibe
declare-copattern : ∀ {ℓ} {A : Set ℓ} → Name → A → TC ⊤
declare-copattern {A = A} nm x = do
  `x ← quoteTC x
  `A ← quoteTC A
  make-copattern true nm `x `A

-- TODO: check vibe
define-copattern
  : ∀ {ℓ} (nm : Name)
  → {@(tactic (type-for "copattern" true nm)) A : Set ℓ}
  → A → TC ⊤
define-copattern nm {A = A} x = do
  `A ← quoteTC A
  `x ← define-abbrev nm "value" `A =<< quoteTC x
  make-copattern false nm `x `A

{-
There is a slight caveat with level-polymorphic definitions, as
they cannot be quoted into any `Set ℓ`. With this in mind,
we also provide a pair of macros that work over `Setω` instead.
-}

-- TODO: check vibe
declare-copatternω : ∀ {U : Setω} → Name → U → TC ⊤
declare-copatternω nm A = do
  `A ← quoteωTC A
  -- Cannot quote things in type Setω, but we can infer their type.
  `U ← inferType `A
  make-copattern true nm `A `U

-- TODO: check vibe
define-copatternω
  : (nm : Name) {@(tactic (type-for "copatternω" false nm)) U : Setω}
  → U → TC ⊤
define-copatternω nm A = do
  `U ← getType nm
  `A ← define-abbrev nm "value" `U =<< quoteωTC A
  make-copattern false nm `A `U

{-
Another common pattern is that two records `r : R p` and `s : R q` may contain
the same data, but they are parameterized by different values.
The `define-eta-expansion` macro will automatically construct a function
`R p → R q` that eta-expands the first record out into a copattern definition.
-}

-- TODO: check vibe
define-eta-expansion : Name → TC ⊤
define-eta-expansion nm = do
  tp ← reduce =<< inferType (def nm [])
  let tele , _ = pi-view tp
  let tm = tel→lam tele (var 0 [])
  make-copattern false nm tm tp

--------------------------------------------------------------------------------
-- END VIBE
