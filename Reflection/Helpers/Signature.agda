-- BEGIN VIBE
-- Adapted 2026-12-31 from 1Lab (the1lab/1lab@a160bd93), for Agda 2.9 and Cubical.
-- SPDX-License-Identifier: AGPL-3.0-only (see LICENSE-1Lab)
module Reflection.Helpers.Signature where

open import Reflection.Helpers.TC
open import Reflection.Helpers.Subst

-- Look up a data type definition in the signature.
-- TODO: check vibe
get-data-type : Name → TC (Nat × List Name)
get-data-type n = getDefinition n >>= λ where
  (data-type pars cs) → pure (pars , cs)
  _ → typeError (strErr "get-data-type: definition " ∷ nameErr n ∷ strErr " is not a data type." ∷ [])

-- Look up a record type definition in the signature.
-- TODO: check vibe
get-record-type : Name → TC (Name × List (Arg Name))
get-record-type n = getDefinition n >>= λ where
  (record-type conm fields) → pure (conm , fields)
  _ → typeError (strErr "get-record-type: definition " ∷ nameErr n ∷ strErr " is not a record type." ∷ [])

-- Representation of a data/record constructor.
-- TODO: check vibe
record Constructor : Set where
  constructor conhead
  field
    -- Name of the constructor itself:
    -- TODO: check vibe
    con-name      : Name

    -- Name of the data type:
    -- TODO: check vibe
    con-data      : Name

    -- Argument telescope for the constructor, with the datatype's
    -- parameters removed.
    -- TODO: check vibe
    con-arguments : Telescope

    -- Return type of the constructor.
    -- TODO: check vibe
    con-returns   : Term

  -- For the scoping of con-arguments and con-returns, we have
  --
  --    data D Δ : Set ... where
  --      c : Γ → D δ
  --
  --    becoming
  --
  --      c : ∀ {Δ} → Γ → D δ
  --
  --    in the signature. con-arguments is Δ ⊢ Γ, and con-returns is Δ, Γ ⊢ D δ.

-- TODO: check vibe
get-type-constructors : Name → TC (List Constructor)
get-type-constructors n = datatype <|> recordtype where
  -- TODO: check vibe
  datatype = do
    (npars , cons) ← get-data-type n
    for cons λ qn → do
      (args , ty) ← pi-view <$> getType qn
      pure (conhead qn n (drop npars args) ty)

  -- TODO: check vibe
  recordtype = do
    (c  , _)    ← get-record-type n
    (np , _)    ← pi-view <$> getType n
    (args , ty) ← pi-view <$> getType c
    pure (conhead c n (drop (length np) args) ty ∷ [])

-- Look up a constructor in the signature.
-- TODO: check vibe
get-constructor : Name → TC Constructor
get-constructor n = getDefinition n >>= λ where
  (data-cons t _) → do
    npars ← getDefinition t >>= λ where
      (data-type k _) → pure k
      (record-type _ _) → length ∘ fst ∘ pi-view <$> getType t
      _ → typeError (strErr "Unexpected constructor parent: " ∷ nameErr t ∷ [])
    (args , ty) ← pi-view <$> getType n
    pure (conhead n t (drop npars args) ty)
  _ → typeError (strErr "get-constructor: " ∷ nameErr n ∷ strErr " is not a data constructor." ∷ [])

-- If a term reduces to an application of a record type, return
-- information about that record.
-- TODO: check vibe
get-record : Term → TC (Name × List (Arg Name))
get-record tm = reduce tm >>= λ where
  (def qn _) → get-record-type qn
  _          → typeError (strErr "get-record: " ∷ termErr tm ∷ strErr " is not a record type." ∷ [])

-- Get the argument telescope of something in the signature. NOTE: If
-- the Name refers to a Constructor, the returned telescope *will*
-- include the data/record parameters!
-- TODO: check vibe
get-argument-tele : Name → TC Telescope
get-argument-tele qn = getType qn <&> fst ∘ pi-view

-- TODO: check vibe
record Has-constr {ℓ} (A : Set ℓ) : Set ℓ where
  -- TODO: check vibe
  field from-constr : Name → A

-- TODO: check vibe
record Has-def {ℓ} (A : Set ℓ) : Set ℓ where
  -- TODO: check vibe
  field from-def : Name → A

instance
  -- TODO: check vibe
  Has-constr-Pattern : Has-constr Pattern
  Has-constr-Pattern = record { from-constr = con₀ }

  -- TODO: check vibe
  Has-constr-Term : Has-constr Term
  Has-constr-Term = record { from-constr = con₀ }

  -- TODO: check vibe
  Has-def-Term : Has-def Term
  Has-def-Term = record { from-def = def₀ }

  -- TODO: check vibe
  Has-constr-Name : Has-constr Name
  Has-constr-Name = record { from-constr = λ x → x }

  -- TODO: check vibe
  Has-def-Name : Has-def Name
  Has-def-Name = record { from-def = λ x → x }

private
  -- TODO: check vibe
  from-name : ∀ {a} {A : Set a} ⦃ c : Has-constr A ⦄ → Name → A
  from-name ⦃ c ⦄ = Has-constr.from-constr c

  -- TODO: check vibe
  from-definition : ∀ {a} {A : Set a} ⦃ d : Has-def A ⦄ → Name → A
  from-definition ⦃ d ⦄ = Has-def.from-def d

  -- TODO: check vibe
  it-worker : Name → TC Term
  it-worker n = getDefinition n <&> λ where
    (data-cons _ _) → def₀ (quote from-name) ##ₙ lit (name n)
    _ → def₀ (quote from-definition) ##ₙ lit (name n)

  -- TODO: check vibe
  visible-args : Telescope → Telescope
  visible-args [] = []
  -- The new binders stand for syntax, not values of the original types.
  visible-args ((n , arg (arg-info visible _) _) ∷ xs) = (n , argN unknown) ∷ visible-args xs
  visible-args (_ ∷ xs) = visible-args xs

  -- TODO: check vibe
  build : Term → List Term → Term
  build t xs = apply-tm* t (map argN xs)

macro
  -- Quote a name at the expected type (Term, Pattern or Name).
  -- TODO: check vibe
  it : Name → Term → TC ⊤
  it n g = unify g =<< it-worker n

  -- TODO: check vibe
  `constructor : Name → Term → TC ⊤
  `constructor n g = do
    c , _ ← get-record-type n
    unify g (def₀ (quote from-name) ##ₙ lit (name c))

  -- Abstract over the visible arguments of the quoted head.
  -- TODO: check vibe
  itₙ : Name → Term → TC ⊤
  itₙ n g = do
    tm ← it-worker n
    args ← visible-args <$> get-argument-tele n
    let body = def₀ (quote build) ##ₙ tm ##ₙ list-term (map unarg (tel→args 0 args))
    unify g (tel→lam args body)

-- Check whether a name is defined.
-- TODO: check vibe
is-defined : Name → TC Bool
is-defined nm = ((λ _ → true) <$> getType nm) <|> pure false

-- Render a defined name as it would appear in the current scope.
--
-- This will be the "least qualified" possible concrete representation
-- for the given name, if one is available.
--
-- If the name is not defined, return the shown representation, which is
-- fully qualified.
-- TODO: check vibe
render-name : Name → TC String
render-name def-nm = do
  d ← is-defined def-nm
  let
    fancy = getDefinition def-nm >>= λ where
      (data-cons _ _) → formatErrorParts (termErr (con₀ def-nm) ∷ [])
      _              → formatErrorParts (termErr (def₀ def-nm) ∷ [])
    plain = primShowQName def-nm
  case d of λ where true → fancy ; false → pure plain

-- Generate a fresh name for a "helper function" to the given
-- definition.
-- Example: `helper-function-name (quote f) "foo"` will be `quote
-- f·foo`.
-- TODO: check vibe
helper-function-name : Name → String → TC Name
helper-function-name def-nm suf = do
  t ← render-name def-nm
  freshName $ primStringAppend t (primStringAppend "·" suf)

-- Declare and optionally define a helper function for the given
-- definition; returns the generated name.
--
-- The helper is always defined with default visibility.
--
-- If the list of clauses is empty, the function will not be defined,
-- so it can be filled in later. This supports generating
-- mutually-recursive helpers.
-- TODO: check vibe
helper-function : Name → String → Term → List Clause → TC Name
helper-function def-nm suf ty cls = do
  nm ← helper-function-name def-nm suf
  declareDef (argN nm) ty
  case cls of λ where
    [] → pure tt
    _  → defineFun nm cls
  pure nm

-- Given a well-typed `val : ty`, return a definitionally-equal atomic
-- term equal to `val`, potentially by lifting it into the signature.
-- See 'helper-function' for the naming scheme.
-- TODO: check vibe
define-abbrev : Name → String → Term → Term → TC Term
define-abbrev def-nm suf ty val with is-atomic-tree? val
... | true  = pure val
... | false = do
  let (tel , _) = pi-impl-view ty
  nm ← helper-function def-nm suf ty
    [ clause tel (tel→pats 0 tel) (apply-tm* (raise (length tel) val) (tel→args 0 tel)) ]
  pure (def₀ nm)

private
  -- TODO: check vibe
  make-args : Nat → List (Arg Nat) → List (Arg Term)
  make-args n xs = reverse $ map (λ where (arg ai i) → arg ai (var (n - i - 1) [])) xs

  -- TODO: check vibe
  class-for-param : (Arg Term → Term) → Nat → List (Arg Nat) → Term → Maybe Term
  class-for-param class n xs (agda-sort _) =
    just (class (argN (var n (make-args n xs))))
  class-for-param class n xs (pi a (abs s b)) =
    case class-for-param class (suc n) (arg (info a) n ∷ xs) b of λ where
      nothing → nothing
      (just t) → just (pi (hide a) (abs s t))
  class-for-param _ _ _ _ = nothing

  -- TODO: check vibe
  compute-telescope : (Arg Term → Term) → Nat → List (Arg Nat) → Telescope → Telescope → Telescope × List (Arg Term)
  compute-telescope d n xs is [] = reverse is , make-args (n + length is) xs
  compute-telescope d n xs is ((x , a) ∷ tel) =
    let
      narg = arg (info a) n
      is'  = map (λ where (s , arg ai t) → s , arg ai (raise 1 t)) is

      (tele , args) = case class-for-param d 0 [] (raise 1 (unarg a)) of λ where
        (just i) → compute-telescope d (1 + n) (narg ∷ xs) ((x , argI (raise (length is) i)) ∷ is') tel
        nothing  → compute-telescope d (1 + n) (narg ∷ xs) is' tel
    in ((x , hide a) ∷ tele) , args

-- Given the name of a "class", and the name of a "data type", compute
-- the telescope, and arguments *of the data type*, for a "derived
-- instance" of that class. This is best demonstrated by example:
--
--   instance-telescope (quote Show) (quote Vec) =
--     ( {ℓ : Level} {A : Set ℓ} ⦃ _ : Show A ⦄ {n : Nat}
--     , [ ℓ , A , n ]
--     )
--
-- That is, all the parameters of the data type are bound invisibly, and
-- parameters that (end in) a type additionally have corresponding
-- instances of the class available.
-- TODO: check vibe
instance-telescope : (Arg Term → Term) → Name → TC (Telescope × List (Arg Term))
instance-telescope class dat = do
  (tele , _) ← pi-view <$> getType dat
  pure (compute-telescope class 0 [] [] tele)

-- Like `instance-telescope`, but instead return the complete pi-type of
-- the derived instance.
-- TODO: check vibe
instance-type : (Arg Term → Term) → Name → TC Term
instance-type class dat = do
  (tel , vs) ← instance-telescope class dat
  pure $ unpi-view tel $ class (argN (def dat vs))
-- END VIBE
