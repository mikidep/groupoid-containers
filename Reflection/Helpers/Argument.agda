-- BEGIN VIBE
-- Adapted 2026-12-31 from 1Lab (the1lab/1lab@a160bd93), for Agda 2.9 and Cubical.
-- SPDX-License-Identifier: AGPL-3.0-only (see LICENSE-1Lab)
module Reflection.Helpers.Argument where

open import Agda.Primitive public using (Level; Setω; _⊔_) renaming (lsuc to ℓ-suc)
open import Agda.Builtin.Reflection public hiding (Type)
open import Agda.Builtin.Bool public
open import Agda.Builtin.Unit public
open import Agda.Builtin.Nat public using (Nat; zero; suc; _+_; _-_; _<_; _==_)
open import Agda.Builtin.String public using (String; primStringAppend)
open import Agda.Builtin.Maybe public
open import Cubical.Data.List.Base public using (List; []; _∷_; [_]; _++_; map; length; foldr; drop) renaming (rev to reverse)
open import Cubical.Data.Sigma.Base public using (_×_; _,_; fst; snd)
open import Cubical.Foundations.Function public using (_∘_; idfun; _$_)
open import Reflection.Helpers.Base public using (_>>=_; _>>_; _<|>_; vlam; hlam; newMeta; makeAuxiliaryDef)

open import Reflection.Helpers.Base using (liftTC)

-- TODO: check vibe
_<$>_ = liftTC
infixl 6 _<$>_ _<&>_
infixr 2 _=<<_

-- TODO: check vibe
pure = returnTC

-- TODO: check vibe
_<*>_ : ∀ {a b} {A : Set a} {B : Set b} → TC (A → B) → TC A → TC B
f <*> x = f >>= λ g → g <$> x
infixl 6 _<*>_

-- TODO: check vibe
_<&>_ : ∀ {a b} {A : Set a} {B : Set b} → TC A → (A → B) → TC B
m <&> f = f <$> m

-- TODO: check vibe
_=<<_ : ∀ {a b} {A : Set a} {B : Set b} → (A → TC B) → TC A → TC B
f =<< m = m >>= f

-- TODO: check vibe
for : ∀ {a b} {A : Set a} {B : Set b} → List A → (A → TC B) → TC (List B)
for [] f = pure []
for (x ∷ xs) f = do
  y ← f x
  (y ∷_) <$> for xs f

-- TODO: check vibe
case_of_ : ∀ {a b} {A : Set a} {B : Set b} → A → (A → B) → B
case x of f = f x
infix 0 case_of_

-- TODO: check vibe
pattern arginfo v = arg-info v (modality relevant quantity-ω)
-- TODO: check vibe
pattern default-ai = arginfo visible

-- TODO: check vibe
unarg : ∀ {a} {A : Set a} → Arg A → A
unarg (arg _ x) = x

-- TODO: check vibe
info : ∀ {a} {A : Set a} → Arg A → ArgInfo
info (arg i _) = i

-- TODO: check vibe
pattern _v∷_ t xs = arg (arginfo visible) t ∷ xs
-- TODO: check vibe
pattern _h∷_ t xs = arg (arginfo hidden) t ∷ xs
-- TODO: check vibe
pattern _i∷_ t xs = arg (arginfo instance′) t ∷ xs
infixr 20 _v∷_ _h∷_ _i∷_

-- TODO: check vibe
argI argH argN : ∀ {ℓ} {A : Set ℓ} → A → Arg A
argH  = arg (arginfo hidden)
argI  = arg (arginfo instance′)
argN  = arg (arginfo visible)

-- TODO: check vibe
record Has-visibility {ℓ} (A : Set ℓ) : Set ℓ where
  -- TODO: check vibe
  field set-visibility : Visibility → A → A

open Has-visibility ⦃ ... ⦄ public

instance
  -- TODO: check vibe
  Has-visibility-ArgInfo : Has-visibility ArgInfo
  Has-visibility-ArgInfo .set-visibility v (arg-info _ m) = arg-info v m

  -- TODO: check vibe
  Has-visibility-Arg : ∀ {ℓ} {A : Set ℓ} → Has-visibility (Arg A)
  Has-visibility-Arg .set-visibility v (arg (arg-info _ m) x) = arg (arg-info v m) x

  -- TODO: check vibe
  Has-visibility-Args : ∀ {ℓ} {A : Set ℓ} → Has-visibility (List (Arg A))
  Has-visibility-Args .set-visibility v l = map (set-visibility v) l

-- TODO: check vibe
hide : ∀ {ℓ} {A : Set ℓ} → ⦃ Has-visibility A ⦄ → A → A
hide = set-visibility hidden

-- TODO: check vibe
hide-if : ∀ {ℓ} {A : Set ℓ} → ⦃ Has-visibility A ⦄ → Bool → A → A
hide-if true a = hide a
hide-if false a = a

instance
  -- TODO: check vibe
  Has-visibility-Telescope : Has-visibility Telescope
  Has-visibility-Telescope .set-visibility v = map λ (n , a) → n , set-visibility v a
-- END VIBE
