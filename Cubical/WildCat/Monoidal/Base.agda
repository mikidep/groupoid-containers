open import Cubical.Foundations.Prelude

open import Cubical.WildCat.Base
open import Cubical.WildCat.Monoidal.Definition.IsMonoidal

module Cubical.WildCat.Monoidal.Base where

-- BEGIN VIBE
-- TODO: check vibe
MonoidalWildCat : (ℓ ℓ' : Level) → Type (ℓ-suc (ℓ-max ℓ ℓ'))
MonoidalWildCat ℓ ℓ' = Σ (WildCat ℓ ℓ') IsMonoidalWildCat

module MonoidalWildCat {ℓ ℓ'} (C : MonoidalWildCat ℓ ℓ') where
  opaque
    -- TODO: check vibe
    isMon : IsMonoidalWildCat (C .fst)
    isMon = C .snd
  open WildCat (C .fst) public
  -- END VIBE
  open IsMonoidalWildCat isMon public


