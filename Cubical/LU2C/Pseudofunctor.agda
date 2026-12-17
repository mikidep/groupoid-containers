open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws

module Cubical.LU2C.Pseudofunctor where

open import Cubical.WildCat.Base -- hiding (_[_,_])
open import Cubical.LU2C.Base hiding (_[_,_])
open import Cubical.WildCat.Functor

open import Cubical.WildCat.AsLU2C.Instances
import Cubical.WildCat.AsLU2C.Functor.Notation as NotF

private
  variable
    ℓC ℓC' ℓD ℓD' : Level

module _ {C : WildCat ℓC ℓC'} {D : WildCat ℓD ℓD'} where
  record IsPseudofunctor
    (F : WildFunctor C D)
    : Type (ℓ-max (ℓ-max ℓC ℓC') (ℓ-max ℓD ℓD')) where

    open NotWC C
    open NotWC D
    open NotF F

    field
      F-IdL : ∀ {x y} (f : C [ x , y ])
        → F-seq id f
          ∙ F-id ▹ F₁ f
          ∙ ⋆IdL (F₁ f)
          ≡ F₂ (⋆IdL f)
      F-IdR : ∀ {x y} (f : C [ x , y ])
        → F-seq f id
          ∙ F₁ f ◃ F-id
          ∙ ⋆IdR (F₁ f)
          ≡ F₂ (⋆IdR f)
      F-Assoc : ∀ {x y z w}
        (f : C [ x , y ])
        (g : C [ y , z ])
        (h : C [ z , w ])
        → F-seq (f ⋆ g) h
          ∙ F-seq f g ▹ F₁ h
          ∙ ⋆Assoc (F₁ f) (F₁ g) (F₁ h)
          ≡ F₂ (⋆Assoc f g h)
          ∙ F-seq f (g ⋆ h)
          ∙ F₁ f ◃ F-seq g h

-- BEGIN VIBE
module _ (C : LU2C ℓC ℓC') (D : LU2C ℓD ℓD') where
  -- TODO: check vibe
  Pseudofunctor : Type (ℓ-max (ℓ-max ℓC ℓC') (ℓ-max ℓD ℓD'))
  Pseudofunctor = Σ _ (IsPseudofunctor {C = LU2C.str C} {LU2C.str D})

module Pseudofunctor {C : LU2C ℓC ℓC'} {D : LU2C ℓD ℓD'} 
  (F : Pseudofunctor C D) where
  opaque
    unfolding LU2C.str
    -- TODO: check vibe
    str : WildFunctor (C .fst) (D .fst)
    str = F .fst
    -- TODO: check vibe
    isPseudofunctor : IsPseudofunctor str
    isPseudofunctor = F .snd
  open NotF str public
  open IsPseudofunctor isPseudofunctor public
-- END VIBE
