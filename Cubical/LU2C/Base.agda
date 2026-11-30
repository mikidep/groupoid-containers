-- Adapted from:
-- E. Finster, S. Mimram, M. Lucas, and T. Seiller,
-- “A Cartesian LU2C of Polynomial Pseudofunctors in Homotopy Type Theory,”
-- EPTCS 351, 2021, pp. 67-83, vol. 351, pp. 67–83, Dec. 2021, doi: 10.4204/eptcs.351.5.

open import Cubical.Foundations.Prelude
open import Cubical.WildCat.Base hiding (_[_,_])
open import Cubical.WildCat.AsLU2C.Instances

module Cubical.LU2C.Base where

open import Cubical.Foundations.GroupoidLaws

module _ {ℓ ℓ'} {WC : WildCat ℓ ℓ'} where
  open WildCat WC using (ob; Hom[_,_])
  open NotWC WC

  triangleFromSquare : {a b c : ob}
    {f : Hom[ a , b ]} {g : Hom[ b , c ]}
    → Square
      (⋆Assoc f id g)
      (⋆IdR f ▹ g)
      refl
      (f ◃ ⋆IdL g)
    → ⋆Assoc f id g ∙ f ◃ ⋆IdL g ≡ ⋆IdR f ▹ g
  triangleFromSquare = PathP→compPathL∙∙
    where
    open import Prelude.Square

module _ {ℓ ℓ'} (WC : WildCat ℓ ℓ') where
  open WildCat WC using (ob; Hom[_,_])
  open NotWC WC

  record IsLU2C : Type (ℓ-max ℓ ℓ') where
    field
      triangle : {x y z : ob}
        (f : Hom[ x , y ]) (g : Hom[ y , z ])
        → ⋆Assoc f id g 
          ∙ f ◃ ⋆IdL g
          ≡ ⋆IdR f ▹ g
      pentagon : {x y z u v : ob}
        (f : Hom[ x , y ]) (g : Hom[ y , z ])
        (h : Hom[ z , u ]) (i : Hom[ u , v ])
        → ⋆Assoc f g h ▹ i
          ∙ ⋆Assoc f (g ⋆ h) i 
          ∙ f ◃ ⋆Assoc g h i
          ≡ ⋆Assoc (f ⋆ g) h i 
          ∙ ⋆Assoc f g (h ⋆ i)
      isGpdHom : ∀ {x y} → isGroupoid (Hom[ x , y ])

module _ (ℓ ℓ' : Level) where

  LU2CΣ = Σ (WildCat ℓ ℓ') IsLU2C
  opaque
    LU2C : Type (ℓ-suc (ℓ-max ℓ ℓ')) 
    LU2C = LU2CΣ

module _ {ℓ ℓ' : Level} where
  open import Cubical.Foundations.Function
  opaque
    unfolding LU2C
    foldC : LU2CΣ ℓ ℓ' → LU2C ℓ ℓ'
    foldC = idfun _
    unfoldC : LU2C ℓ ℓ' → LU2CΣ ℓ ℓ'
    unfoldC = idfun _

  module LU2C (lu2c : LU2C ℓ ℓ') where
    open Σ (unfoldC lu2c) 
      renaming (fst to str; snd to isLU2C) public
    open WildCat str public
    open IsLU2C isLU2C public

open LU2C

module _ {ℓ ℓ' : Level} where
  -- Helpful syntax/notation
  _[_,_] : (C : LU2C ℓ ℓ') → (x y : C .ob) → Type ℓ'
  _[_,_] = Hom[_,_]

module Not2C {ℓ ℓ'} (C : LU2C ℓ ℓ') where
  instance
    NotC : Notation (str C)
    NotC = record { }
