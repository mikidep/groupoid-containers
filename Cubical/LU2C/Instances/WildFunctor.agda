open import Cubical.Foundations.Prelude

open import Cubical.LU2C.Base
open import Cubical.Foundations.GroupoidLaws
open import Prelude.ExtraGpdLaws
open import Prelude.Shapes.Pentagon using (funExtPentagon; congPentagon)

open import Cubical.WildCat.Base
open import Cubical.WildCat.Functor
open import Cubical.WildCat.AsLU2C.Instances
import Cubical.WildCat.AsLU2C.Functor.Notation as NotF
open import CubicalCompat.WildCat.Functor
open import Cubical.WildCat.NaturalTransformation.Base

module Cubical.LU2C.Instances.WildFunctor 
  {ℓC ℓC' ℓD ℓD' : Level}
  (C : WildCat ℓC ℓC') (D : LU2C ℓD ℓD')
  where

private module D = LU2C D

open Not2C D

open import Cubical.WildCat.Instances.WildFunctLU2C
open IsLU2C

private
  open WildNatTrans using (N-ob)

  parts : LU2CΣ _ _
  parts .fst = WildFunctWC C D
  parts .snd .triangle α β = 
    natTransSquareGpdHom D.isGpdHom path
    where
    open WildNatTrans α using () renaming (N-ob to α₀)
    open WildNatTrans β using () renaming (N-ob to β₀)
    open import Prelude.Square
    path = congFunct N-ob _ _
      ∙ funExtSquare λ x → D.triangle (α₀ x) (β₀ x)
  parts .snd .pentagon α β γ δ = 
    natTransSquareGpdHom D.isGpdHom path
    where
    open WildNatTrans α using () renaming (N-ob to α₀)
    open WildNatTrans β using () renaming (N-ob to β₀)
    open WildNatTrans γ using () renaming (N-ob to γ₀)
    open WildNatTrans δ using () renaming (N-ob to δ₀)
    path = congPentagon N-ob
      (funExtPentagon λ x → D.pentagon (α₀ x) (β₀ x) (γ₀ x) (δ₀ x))
  parts .snd .isGpdHom = isGroupoidWildNatTransGpdHom D.isGpdHom

WildFunctLU2C : LU2C _ _
WildFunctLU2C = foldC parts
