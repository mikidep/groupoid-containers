open import Cubical.Foundations.Prelude

module Cubical.LU2C.Instances.GpdEndo (ℓ : Level) where

open import Cubical.LU2C.Base
open import Cubical.LU2C.Pseudofunctor.NatTrans.Path 
  using (PseudonatTrans≡; PseudonatTrans□; isGroupoidPseudonatTrans)
open import Cubical.LU2C.Instances.Groupoids ℓ-zero
open import Cubical.LU2C.GpdEndo.Base ℓ-zero
open import Cubical.LU2C.GpdEndo.NatTrans.Base ℓ-zero
open import Cubical.LU2C.GpdEndo.NatTrans.Constructions ℓ-zero 
  using (idGpdEndoTrans; compGpdEndoTrans)

open import Prelude.Shapes.Pentagon
open import Cubical.WildCat.Instances.GpdEndo
open import Cubical.WildCat.AsLU2C.Instances
open import Cubical.WildCat.Functor using (WildNatTrans)

module _ where
  open IsLU2C
  open NotWC GpdEndoWildCat

  -- BEGIN VIBE
  private
    -- Project directly through the same view as PseudonatTrans□.
    N₀ = λ {A E : GpdEndo} (η : GpdEndoTrans A E) →
      GpdEndoTrans.N-ob η

    module Pentagon {A B C D E : GpdEndo}
      (α : GpdEndoTrans A B) (β : GpdEndoTrans B C)
      (γ : GpdEndoTrans C D) (δ : GpdEndoTrans D E) where

      private
        -- TODO: check vibe
        p = ⋆Assoc α β γ ▹ δ
        q = ⋆Assoc α (β ⋆ γ) δ
        r = α ◃ ⋆Assoc β γ δ
        s = ⋆Assoc (α ⋆ β) γ δ
        t = ⋆Assoc α β (γ ⋆ δ)

        opaque
          unfolding 
            PseudonatTrans≡
            gpdEndo-associative-raw 
          -- The five projected edges are constant. Check the boundaries at
          -- X and x, so conversion only sees the resulting object component.
          -- Paste the projected paths outside this unfolding block.
          -- TODO: check vibe
          flat : 
            cong N₀ p ∙ cong N₀ q ∙ cong N₀ r
            ≡ cong N₀ s ∙ cong N₀ t
          flat i j X x = 
            constant-pentagon (N₀ (((α ⋆ β) ⋆ γ) ⋆ δ) X x) i j

      opaque
        unfolding foldC foldET
        goal : p ∙ q ∙ r ≡ s ∙ t
        goal = PseudonatTrans□
          (map-pentagon N₀ p q r s t flat)

  open import Cubical.LU2C.Pseudofunctor.NatTrans.Base using (foldT)
  private opaque
    unfolding foldET 
      gpdEndo-id-left gpdEndo-id-right
      gpdEndo-associative-raw PseudonatTrans≡
    -- TODO: check vibe

    triangle-goal : ∀ {F G H : GpdEndo}
      (α : GpdEndoTrans F G) (β : GpdEndoTrans G H)
      → ⋆Assoc α id β ∙ α ◃ ⋆IdL β ≡ ⋆IdR α ▹ β
    triangle-goal {F} {G} {H} α β =
      triangleFromSquare {WC = GpdEndoWildCat}
        (PseudonatTrans□ (funExtSquare λ X → funExtSquare λ x → refl))
      where open import Prelude.Square

  -- TODO: check vibe
  isLU2CGpdEndo : IsLU2C GpdEndoWildCat
  isLU2CGpdEndo .triangle = triangle-goal
  isLU2CGpdEndo .pentagon = Pentagon.goal
  isLU2CGpdEndo .isGpdHom = isGroupoidPseudonatTrans
  -- END VIBE

-- TODO: this should be refined from WildFunctorLU2C
GpdEndoLU2C : LU2C _ _
-- BEGIN VIBE
GpdEndoLU2C = foldC record where
  fst = GpdEndoWildCat
  snd = isLU2CGpdEndo
-- END VIBE
