-- BEGIN VIBE
open import Cubical.Foundations.Prelude
open import Cubical.Container.Base
import Cubical.Container.Constructions as CC

module Cubical.WildCat.Monoidal.Functor.Instances.Extent.Tensor where

open CC.Extent
open CC.Monoidal using (_⨾₀_)
open import Reflection.Reassoc

-- TODO: check vibe
flatten : (H K : Container) (Y : Type)
  → ⟦ K ⟧₀ (⟦ H ⟧₀ Y) → ⟦ H ⨾₀ K ⟧₀ Y
flatten H K Y (s , v) = (s , λ p → v p .fst) , λ (p , q) → v p .snd q

private
  -- TODO: check vibe
  paste : {A B C : Type} (a : A) (inner : A → B) (outer : B → C)
    → cong outer (cong inner (sym (refl {x = a}) ∙ refl ∙ refl) ∙ refl) ∙ refl
    ≡ refl ∙ refl
  paste a inner outer = reassoc!

-- Each constituent square of Extent is refl. Keep the two postwhiskers
-- as ordinary maps on functions, before introducing the bundled functors.
module _ (F G H K : Container) (α : F ⇒ H) (β : G ⇒ K)
  {X Y : Type} (f : X → Y) where
  private
    D = ⟦ G ⟧₀ (⟦ F ⟧₀ X)
    a : D → ⟦ G ⟧₀ (⟦ H ⟧₀ Y)
    a u = ⟦ G ⟧₁ (Ext₁ α Y) (⟦ G ⟧₁ (⟦ F ⟧₁ f) u)
    inner : (D → ⟦ G ⟧₀ (⟦ H ⟧₀ Y)) → (D → ⟦ K ⟧₀ (⟦ H ⟧₀ Y))
    inner b u = Ext₁ β (⟦ H ⟧₀ Y) (b u)
    outer : (D → ⟦ K ⟧₀ (⟦ H ⟧₀ Y)) → (D → ⟦ H ⨾₀ K ⟧₀ Y)
    outer b u = flatten H K Y (b u)

  opaque
    -- TODO: check vibe
    tensor-natural : cong outer (cong inner (sym (refl {x = a}) ∙ refl ∙ refl) ∙ refl) ∙ refl
      ≡ refl ∙ refl
    tensor-natural = paste a inner outer
-- END VIBE
