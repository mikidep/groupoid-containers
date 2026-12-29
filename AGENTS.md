## Accountability

- Mark your output between comments
`-- BEGIN VIBE` and `-- END VIBE`
- When writing new definitions and proofs, prefix them with `-- TODO: check vibe`
- Your todos begin with `-- TODO: codex`, only address those

## Workspace usage

- Use temp directory in /tmp/codex-work when experimenting and testing instead of stopping and asking for permission for intermediate steps
- Do not edit the workspace unless I instruct you to do so. If I ask a question, or to figure out some information, that is not an automatic permission to implement a fix. You may always experiment in sandboxes.
- Include flake.nix in the sandboxes so I can drop into them with a coherent dev env
- Keep updates to the main workspace atomic

## Style and readability

- Readable types, readable terms, especially when I ask you to figure out obtuse goal types or equation endpoints. Don't make me go "well, duh", but also do not give me a normalised mess down to cubical primitives.
- We are not programming, we are constructing proofs. Seek elegance and readability unless it obviously affects performance.
- Use my module helpers to bring in scope things with appropriate names, that can be used to write readable goals and proof terms.
- E.g. take the following LLM generated code.
  ```agda
  open GpdEndoTrans (compWild .F-hom (F-𝟙 , idGpdEndoTrans ⟦ F ⟧))
        using () renaming (N-ob to α₀; N-hom to α□)
  ```
  In order to understand what α₀ is on usage site, I have to:
    - figure out that α is not a name for a freely given nat. trans.
      and is instead a shorthand for a construction;
    - go back to this line, and recall what compWild implements and 
      what its action on arrows (in what category??) is.
  Instead, I would write:
  ```agda
  F-𝟙▹⟦F⟧ = F-𝟙 EC.⨾₁ idGpdEndoTrans ⟦ F ⟧
  open GpdEndoTrans F-𝟙▹⟦F⟧
      using () renaming (N-ob to F-𝟙▹⟦F⟧₀; N-hom to F-𝟙▹⟦F⟧□)
  ```

## Writing proofs

- Use equational reasoning unless otherwise specified for proof obligations, i.e. equations between 2-cells
- Try using the reassoc! macro from Reflection.Reassoc whenever applicable, reverting to the manual reassoc from Prelude.Reassoc when this fails.
    - the reassoc lemmas in separate modules should be specialised to the cases in the main files, so that they can be brought into scope with minimal noise.
- When typechecking a module becomes too time or RAM intensive, split intensive parts out in helper modules, to better take advantage of Agda's caching.
- Explicit usages of reassoc go in separate files to keep the proofs clean
- When dealing with functors and the like, use my notation modules and always give local names to components on 0-, 1- and 2-cells, as in:

```agda
open F using (F₀; F₁; F₂)

open G using () renaming 
  ( F₀ to G₀
  ; F₁ to G₁
  ; F₂ to G₂
  )

open α using () renaming (N-ob to α₀; N-hom to α□)
```

## Diagrams

- Equations between pastings should be represented rendering lhs and rhs as 2D pastings
- Arrows go left to right and top to bottom unless it's necessary to do otherwise
- Identities should be rendered with double lines, instead of arrows
- Use unicode when possible, e.g. α instead of alpha
- Respect my notations
    - F₀, F₁, F₂ for actions of functor F on 0-, 1- and 2-cells
    - no overloading especially on whiskerings, i.e. use ◃ and ▹ 
- Split 1- and 2- cells when applicable
- Replace objects with · when the diagrams become too crowded

## Reflection

- Make sure that macros fail instead of running forever, perhaps using a FUEL magic number
