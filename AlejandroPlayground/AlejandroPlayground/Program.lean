import AlejandroPlayground.Syntax
import AlejandroPlayground.Explanations

structure Program where
  pc : pConfig
  context : Ctx pc
  explanations : List (Explanations.Step pc)
  conclusion : Clause pc
