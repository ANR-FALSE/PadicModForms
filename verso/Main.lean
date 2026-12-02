import VersoManual
import Doc

open Verso.Genre Manual

def config : RenderConfig where
  emitTeX := false
  emitHtmlSingle := .no
  emitHtmlMulti := .immediately
  htmlDepth := 1

/-- Generate the site. The stylesheet `theme.css` and the script `toc.js` are read when the site
is generated, so that editing them does not require rebuilding the generator. -/
def main (options : List String) : IO UInt32 := do
  let css ← IO.FS.readFile "theme.css"
  let theme : CssFile := { filename := "theme.css", contents := ⟨css⟩ }
  let js ← IO.FS.readFile "toc.js"
  let toc : JsFile := { filename := "toc.js", contents := ⟨js⟩, sourceMap? := none, defer := true }
  manualMain (%doc Doc) (options := options)
    (config := { config with
      extraCssFiles := ({} : Std.HashSet CssFile).insert theme
      extraJsFiles := ({} : Std.HashSet JsFile).insert toc })
