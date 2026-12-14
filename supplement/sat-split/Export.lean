import Bridge

open W53Bridge MathProof.W53 Std.Sat

def emit (path : System.FilePath) (q : CNF Nat) : IO Unit := do
  let mut biggest := 0
  for c in q.clauses do
    for l in c.literals do
      biggest := max biggest (l.1+1)
  let h ← IO.FS.Handle.mk path .write
  h.putStrLn s!"p cnf {biggest} {q.clauses.size}"
  for c in q.clauses do
    let mut str := ""
    for l in c.literals do
      if !l.2 then str := str.push '-'
      str := (str ++ toString (l.1+1)).push ' '
    h.putStrLn (str.push '0')
  h.flush
  IO.println s!"{path}  variables {biggest}, clauses {q.clauses.size}"

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "supply an output path")
  if ← System.FilePath.pathExists path then throw (IO.userError "file already exists")
  emit path query
