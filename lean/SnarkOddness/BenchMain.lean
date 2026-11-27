import SnarkOddness.BlockData
import SnarkOddness.SemanticCost

open SnarkOddness

def runCase (name : String) (g : BlockGraph) (act : ActiveVertices) (w : Assignment) : IO Unit := do
  let cost := selectedFactorCost g act
  let v := enumeratePruned g act cost g.edgeCount 0 initialAssignment
  let adm := admissibleCheck g act w
  let wc := cost w
  IO.println s!"{name}: enum={v}, witness_admissible={adm}, witness_cost={wc}"

def main : IO Unit := do
  runCase "end0" endGraph activeNone witnessEnd0
  runCase "end1" endGraph activeRight witnessEnd1
  runCase "mid00" middleGraph activeNone witnessMiddle00
  runCase "mid01" middleGraph activeRight witnessMiddle01
  runCase "mid10" middleGraph activeLeft witnessMiddle10
  runCase "mid11" middleGraph activeBoth witnessMiddle11
